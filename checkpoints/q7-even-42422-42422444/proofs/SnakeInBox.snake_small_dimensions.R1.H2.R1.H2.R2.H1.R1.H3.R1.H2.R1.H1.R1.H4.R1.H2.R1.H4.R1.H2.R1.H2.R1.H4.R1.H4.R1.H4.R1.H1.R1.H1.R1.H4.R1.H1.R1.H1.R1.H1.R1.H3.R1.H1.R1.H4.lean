import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25537 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1080969471201902599) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 819754093999734836) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132620) (lf 1035947769519194202) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 999900282413105174) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 7822239225953552613400) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1130493676490096662) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 972868784883286054) (lf 3244301) (lf 3244301))) (node (node (lf 7822230218758660702340) (lf 9150395794262824747036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 105560230330426) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 6375612447) (lf 9150395803058917769260) (lf 6375612447) (lf 6375612447)) (node (lf 6778691653) (lf 9150593972437638709312) (lf 6778691653) (lf 6778691653)) (node (lf 8121016421) (lf 6125012663782550487052) (lf 8121016421) (lf 8121016421)) (lf 1035913683047514123))) (node (node (node (lf 1409392645) (lf 1117015860944044043) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 98964502691892) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9150666050922397696102) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 84667093221402) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 954846689658306584) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 7527136373262611120182) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 1130496975293464602) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162395) (lf 7969849220534656024624) (lf 3162395) (lf 3162395))) (node (node (lf 100066162565266) (lf 85769020981276) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576050203) (lf 123151745466426) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 1130517867491098672) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 53328528777241) (lf 1080958476085575724) (lf 53328528777241) (lf 53328528777241)) (node (lf 6912925767) (lf 981896874993303628) (lf 6912925767) (lf 6912925767)) (node (lf 16175177901) (lf 7969786150348663422988) (lf 16175177901) (lf 16175177901)) (lf 1080958476085461003))) (node (node (node (lf 319495) (lf 136348771008632) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8855355988668131672116) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1130496974353940492) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708437720) (lf 118759604551712) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 8412724187497681911832) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 138001460477984) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326247) (lf 999913478834339920) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 954848891365916700) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 1080989262411497530) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130514569895690302) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 11476983971) (lf 1008900880974135340) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1080980466318360660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 765693303332274196) (lf 132507192058031) (lf 132507192058031)) (lf 1035926877187244043))) (node (node (node (lf 42334217805837) (lf 774702707247513624) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 9150566944242804670516) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103475377126588436) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7674701308757696561188) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 8264916049926136627228) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130525563267301412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 8781623061066245931070) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 9150620974244193681436) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 8265096213702441074752) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 1130525566220091472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408255)) (node (node (lf 15369412773) (lf 9150611975841031946284) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920104460) (lf 1026943867054456918) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124990128) (lf 7969930269934786052116) (lf 132507124990128) (lf 132507124990128)) (lf 119852807700491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976068271767563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 9150404814656219037748) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 9150666047623862812768) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7674701301061115166742) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 954846689523875864) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 864791188308705334) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 138001058545686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 828759099868315690) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 7822239228152575868956) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 981896874993221690) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364451415) (lf 138000118366250) (lf 69825364451415) (lf 69825364451415)) (lf 3408215)) (node (node (lf 4228112407) (lf 8412535047308448284716) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8855464081656258527296) (lf 125908377182403) (lf 125908377182403)) (node (lf 991335) (lf 7231817308207136849932) (lf 991335) (lf 991335)) (lf 810742500255236140))) (node (node (node (lf 4630814725) (lf 1080989264223535204) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 8043645206227906461748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 136347898544234) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 972878684917268506) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187981) (lf 9150539907251877609496) (lf 1187981) (lf 1187981)) (node (lf 16174686353) (lf 8265006136212335362102) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 137999044624410) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 909831590682116158) (lf 3522845) (lf 3522845))) (node (node (lf 48930482233365) (lf 8043645193033766928412) (lf 48930482233365) (lf 48930482233365)) (node (lf 483357) (lf 1008926169741606970) (lf 483357) (lf 483357)) (node (lf 1585320401457315920) (lf 138001461477438) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506533)) (node (node (lf 87045020344130017658339344) (lf 7822284272944942678060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352519) (lf 8486529206778466173004) (lf 5973352519) (lf 5973352519)) (node (lf 1080994217999302828) (lf 1071957875780075532) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94566456066059))) (node (node (node (lf 1253521) (lf 7084252369413516525592) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 8412670159695316156468) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 138001058463756) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056411) (lf 999903577189629984) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 981884780365398070) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554264) (lf 134704670638112) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211569) (lf 882809985267433534) (lf 3211569) (lf 3211569))) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 1080990361923141690) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 55528894341157) (lf 94566456410156) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 9150611997831264501844) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436039342) (lf 81368558338068) (lf 131957436039342) (lf 131957436039342)) (lf 1116991671687872523))) (node (node (node (lf 95118293082253) (lf 7527082313574408159256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 8855446060660679245876) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 134702523645972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 9150359765465805717532) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 1035927978309894198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 134702523793446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195211) (lf 972891874627551302) (lf 3195211) (lf 3195211))) (node (node (lf 2214830101) (lf 1080949680932519964) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 981890277923536960) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 6493920523659648335884) (lf 7449927719) (lf 7449927719)) (lf 702645106632753163)) (node (node (lf 125906229436549) (lf 9150620983040286703660) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 1117018059967332438) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 765694402843901974) (lf 974947) (lf 974947)) (lf 126453166161978)))) (node (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 98961818337332) (lf 1515687) (lf 1515687)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1071939182068809750) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1116976278525132824) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 981884780365168694) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 1130517865746268182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195157) (lf 936849888971980842) (lf 3195157) (lf 3195157))) (node (node (lf 87421443301523) (lf 819740902544556060) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 1080976068271767610) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 1130522265135022122) (lf 123710025195679) (lf 123710025195679)) (lf 3440987)) (node (node (lf 12819095707) (lf 918828887084318764) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 8855473088855513284672) (lf 125908377182341) (lf 125908377182341)) (node (lf 991345) (lf 855760899175350284) (lf 991345) (lf 991345)) (lf 981879282806915079))) (node (node (node (lf 1613957) (lf 1080990361923141643) (lf 1613957) (lf 1613957)) (node (lf 95669055742090) (lf 864790091615698996) (lf 95669055742090) (lf 95669055742090)) (node (lf 7584096337) (lf 1103466580496564236) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 999892582073188384) (lf 7986667575) (lf 7986667575))) (node (node (lf 1712273) (lf 1116976278525362200) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 1130534358689366042) (lf 5973385241) (lf 5973385241)) (node (lf 3277089) (lf 107764488126532) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462613) (lf 864776897476165660) (lf 101715094462613) (lf 101715094462613)) (node (lf 434221) (lf 119855223881786) (lf 434221) (lf 434221)) (node (lf 123710025212113) (lf 138002266783818) (lf 123710025212113) (lf 123710025212113)) (lf 3457387)) (node (node (lf 1335331) (lf 864785693569187884) (lf 1335331) (lf 1335331)) (node (lf 729157) (lf 8855473095452583051340) (lf 729157) (lf 729157)) (node (lf 62129856929871) (lf 828744804740546580) (lf 62129856929871) (lf 62129856929871)) (lf 98965375107124))) (node (node (node (lf 221195) (lf 8855139800492854706200) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 954862085505450036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1130525561656688652) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 828755800930730020) (lf 2007261) (lf 2007261))) (node (node (lf 29139004497941) (lf 9150666008041444212760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 8265123229802647207990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1103475378200330276) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 8781532989073698357310) (lf 3522869) (lf 3522869))) (node (node (lf 120407194837147) (lf 9150593952646429409308) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 136347495776314) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 138002265882694) (lf 15504007331) (lf 15504007331)) (lf 3449251)) (node (node (lf 12148056227) (lf 9150566939844758159404) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300426) (lf 1117009263874359380) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584211025) (lf 882806691967041556) (lf 7584211025) (lf 7584211025)) (lf 1035927976698888203))) (node (node (node (lf 112711552835717) (lf 8264952076524132401176) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1103489670777962516) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 117110136316053) (lf 7527082315773431414812) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 1116992771602710582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 137999849930790) (lf 14832853197) (lf 14832853197)) (node (lf 3391821) (lf 8191327257303536304202) (lf 3391821) (lf 3391821))) (node (node (lf 120956816408724) (lf 7084360466799689891884) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161584323) (lf 1116998268757917760) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 666609715362562060) (lf 135805726941351) (lf 135805726941351)) (lf 1035911484024225803)) (node (node (lf 10846928735012479320070) (lf 94566456573996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 1117024657037197398) (lf 130305886871693) (lf 130305886871693)) (node (lf 679987) (lf 828753600967917590) (lf 679987) (lf 679987)) (lf 131950724382778)))) (node (node (node (node (lf 1335443) (lf 1035947767908483083) (lf 1335443) (lf 1335443)) (node (lf 1515697) (lf 1035926877187293236) (lf 1515697) (lf 1515697)) (node (lf 7449862223) (lf 1117018060370149476) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 765696601867157530) (lf 2007253) (lf 2007253))) (node (node (lf 927837191354318986) (lf 8412580072309605793816) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460909) (lf 100062672142390) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 134700509429786) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277079) (lf 8781505956480817807402) (lf 3277079) (lf 3277079))) (node (node (lf 819742003801809042) (lf 85767678803996) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9150449853405433594008) (lf 1026937269984591930) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1008928926708908190) (lf 1130507971886301232) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163)) (node (node (lf 14966841503) (lf 1008900880973905964) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 9150666030031676768320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 7969732107153134878732) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035922479140667403))) (node (node (node (lf 11074183301) (lf 126453166358630) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7822338320538517733428) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 1103472078054785036) (lf 132506252353743) (lf 132506252353743)) (node (lf 136356019617974) (lf 1071953475719790624) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1812111379) (lf 8486484142194890063896) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 8412634131997808754742) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 138000118136864) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 118759604551750) (lf 3211559) (lf 3211559))) (node (node (lf 12416393365) (lf 9150503880653881835548) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244535) (lf 1117015860944044090) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958095056) (lf 138003206307928) (lf 123709958095056) (lf 123709958095056)) (lf 3309935)) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 9150666036628746534988) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826438324303) (lf 828747003763834900) (lf 69826438324303) (lf 69826438324303)) (lf 98961818288139))) (node (node (node (lf 1269899) (lf 774702702684110872) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1080962874132316212) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 137998641659924) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 7969786163542802956324) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 83417800140907063963435012) (lf 7084324429206577840156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 138001058660388) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 1071961172301365310) (lf 3522871) (lf 3522871))) (node (node (lf 981871590655615114) (lf 9150611967044938924060) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362477601) (lf 8265060184905422045248) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 138004682096710) (lf 125909316706469) (lf 125909316706469)) (lf 3219847)) (node (node (lf 12148121765) (lf 9150593961442522431532) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 1008926169741606998) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 7674701299961603538964) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 105557411708939))) (node (node (node (lf 7527046280383705464964) (lf 9150395792063801491480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1103500665894404116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283269) (lf 8264952078723155656732) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 981890277923356730) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (lf 3178833)) (node (node (lf 1302559) (lf 8264952087519248678956) (lf 1302559) (lf 1302559)) (node (lf 1017928978064244931) (lf 981890280339488832) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255434215590) (lf 675616912067182604) (lf 135255434215590) (lf 135255434215590)) (lf 85771235573788)) (node (node (lf 88859811120685952352403462) (lf 819754092120686644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 9150593986731289870426) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 855785094336987158) (lf 2007267) (lf 2007267)) (lf 981890277923356679))))) (node (node (node (node (node (lf 548875) (lf 1116998270033264704) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 8412535051706494795828) (lf 15503646887) (lf 15503646887)) (node (lf 8707854107422429315212) (lf 1080983765792981082) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1071957876451164182) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 8412535036313332006936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 9150666023434607001652) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 999890383050162214) (lf 3260685) (lf 3260685))) (node (node (lf 7822230220957683957892) (lf 810733703289798684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622839) (lf 1080969471201902650) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 138001058709546) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 2080595991) (lf 810742499382820908) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1008911878103760960) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 6272586616372495335436) (lf 843877) (lf 843877)) (lf 1035913685531148316))) (node (node (node (lf 2483134469) (lf 1117015862219309152) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 7527136372163099492404) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1117019159881777254) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 828753601236353050) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 8265096191712208519192) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 7822284278442500816950) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 1130500273828397082) (lf 8120901719) (lf 8120901719)) (node (lf 3195163) (lf 7969930285327948841008) (lf 3195163) (lf 3195163))) (node (node (lf 1253401) (lf 1116978477548388380) (lf 1253401) (lf 1253401)) (node (lf 532539) (lf 126450683002938) (lf 532539) (lf 532539)) (node (lf 53332690018337) (lf 1103500667773452336) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 53330676293661) (lf 1116987273641410604) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1117004865827684428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 101164465569804) (lf 15906676941) (lf 15906676941)) (lf 1080958477897957420))) (node (node (node (lf 581639) (lf 6641530511643681980440) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 918833288486420532) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670284) (lf 1103478675124649996) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905708437688) (lf 882809985133166624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 8486457137089800208438) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930329) (lf 16844898336) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195179) (lf 1071971072872398928) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 1008892084881113116) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 1117018059967332410) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 1130517868430622782) (lf 7181475939) (lf 7181475939)) (lf 3391859)) (node (node (lf 12013887651) (lf 1026915279752052780) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1117009263874195540) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235982) (lf 101165002129428) (lf 131957436235982) (lf 131957436235982)) (lf 98963160465419))) (node (node (node (lf 80999653353768227677749252) (lf 6715425574329711493144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 981883683269722164) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1130496974890811412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 8412490002516081475612) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 1026920779055136822) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227975) (lf 936856480001867844) (lf 3227975) (lf 3227975))) (node (node (lf 18143888236557) (lf 1035913684658733084) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567416) (lf 8412670166292385923136) (lf 12953567416) (lf 12953567416)) (node (lf 1099008066820014244) (lf 1130534362313244752) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3441023)) (node (node (lf 15369281669) (lf 1026915281496997932) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 123152416637014) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1085498367919390896) (lf 693636808134836246) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 123154631229498)))) (node (node (node (node (lf 1138821) (lf 1117004867103031372) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 819754096684089396) (lf 1368229) (lf 1368229)) (node (lf 5436465223) (lf 1117015861346893920) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 7969849206241004863510) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 1008889885857628184) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 918834384642457654) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65426780905495) (lf 1130507970141470742) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 7969786166841337839658) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 8486322014807327686684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184565) (lf 1008918473160097850) (lf 136902151184565) (lf 136902151184565)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424599)) (node (node (lf 6375596055) (lf 819749697295401004) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 9150611986836148224064) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121098341) (lf 693631313126834188) (lf 8121098341) (lf 8121098341)) (lf 94567328596012))) (node (node (node (lf 1155205) (lf 1117018061242564708) (lf 1155205) (lf 1155205)) (node (lf 90068884532267570048622602) (lf 8265006135112823734324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223437) (lf 1117024657439916144) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 7674701303260138422298) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 954846692342661144) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 1130514567479771162) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 936853188446388286) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421454868) (lf 8265006121918684200988) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 532533) (lf 1035947767908483130) (lf 532533) (lf 532533)) (node (lf 1585320401457315872) (lf 134703329247300) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359083)) (node (node (lf 87046200935750735069642768) (lf 8265006130714777223212) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 663623) (lf 8855464088253328293964) (lf 663623) (lf 663623)) (node (lf 1957999) (lf 7231979437793722482700) (lf 1957999) (lf 1957999)) (lf 94567329153068))) (node (node (node (lf 10201727108) (lf 7822122132363240767512) (lf 10201727108) (lf 10201727108)) (node (lf 792728653582860428) (lf 8486457135990288580660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 1130507969470382092) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056429) (lf 999906875724562464) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 1026920777310191670) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354006204568) (lf 138003608223776) (lf 136354006204568) (lf 136354006204568)) (node (lf 3244337) (lf 7674728344649111994430) (lf 3244337) (lf 3244337))) (node (node (lf 85232590957989897477251082) (lf 8412724189696705167388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 1117019159478976570) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (lf 3375481)) (node (node (lf 10773132750418740527108) (lf 8412697176895033917484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416439491) (lf 1026937271729553492) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 936830091722489876) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991672963498036))) (node (node (node (lf 112710479126669) (lf 7822230218754297856024) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 138001058529300) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 117108525703317) (lf 6715425576528734748700) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 100064014712886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 138001058676774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260747) (lf 1071971067906097222) (lf 3260747) (lf 3260747))) (node (node (lf 10477894764999764770828) (lf 1116978477951549468) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 1008911876090413120) (lf 5033730115) (lf 5033730115)) (node (lf 6912794663) (lf 828743704692031500) (lf 6912794663) (lf 6912794663)) (lf 83572212318232)) (node (node (lf 8412526040113556504708) (lf 1035922480751755308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 125352782102614) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 792716001010778134) (lf 974931) (lf 974931)) (lf 7114014727)))) (node (node (node (node (lf 1204363) (lf 126450683002891) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 981883680853540916) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 125352782151780) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 7969930271034297679894) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433759) (lf 83571339903000) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1008906378532044854) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1103500666028621846) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 972878685991010346) (lf 3227925) (lf 3227925))) (node (node (lf 100615582834835) (lf 864776894657544220) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711688377) (lf 1117004865827602490) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 1130525563669954602) (lf 123160269373646) (lf 123160269373646)) (lf 3473755)) (node (node (lf 14966579355) (lf 954857684640153644) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 1035933475868033088) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61030076604459) (lf 882782497342226444) (lf 61030076604459) (lf 61030076604459)) (lf 981879286095626284))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 8855301945472603127860) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553901350691461298487312) (lf 1130488178260787212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 96761721258016) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 83571340132376) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 864791192469504054) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 134701180551200) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178789) (lf 936856486981271620) (lf 3178789) (lf 3178789))) (node (node (lf 12416393367) (lf 9150449837458353291292) (lf 12416393367) (lf 12416393367)) (node (lf 434205) (lf 1026943867054456890) (lf 434205) (lf 434205)) (node (lf 123710025179345) (lf 134704134553680) (lf 123710025179345) (lf 123710025179345)) (lf 3506539)) (node (node (lf 2617548835) (lf 8855301941074556616748) (lf 2617548835) (lf 2617548835)) (node (lf 729169) (lf 9150621000632472748108) (lf 729169) (lf 729169)) (node (lf 69826572574823) (lf 7674521155976508391444) (lf 69826572574823) (lf 69826572574823)) (lf 864790088797028363))) (node (node (node (lf 352267) (lf 9150287705672744402968) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 981883680853770292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7010528450110397169700) (lf 1941725) (lf 1941725))) (node (node (lf 46731190542357) (lf 1116976278928293912) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 8486484158687564480566) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 936853181466984510) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 1008892086894460956) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8456585274) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 138002668585030) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 15369281699) (lf 981879285223211052) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 9150666041026793046100) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584210993) (lf 101165002440724) (lf 7584210993) (lf 7584210993)) (lf 1035927979182309430))) (node (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 9150611980239078457396) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130511268542185492) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 972878685722574886) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626117) (lf 7822230220953321111580) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 918839882200645690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 3440973) (lf 8781623070961850581072) (lf 3440973) (lf 3440973))) (node (node (lf 120956816408716) (lf 7822230229749414133804) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235326147) (lf 105561572687936) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018658) (lf 7674512144379207122956) (lf 135255904018658) (lf 135255904018658)) (lf 774704907143184412)) (node (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301381) (lf 136347898544214) (lf 121510062301381) (lf 121510062301381)) (node (lf 1666396739890462770) (lf 747680006213517334) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136347495383051)))) (node (node (node (node (lf 1597587) (lf 1035947770391609434) (lf 1597587) (lf 1597587)) (node (lf 101166882275492) (lf 98963160514612) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448523) (lf 1080990361923174502) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 101165404782618) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 8486367048604578218008) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1080963973643714614) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603545) (lf 137999044313114) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293463) (lf 1071950177185087530) (lf 3293463) (lf 3293463))) (node (node (lf 86871620378770) (lf 981870486714007580) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228341803) (lf 1117009263874179130) (lf 4228341803) (lf 4228341803)) (node (lf 123160269275294) (lf 1130511270421233712) (lf 123160269275294) (lf 123160269275294)) (lf 3375457)) (node (node (lf 999903581552459926) (lf 1026915279751823404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964839556) (lf 1080969472141819968) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1035922481624170540))) (node (node (node (lf 13221666949) (lf 131948912394251) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 8043699249423435006004) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353741) (lf 1130493675819008012) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 107764488110112) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 981868288764755992) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8486421108292781178934) (lf 12148170915) (lf 12148170915)) (node (lf 8120901657) (lf 138000520839200) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943))) (node (node (lf 14563877013) (lf 8486457122796149047324) (lf 14563877013) (lf 14563877013)) (node (lf 69823350956091) (lf 123153758814266) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958062288) (lf 138003608961118) (lf 123709958062288) (lf 123709958062288)) (lf 3342703)) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 981901273039814740) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 7010456383720266088468) (lf 69826438291535) (lf 69826438291535)) (lf 981883680853491723))) (node (node (node (lf 1400971) (lf 8043555118842196099096) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1116991671688151092) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 936849888569327652) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83418980732527781374738436) (lf 7822194192156302082076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 1008906380545622070) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558295504352788506) (lf 1130507971080994852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 7969930293024530235454) (lf 3277119) (lf 3277119))) (node (node (lf 981870491076804746) (lf 1026906485403975708) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1441187619047604256) (lf 8412634137495366893632) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260036) (lf 1130517869235929162) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3416479)) (node (node (lf 11611185285) (lf 8486529189186280128556) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 1026940568519524438) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 7674728321559367811092) (lf 132507191877809) (lf 132507191877809)) (lf 105562444922938))) (node (node (node (lf 7527046286980976582794) (lf 810731504266543128) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9150620987438333214772) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 855775193363628070) (lf 3383707) (lf 3383707))) (node (node (lf 6641530511650192507012) (lf 8486313007608072929308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526455) (lf 1008911876090232890) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1103512761730449446) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 2214846491) (lf 8412526040109193527340) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 135255904018598) (lf 828744804203675660) (lf 135255904018598) (lf 135255904018598)) (lf 954848888546885643)) (node (node (lf 12282290339) (lf 7084369478396991160372) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 1008926171754922074) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 101165136658454) (lf 2007251) (lf 2007251)) (lf 1026926277485690944))))) (node (node (node (node (node (lf 286739) (lf 1026932871938015243) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 8486322028001467220020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898083468) (lf 1117012562812010586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 7231979443291280621590) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 819738703521300504) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1080962875072053300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 1130496975025029142) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 8781587019075087368230) (lf 3293453) (lf 3293453))) (node (node (lf 7822230220957885309060) (lf 819740897981153308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 136901614297241) (lf 1116998268757737530) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 1130507971483648042) (lf 69825498701915) (lf 69825498701915)) (lf 3539285)) (node (node (lf 4228112411) (lf 819749694074175532) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8486529200181396406336) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121098343) (lf 828747003226963980) (lf 8121098343) (lf 8121098343)) (lf 1116978478823964700))) (node (node (node (lf 4630618117) (lf 1035953265466703883) (lf 4630618117) (lf 4630618117)) (node (lf 58827831861283) (lf 7822284277342989189172) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1117024657037197418) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 101165405093914) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 8486457120597125791768) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 864791189785149494) (lf 12953460881) (lf 12953460881)) (node (lf 5973401625) (lf 138001058578458) (lf 5973401625) (lf 5973401625)) (node (lf 3244315) (lf 8781623053369664536624) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 85770363158556) (lf 18143619768341) (lf 18143619768341)) (node (lf 483381) (lf 136347495612474) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 1130525564072607792) (lf 53332689952801) (lf 53332689952801)) (lf 3539297)) (node (node (lf 35736342700049) (lf 94566456180780) (lf 35736342700049) (lf 35736342700049)) (node (lf 5436399685) (lf 981896877409255500) (lf 5436399685) (lf 5436399685)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909)) (lf 1116987274916986924))) (node (node (node (lf 1187973) (lf 6715317487938654404632) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 954862082821095476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521802424) (lf 936853181466918944) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 9150593950447406153752) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 8855392018564662329398) (lf 1482805) (lf 1482805)) (node (lf 136354476007636) (lf 138002265882656) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 999917876880851032) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 1080949679992782876) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 125352782102586) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 1103500668712976446) (lf 7181492323) (lf 7181492323)) (lf 3424627)) (node (node (lf 15235113123) (lf 1035922479141011500) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150593983432754987092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235950) (lf 855765297221861396) (lf 131957436235950) (lf 131957436235950)) (lf 1080962874132037643))) (node (node (node (lf 81000833945388945089052676) (lf 810731499703140376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 1103478675661520916) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 8781415882289246978086) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670547) (lf 8486276978811053899804) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1035927976967716918) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293511) (lf 972885277557702724) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1116978477548781596) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 9150539929242110165056) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 125906229502117) (lf 1035922479409578028) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 1117015860944044118) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 828747003898052630) (lf 132507124760752) (lf 132507124760752)) (lf 125353654517818)))) (node (node (node (node (lf 1204357) (lf 116554004594699) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 864790088797077556) (lf 12416589991) (lf 12416589991)) (node (lf 7449747535) (lf 1035953265735155812) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 1026904284635545624) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 954863182198292534) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 137998776188950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 101166478835754) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 8855256896282189807644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622745) (lf 1035940071326974010) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 1130517867088445482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490135)) (node (node (lf 6375858207) (lf 819749698637578284) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 1026926276613275712) (lf 117111747289221) (lf 117111747289221)) (node (lf 925797) (lf 765688905285763084) (lf 925797) (lf 925797)) (lf 864785695783780396))) (node (node (node (lf 1220741) (lf 125352782102539) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 8412580087702768582708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 1130484879725854732) (lf 7583965261) (lf 7583965261)) (node (lf 7986798679) (lf 101166210138144) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 981868287690981400) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 8486367065097252634678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 1130517866014703642) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211553) (lf 972881985465417790) (lf 3211553) (lf 3211553))) (node (node (lf 1261056275853262868) (lf 8412580074508629049372) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 532525) (lf 1080983764853276730) (lf 532525) (lf 532525)) (node (lf 1585320401054597152) (lf 16443179078) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391851)) (node (node (lf 87046201075363972919820304) (lf 8412580083304722071596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 729159) (lf 9150611993433217990732) (lf 729159) (lf 729159)) (node (lf 62129856929895) (lf 8191327223218675843084) (lf 62129856929895) (lf 62129856929895)) (lf 819754091852234763))) (node (node (node (lf 1138699) (lf 8412417942723020161048) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 8855392017465150701620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653840) (lf 137998105100300) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056413) (lf 122052099489824) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 1026904286380720152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 1116992771199778870) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007576) (lf 138004682096672) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260721) (lf 7969876249829001691198) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897410068490) (lf 8486511165991677591580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 126452293746746) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603)) (lf 3408249)) (node (node (lf 88255274414894044026257412) (lf 8486484153190006341676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8043708269824413548682) (lf 8855473099850629562452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 972858889278324756) (lf 131407076245678) (lf 131407076245678)) (lf 100064886734902))) (node (node (node (lf 112711552868493) (lf 810731501582188568) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 1103486372243030036) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 101166210400294) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 810733698726395932) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 9150666024534118629430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130507971215212582) (lf 15101305051) (lf 15101305051)) (node (lf 3293515) (lf 1071975465952673862) (lf 3293515) (lf 3293515))) (node (node (lf 86322065875085) (lf 6715425585324827770924) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1026926274868330560) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 7010429357724455305228) (lf 61029808365639) (lf 61029808365639)) (lf 83568655269899)) (node (node (lf 1368103) (lf 1080958476085968940) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1080990361923141718) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 828752501456273430) (lf 974899) (lf 974899)) (lf 7114014731)))) (node (node (node (node (lf 1335435) (lf 136348770959446) (lf 1335435) (lf 1335435)) (node (lf 1450149) (lf 1008905279020417076) (lf 1450149) (lf 1450149)) (node (lf 6375989319) (lf 9150666049822886068324) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 8781623039076013375510) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 7822284261949826400280) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 1026920777309962294) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1130525562327777302) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 7231979454286396899370) (lf 3211543) (lf 3211543))) (node (node (lf 100615985504407) (lf 918820090991296540) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184537) (lf 112158642372666) (lf 136902151184537) (lf 136902151184537)) (node (lf 1008928926708908190) (lf 1130534359763107882) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 12819095703) (lf 94563771826220) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 1080969471202246720) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545429098570) (lf 76970511826956) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026915279751708683))) (node (node (node (lf 11074117765) (lf 1117019160754192486) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 9150449850652492824628) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085573325) (lf 134699569905676) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 936845484885409824) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 8265123213309972791320) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 918834385313693750) (lf 3557187619) (lf 3557187619)) (node (lf 8120967257) (lf 137999715434528) (lf 8120967257) (lf 8120967257)) (node (lf 3309861) (lf 972885284000301124) (lf 3309861) (lf 3309861))) (node (node (lf 14563877015) (lf 864776898818342940) (lf 14563877015) (lf 14563877015)) (node (lf 368669) (lf 1035951066443415610) (lf 368669) (lf 368669)) (node (lf 123709890961617) (lf 138002669437008) (lf 123709890961617) (lf 123709890961617)) (lf 3244399)) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1035940072937799756) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 6125012668180596998164) (lf 69826572574799) (lf 69826572574799)) (lf 918833285130780683))) (node (node (node (lf 614411) (lf 702645113209454616) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1026919677798563892) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1130488178797658132) (lf 6107619411) (lf 6107619411)) (node (lf 137455329968348) (lf 7969759141945038684196) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46732801155093) (lf 6641602571436743295004) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 981884782781349942) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1103478676735262756) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 972881979022819390) (lf 3408183) (lf 3408183))) (node (node (lf 711654513434574986) (lf 8486529180390187106332) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592289) (lf 1117024657037197370) (lf 4362592289) (lf 4362592289)) (node (lf 6778560549) (lf 138003608223814) (lf 6778560549) (lf 6778560549)) (lf 3539321)) (node (node (lf 125905692565667) (lf 8412724198492798189612) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 1080980467258097748) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856716849) (lf 936849887495585812) (lf 62129856716849) (lf 62129856716849)) (lf 1116992772475125814))) (node (node (node (lf 6346382602072256233604) (lf 8486313005409049673752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1026919679543509044) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 134700107087892) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 810733700605444124) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 954868679756480570) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (lf 3457357)) (node (node (lf 990878240020267148) (lf 810742496698466348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 7969660049559096819724) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 810733698323546123)) (node (node (lf 10847144912192639614982) (lf 1080958477025542188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323589) (lf 8486511200076538052698) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 7674593214670058078230) (lf 2023669) (lf 2023669)) (lf 136348770959418)))) (node (node (node (node (lf 1597603) (lf 1117012563684425818) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1080962874132086836) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1117019159479009382) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 855768595756744730) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 864774699795087384) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1116992771199549494) (lf 16174686381) (lf 16174686381)) (node (lf 6510288983) (lf 1130493676758532122) (lf 6510288983) (lf 6510288983)) (node (lf 3408153) (lf 936849889374634032) (lf 3408153) (lf 3408153))) (node (node (lf 100065759912082) (lf 1008892084880883740) (lf 100065759912082) (lf 100065759912082)) (node (lf 4228341787) (lf 116556688949306) (lf 4228341787) (lf 4228341787)) (node (lf 122610177917086) (lf 138000521019440) (lf 122610177917086) (lf 122610177917086)) (lf 3408225)) (node (node (lf 53328528793629) (lf 1035922479140782124) (lf 53328528793629) (lf 53328528793629)) (node (lf 5839052867) (lf 1116998269160849472) (lf 5839052867) (lf 5839052867)) (node (lf 16175177957) (lf 828755799320117260) (lf 16175177957) (lf 16175177957)) (lf 94565113888779))) (node (node (node (lf 13221798021) (lf 136348770959466) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1130494775330652172) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 12348604448) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 8855419023669752184856) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 918834386655871030) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 16443179040) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 972888582535184458) (lf 3260711) (lf 3260711))) (node (node (lf 14564139161) (lf 8855392004271011168284) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956087) (lf 1035953265466703930) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823844560) (lf 138004682702958) (lf 123709823844560) (lf 123709823844560)) (lf 3375473)) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1008922871206690900) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 7231817312605183361044) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026919677798285323))) (node (node (node (lf 1663115) (lf 8412490000317058220056) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 98964502921268) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1130493676355878932) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 972878685588357156) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86321931657363) (lf 774704903586414620) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 8486529194683838267446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 1130514568150859812) (lf 122610379350171) (lf 122610379350171)) (node (lf 3350935) (lf 8191291221909447508030) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 1035913683316555804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 918839885556187200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 1130525565817438282) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359103)) (node (node (lf 15369347237) (lf 1026915280154820652) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920104516) (lf 1080983764853276758) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507057660081) (lf 7969876226739257507860) (lf 132507057660081) (lf 132507057660081)) (lf 116553870163979))) (node (node (node (lf 139275) (lf 819738698957897752) (lf 139275) (lf 139275)) (node (lf 8781505959783715651750) (lf 1035926878798266420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834291348) (lf 1130488178931875862) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 8781505954281794551846) (lf 3178765) (lf 3178765))) (node (node (lf 7822122132367603810436) (lf 810733701947621404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 1026926274868150330) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 2214846487) (lf 8486313016404165951532) (lf 2214846487) (lf 2214846487)) (node (lf 5704884293) (lf 8486511185782886891584) (lf 5704884293) (lf 5704884293)) (node (lf 1108016365720846502) (lf 675616914617319436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870486713761803)) (node (node (lf 15503515811) (lf 7527091336166825705524) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1035947768177016922) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 936849887629803542) (lf 2007219) (lf 2007219)) (lf 1035933474257109003))))) (node (node (node (node (node (lf 548899) (lf 1035940071326973963) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 8855256909476329340980) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 855766397270605846) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 864774695634288664) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 1116991672091082804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 1130500273559961622) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 8781650069469870669862) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 105561572507706) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 1130511270018580522) (lf 69825498701911) (lf 69825498701911)) (lf 3359063)) (node (node (lf 6375596059) (lf 7084369473998944649260) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1026926275271098432) (lf 125907840311491) (lf 125907840311491)) (node (lf 925799) (lf 7010456379322219577356) (lf 925799) (lf 925799)) (lf 810742494416699403))) (node (node (node (lf 2483200005) (lf 1080989262411497483) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 864790090273521716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978771065200842) (lf 131949851967594) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800679) (lf 909828290133966874) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 8855392002071987912728) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 1130507970409906202) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 104465953243198) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233367) (lf 7822284264148849655836) (lf 48930482233367) (lf 48930482233367)) (node (lf 483373) (lf 8456421434) (lf 483373) (lf 483373)) (node (lf 53332287299617) (lf 1130534360165761072) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)) (node (node (lf 53330676293657) (lf 7527136367765052981292) (lf 53330676293657) (lf 53330676293657)) (node (lf 581701) (lf 9150593979034708475980) (lf 581701) (lf 581701)) (node (lf 15906480301) (lf 972878683977744396) (lf 15906480301) (lf 15906480301)) (lf 94566456066055))) (node (node (node (lf 1253509) (lf 702645108646051864) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 8265096207105371308084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118928) (lf 134702523580428) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905573990584) (lf 972881979022753824) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161207443) (lf 1008889887871205400) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 954863185017077814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159866671256) (lf 138002668584992) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178801) (lf 1071975470918910040) (lf 3178801) (lf 3178801))) (node (node (lf 85231410240267290920763402) (lf 1116978477548617756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 126450951569466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459491) (lf 1130522266477199422) (lf 7181459491) (lf 7181459491)) (lf 3506547)) (node (node (lf 1351717) (lf 1116987273641639980) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8855464092651374805076) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 882786895388737556) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080962875944468532))) (node (node (node (lf 81000834017446539126980612) (lf 7084360455804573614104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 8486511179185817124916) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 1130500273425743892) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 774704904928591900) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 8855473083357955145782) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162443) (lf 7969930296323065118788) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 9150666010240467468316) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953518256) (lf 954868682575216704) (lf 12953518256) (lf 12953518256)) (node (lf 7449927751) (lf 6272559594774731063308) (lf 7449927751) (lf 7449927751)) (lf 3506559)) (node (node (lf 125905692565637) (lf 8855473077860397006892) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323595) (lf 1080989262411497558) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506990543024) (lf 7010456384819777716246) (lf 132506990543024) (lf 132506990543024)) (lf 126450682773515)))) (node (node (node (node (lf 1335429) (lf 1035944469373550603) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 954862082686664756) (lf 1450151) (lf 1450151)) (node (lf 5302214727) (lf 8855473108646722584676) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 1035911484024504344) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 100061329965110) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 1130514567211335702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 909828291207708714) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 9150404801462079504412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 112157300195386) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 1103500667370799146) (lf 123710025195727) (lf 123710025195727)) (lf 3391835)) (node (node (lf 10671579287) (lf 864785690750566444) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1035933474525855808) (lf 125907840311429) (lf 125907840311429)) (node (lf 991333) (lf 101164465258508) (lf 991333) (lf 991333)) (lf 918828887084204043))) (node (node (node (lf 1351813) (lf 126450951569419) (lf 1351813) (lf 1351813)) (node (lf 783720904639398026) (lf 8486367063997741006900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1130485979237498892) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 93463186325536) (lf 7986798647) (lf 7986798647))) (node (node (lf 1450129) (lf 1008889885857857560) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 864791191127326774) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1130525562596212762) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 1071961177267748926) (lf 3244321) (lf 3244321))) (node (node (lf 10268893333) (lf 8486367050803601473564) (lf 10268893333) (lf 10268893333)) (node (lf 532509) (lf 1117012562409111610) (lf 532509) (lf 532509)) (node (lf 123710025212121) (lf 16845832262) (lf 123710025212121) (lf 123710025212121)) (lf 3441003)) (node (node (lf 87046201075363972919787536) (lf 8486367059599694495788) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 663621) (lf 1026932873683042380) (lf 663621) (lf 663621)) (node (lf 69826572574827) (lf 5682272796012252938260) (lf 69826572574827) (lf 69826572574827)) (lf 98959939239947))) (node (node (node (lf 106507) (lf 8486204919017992585240) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 9150539922645040398388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 1071971067906097184) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 100064014549046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454554264) (lf 1130494776941264932) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 8191237178713918963774) (lf 3309873) (lf 3309873))) (node (node (lf 87421711769747) (lf 8855446047466539712540) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 131948912394298) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1130534361507938372) (lf 15504007363) (lf 15504007363)) (lf 3424633)) (node (node (lf 11611185315) (lf 981879283881033772) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 9150621005030519259220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1974385) (lf 828753600833699860) (lf 1974385) (lf 1974385)) (lf 1026920779927552054))) (node (node (node (lf 95118293049477) (lf 8043591147639215128600) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 1026919678201331764) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1130507970007253012) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 909828290939273254) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235077) (lf 7084360458003596869660) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 1080963974583681078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 134701315047462) (lf 14832853205) (lf 14832853205)) (node (lf 3375437) (lf 1071978764487606342) (lf 3375437) (lf 3375437))) (node (node (lf 86321998758028) (lf 810742494819418156) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1080969471202082880) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 981868287690473483)) (node (node (lf 30239724199971) (lf 1116987273641803820) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793849485) (lf 1117019159478976598) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7674584207470803320854) (lf 811091) (lf 811091)) (lf 9329000506)))) (node (node (node (node (lf 1597579) (lf 8456421387) (lf 1597579) (lf 1597579)) (node (lf 1515685) (lf 1026919677798334516) (lf 1515685) (lf 1515685)) (node (lf 7449731143) (lf 1080989263351119972) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 747682203089240090) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 864774697110732824) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 1035927976698921014) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973401685) (lf 1130534358420930582) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 7969849217236121141290) (lf 3227927) (lf 3227927))) (node (node (lf 100615985488019) (lf 954848888547131420) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622809) (lf 1008922871206674490) (lf 16711622809) (lf 16711622809)) (node (lf 123160269373598) (lf 138001058758704) (lf 123160269373598) (lf 123160269373598)) (lf 3277151)) (node (node (lf 14966579351) (lf 981879282807029804) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 105561572851776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098538) (lf 999876089398689804) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026915282369413164))) (node (node (node (lf 13221601413) (lf 126452293746699) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 864790092957876276) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 137998104789004) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 999895880608120864) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 8412697165899917639704) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 8043699250522946633782) (lf 3959873587) (lf 3959873587)) (node (lf 6510288921) (lf 137999849668640) (lf 6510288921) (lf 6510288921)) (node (lf 3162407) (lf 114361557975110) (lf 3162407) (lf 3162407))) (node (node (lf 119309428007063) (lf 8265060165114212745244) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 123152416636986) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 134704671424600) (lf 123709958095064) (lf 123709958095064)) (lf 3285391)) (node (node (lf 2886000675) (lf 864785694911365164) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 6272586620770541846548) (lf 69826438324327) (lf 69826438324327)) (lf 954862082686615563))) (node (node (node (lf 1155211) (lf 6641602569237720039448) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1035926877187522612) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 134700106776596) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 8781415881189735350308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 774704901707366428) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 8412724203990356328502) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558297154224275482) (lf 1130500274499485732) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 999903577189695550) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 8855464061865049227292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 136347898544186) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 134706147213382) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075)) (node (node (lf 125906229436579) (lf 8486511174787770613804) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1117009264277127252) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 972878684514615316) (lf 7583965233) (lf 7583965233)) (lf 105557411708935))) (node (node (node (lf 7526974222789667537028) (lf 8855247886883911794712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1035926877456089140) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1130517865612050452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 117110136348821) (lf 8043591149838238384156) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 105558888153146) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1103500667102363686) (lf 15101305037) (lf 15101305037)) (lf 3490125)) (node (node (lf 120956816359564) (lf 8043591158634331406380) (lf 120956816359564) (lf 120956816359564)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 5682272791614206427148) (lf 130857387704486) (lf 130857387704486)) (lf 85765799510027)) (node (node (lf 10847144912193109417990) (lf 1116987274044571692) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 7674638250666331865110) (lf 2056437) (lf 2056437)) (lf 9329164346)))) (node (node (node (node (lf 873787397950750852) (lf 1035951066443415563) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 32438747504683) (lf 1116991671687921716) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040730831) (lf 126452293779558) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 882790193923620890) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 8043699234030272217112) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 100064014319670) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1130494776270176282) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522841) (lf 972878686393663536) (lf 3522841) (lf 3522841))) (node (node (lf 100066162573463) (lf 1026906483658801180) (lf 100066162573463) (lf 100066162573463)) (node (lf 3959775259) (lf 119852807929914) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 35736342732825) (lf 94565114003500) (lf 35736342732825) (lf 35736342732825)) (node (lf 5839118407) (lf 9150539935839179931724) (lf 5839118407) (lf 5839118407)) (node (lf 16175177933) (lf 7969759128750899150860) (lf 16175177933) (lf 16175177933)) (lf 94567328989228))) (node (node (node (lf 188423) (lf 1117024658312331376) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8486421107193269551156) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 1103475376589717516) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905775325369) (lf 114361557975072) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 981868290106933272) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 918834387998048310) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 16845832224) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 972891881070067792) (lf 3309863) (lf 3309863))) (node (node (lf 972878684850667668) (lf 9150539909450900865052) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216705591) (lf 125351439925306) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 138001460543550) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 15235063971) (lf 981879282807259180) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1026937269984608340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 693635711173345300) (lf 132507192058063) (lf 132507192058063)) (lf 1026919680415924276))) (node (node (node (lf 1155085) (lf 9150359763266782461976) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8855419039062914973748) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1130494775867523092) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 7231979450987862016036) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516071190675) (lf 8043555121041219354652) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503480342) (lf 8855464076158700388406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 1103500666968145956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506497) (lf 8191327250706466537534) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 8855473069064303984668) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 954868679890862144) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099004218327990436) (lf 1130534361910591562) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 12148056197) (lf 8855464070661142249516) (lf 12148056197) (lf 12148056197)) (node (lf 12248998395249496195084) (lf 1117012562409111638) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507124990160) (lf 936830091722801172) (lf 132507124990160) (lf 132507124990160)) (lf 5771837451))) (node (node (node (lf 139271) (lf 7084369463003828371480) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 1080962874132480052) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 137998775877654) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 936839987327451174) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957885309074) (lf 8855247889082935050268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 136902151184567) (lf 1035933474257109050) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832738461) (lf 1103478677137915946) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 4228128799) (lf 8855247897879028072492) (lf 4228128799) (lf 4228128799)) (node (lf 6778626117) (lf 1008911876761583680) (lf 6778626117) (lf 6778626117)) (node (lf 7584145509) (lf 7674521151578461880332) (lf 7584145509) (lf 7584145509)) (lf 1026906486276390940)) (node (node (lf 12282355879) (lf 7822239241346715402292) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132676) (lf 8855473103149164445786) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 972878684648833046) (lf 2056439) (lf 2056439)) (lf 105560230330379))))))
set_option maxRecDepth 524288 in
private def p25537 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c7808efc869719240cc81951aca0d2c64b422386a619b468a8649063e265c4e782230f261e447b2805306d63dd21a5cd59091226fa18fcf650cda3454029831f0f4e1eac4d289f104461dcc1a5835313920dae04480971ee10d2e1a486750cda345418f8773069a09dc1a489f1134a3d941b5834b0c1617fc64b82ef0db20c0c17b830108aa27dc4c188610c463bf41598f050e961d7c3a04773833206546b28c970ee635624e4c66d1a2a0c7c4e48f6786ba34f24e4c3530cda34544d289f104461e9c7b280531a4e27240cc8d65199a27540518f5c93930d4446ec2fb06cd1dce24489c88cdb016c7b3431f9ed20d4c18f88dd1eca014c7b98d650ee60224047809704aa09dc1368cfd1a4e0104336477380a60d4416a82e305ce33f402081b704be07c435d86690d160d9c7b282a5199a1dcc04c8407083a020c0528d628ee73334326805700b2314c0b98cb102c61dca7b9c0531ed20d4c18f88dd1eca27547b9835105aa0b9c67e8041036e097c0f886bb0cd21a2c041809b199a02740528c531ac6015c7b080991962106c2698d5e9ee72754324808f012e095413b826d1ec233f46938cb100823d7426988df013e3dcc6af4f7787d20f427b4cf69063d3dce1e88d6307d2314a18fc8dd0c920c7c6b28f73069a270604b851c8db3270405a80bb0db13dce64b803f11ba3d941a98f730112023c04b825504da09cc6938d1500a619b27b9c8dd1ee90c7e64b803f11ba3d943248509063e01542698cb100b205747b380b51a2a27041a98f731eeb0d4417d8d3c9ee701647b28089012e09547b8c26d0cda349a4e0c03f06920d3416a825504ee043c67e869b036e07c44cac6710d7d0c7e28285090a02237432686491abe01747b38d151382265418f8cb102ba006c1ea841b0a7123763268649010e023404a8199032235946588ccd0a12141426989e31abe0f4446e89c102e60fa429c4f6f8ec21cb63ad872c9edb1afc7b5c0830ce21a3a7b4c67506913d863248f609ecf09cc1184f65999a3d8e0bc864902f605f46588c971ebf01647b0475d836e07c21b5c75d0692272c1b5808f0126025c12a827704da09cc67e8d271a2a01040298f5f1ec632c40bd8ccc9ec719240ae80c3199a05f464b4f61818605727afc3530cdb19b46664f5d850a3d6e0418f3d8d8e353e3ab868691bf029c14286c70cc21a1c041840b1ab119b632480a3050a1b1c36686610cda1a1c358808313aa359428c851f035a057c4f1815919610dae3ae89cb0c96192430385f706a2023404a8179033206540c882311aca325c6588d15007e02ec1b58d5f07aa0dbc2ad436b996233344f189d500a2193432484d3139e265c11188df029205cc0b886a30d4e00cc03c86650cda0f5c34486eb077e020c1b580a51a9e0fdc6b149e382be05840b18c7b18a600cc03a49d5882a35624e5c08701120d423aec75d0bfe17dc181864293870d9c1a6485d8152012a3aec64b0c0e17dc2ae885d0b12164432582150eba17844f3485d8c0e17dc325855d0eba27a4325858713e608542f0475d8c0e17fc10185748db319cc658467b83c22eaa339c6490cbf01640ae434b8ce60d2c4f0865f05c234f233ac2e31a79197e30385ff0aea16244ed434b8db219244e589e3066e0d2c32f875d0ec619ec33a86fb0e16275424984c3097a270c42e89b9199a18a422a848f024a11924eacf3d0ce50d2e32489cb0696278a36cc6491396278c4ea85051aca066436c80970a310d2e28489c286930d2c04983488ce71e5c4cd8f5b04ee181c2ff86730aea276a7adc23106a234540c8831f196119ce4c486491396278c19b862b0cb61d84339874313360adc4ee85450be611544e14f5984f6173404a834c9eaf192c1a182a71e5f17842f3841f0b991b660cc8f2f06a119e633c86d89eab38442b48df29ea7185418986429e9b0ca447146778cee1d4a7a5cf4d0eb93cbe19b89d50a023d2c4f089e30c3e3d3c3ae867b0e963cba7a8c06b08093d3e30f865c9e8b186c7a24f4d8cf61d2c31e4f4b9e7e3d2631a861505fe190a7a3c62d074212327a2c2b905993d0e0cc834d1e83025c28d4f3d9e7a3cfe4d6832313353cf631a861505fe191279dc6150c85190630a86409e73187c31e41bd837a007a79bc6ff08c93cd6315865c8da71d7c3694f338a523cc637e875b0e393cbe25a863c9e5b042416e4f2b8c2a0c4c32247458e8a17ca37fc7510dfd1b5e33a86d705b93ca62f987110ea21d12383c48d0df60aae3af8706852f0aac14b80989e4f13fc03581729e4b18c42508109091d3c8e30385f91e113c86138822e8e7b1d743af873c889b1d3c3a8871e8887110c045844c9e3f125c78ec45108c53c6e006801b07292eae30d830705952ea65d48bab0afe162c5d94bab977216045d84ba9975a2eac2c28ba89e331adc3ab86c69e2f1cdc34c41bf8122007a0dec1bd037e184a78ac5df0bce09bc789c425013110ce20484329e23169c32a46478c2a191a787c41d0895145e30d81e10ac5144e28b80950a253c36058804a9e17189425c863c9e1313fc32a4f0789ee1952782c5430be53c0e32d8f018e963bfe3af875c9dfb188c253863c8bf7180c2fd83050986191277dc6250c793be622c845b003d3bde0e0827104093bd6281845509a92dae25184b516d52dc65b8849d17012e9e2168431174d) (q (ReplayFast.packedGroup 6 0x10ec0a183d1195510363248407081a106420b8f61189a354c6aa805d07a208f428c843b1f2727944f585af04c50f0e12e8649139a26744f289eb0b5e0f0a7c8c17b02c6020c0328f8f8d0e1d5c33e4f69832a3da4139834d06a20b8c1b34f6980fe17fc303857d032a27d411180290c9632847b480b11f0a174c2f08f869f1b015c01580749f172d342d78b469f0f19245ff8b490286257a7c2c64d1eee012c09781709eef1934015802d02e93da61118d09082e06544fa8cd900fe1ba42ff86070afa00a412e864b0c92178c68680a70baa2ffc5a483c307520e940448d111a0e04d47c44c0d883630327b0c413082e35423b9c68b01051b8e3a486e2878706544fa834d06a20d4c16a828b0d8e198434386b7010607dc1e1473598362d2411082868dd301040218cf08787051464f42e1836208d203ec1b703e500a603f822319ce0b847b0807d013600a40ca8f691a021cd41e18d21078b029465d43c3805606dc0ca89f51946015c13383c50d7219941e18d25083a1eaa1e2c19504ce3e1416a87728787015c62486c30dd20f146068d1f0b26134c11483c3046e0f5c03c4c0d80ae19247bb402980fe088c17080291ed23d8404d8d170e6b00ac6738d01036e015c62482670082192c30385ff0bee085c2f0857519ae1574126856900f207cc35d86690e6a303469085d113ce16f468dc221169130361fb83e91a36347c2aa8593181900a66438f61013601f41708223189201fc6738267012602540cc81911a4a328c65d80bb014a348433882170ad200a2338c60b0bfe0bbc1b4c367069100a601580570082192c66b81b303e61ae435f86650ce2198c3728f87003a0da411a8009049a00a403c83f71a353e1e32483d51a3e34741b6848907453d8617080570446312403f8ce704ce01047b0809302f20644651805101061a2c33486bb0ad207cc0d881b7046a34027b0c2e100ae01fc67382231f163d847c34f6984e63da27c5c05100a6328c680867304e6006411a4f879892099c02080830d1619a435d8f8505aa0d441398d01036e3e2a7c2c04103e21d740d88d0104e608d27b0c0571ec10b861118c4900fe339c13380411a9e3114336804f1a020b847c28f8d1f0e020c1a8808f1ec332ec0bd817d19463d846434f8d836e099c020868b0cd21aec7c5c56903e53e167c28c449f1300c402542e180fe339c6a7866d1a0206dc62282231892099c02082d503e21aec334868b05c23e1e02781791f0d0b866738d4f0cda34040db826700820b540f886bb0cd21a2c622804f18920b847c3c0831f0b027465d4c49882e34721e2c4190836347c68e859306da134c1e242e185c227d4651817b197527d602c8f608f57192428e42e1990e05f465d407f84ee01fc0bc8f6884c7279c4fa89ec80ff088c170807f04c51e6e3d5879f0b6e1e6a4fac5b713e9098e13b821106ce0d241a682e70332345c1318053189208f404f8d3b1912106401f8f6581061a1c33086c70ba60a1a170c07f1a9e19b413b82231a060b847b2835085130a240414f838b2634c27c0c063050a19fc364c7590d913df602e841b013101fe105807e9ef31d2434b4b9b97362e542db8b909ee71a5c782c7490d150a2634782890ce21b3a69ac043191933660288053194101fe13b807f1ef1273e66c82391a0501fe03f821119b101fe03f82111a2d01fe111827700ae3d9c7828f65036a06440ca819902f20254325824d0c0e17fc11c807f05c215cc102407f9a6a015c324807f0146029c4e78cc71eee331269ac26300a634d436386610d0e322469d803f0832020a69ac26300ae192414385d5191234d401f89cf1eee34c27b2c191032a06640bc8d01194232146898cb904ba014401f84190146020c34386610d8e340c12e82e106920d4c2e9828a8d4f1cdc35349cf84c6014c32484130b26273c11486c30cca1a2404180a31936134c6654f0583f60d2410883668447192c1118f0500ae3dcc4fb82771eca09347b3c1c104693d964fb8d3d06ba0b841a449f79eca088c4fb8d271efa06547c08f6706913e0630585ff1eff08641774f7d84da0a641a649f79ee6338c67e81b31e0a015c11182370c9609fc1268273046a006436c8cb100a227dc7bd80a3199927de1398f0500ae27dc20389d5013206646b24f7b84b201040418f5d0d160d4c33483490d760b540f84f7986a20d3417083669eeb060c0854f73842e34f27b8c7570d6d3da61a888dd06993c16782808d1ed13c161118d4f0c963c1410a82509ed3088c6a7826d1ece0d327b1c7590d453c1662982231a9e333404e8f6304da013c11b8649048608d46718019003a008c36c8cb102c6018c33e86610d423c141a68095033206541ea8d65192e357c05d84d302913c161118f671a9f192c127825300b609cc4e949f78446192c042808701120d3414f80a9049e278e12989d3837608d24e8c0830d4627263ac86888447088c69e46eb8d4e1cdc37548618d5606aa42dc0831a9e1aaa3d3c6490f2701640ac479193c6058c02b8c528ee70d24348c35104da0d9a111c2230432349a111c66d1a2a1a4411146d9832219ca348c239042e338a33ac1f106d71a6439b86bc86971ab418fc7590d21088e18f834b04460d2433a8649063e274c1a58223069a09dc1a48f650cda345430585ff066e325c17786d906060c0431489d110b6) (ReplayFast.packedGroup 6 0x2cfc65387ef0bee182c30385ff0c9627c419d833f1362262c15382fb13da0bac10382030aba27942bf89dc95d727c419f898a955f2abc19c833f172d2abe575833b155d2cfe59f87ef0646083630385f70426192c2ae8b4f041a17fc4d88b87053a2e542bf8579171d2d3e14c8313054e27b44ee858b13dd2cfe4fa87ef0c1617fc1768b3f053227c45a7898a967f182c2ff82ed0fde2cfc5578b97169f0cfc6944b3f8c1617fc17687ef1a520cec19c8aea8fdf182c2ff8b53133e0a7414c828d169e2c043f78fa713ea2cfc1768fb4967f2d3c2fb86070bfe192c10682130aba2cfc2bf8579168d3e9e5a985f70c0e192c653833d1532329410983030aba2d442c58b3e8fdf0d340c88baa8503182c2ff832716a60a043f78fa31f4e27d47d681911f0e0d3417782a704062d3c5a385c51f353e9e1408bab843232923f7c281064e2d4c2fb860b0c0e192c3f78ca7194a084c64e855d167e072450d8bab05ee2c04797c33d15311fbe5a9860b0bfe27d43f782ed15320d8c7d38b008fdf17dc303864b0426157459f832d16020c4c1538b510b162d3a140c32716a617dc30586070bfe192c7d987ef13ea3edc1408d1906ca2c0419e8a9905e60bdc1048a1b19ae15740e48b3e85033edc1408b01060e0cc450d42819f6e27d45a9860b0bfe192c1408b4f1f720cf454c82f3040607fc7974fb9846e3ea46828239042e336a7dbc9f516a6182c2ff836105da2c047daca991f4f0cf469447ef994a328c1938fb3194e1fbc5a982370c923e9c0448093012e085c64e823904823284619823304ea003c65880790cae32bc28c8fb5169e0a041b28b009f6b192c21d85e29f4f0c9c3f7823704623e9c6504fb3846e19b47ab8ca11f4e32927abcfa303223d5c7c38d169f6318a4283865c9f5f35042098d4a9f5301647d44fad9f463eae0c883509f5308cc1188019012619ca7d3c219042e328c11c8c9c93eb063c4fa4fa580b2192405f816d02b53e8e13d826d00513e6e2d982229eaf06444fa860b0bfe09fc014827b1f0e0d441a68f5705dd3e6665085931955270e2f385c886d33e6413f83691f323e6c13f802904f6182c2ff82ef032a270a7d0c6070bfe334a7cfc41f01313e7621285189f3709fc01483671f353d5e1018f570b893e6e1a482031eb13e6613f802904f63e1c04a85cd04223e5630385ff0af13e4e0548f8c98ab02fc36c4c2d9f2631546168161186531560b3816318a93e4e62c8c9b02ca30da683c0a3186d317662e81251901334e2bc85cc9877042c05d80b718a906760ce8c3b188119a60db856f03f1098e3a486ba833b090411e8cd280ff105c6784069807e020c7b9810e805301fc11186070bfe00a4034866904c633cc6418f950afa33c43388f9919ca32dc0298417007e0974325817d0bc2174c2b3819d1eb5098e034807f04c619c21e1c0a70105098e10b8669005201fc111864b0c0e17fc2f0857504c633747cc85d30ad20934669819d1f25098e30385f70c9615741e18f99049a174c02e8263047209046848c410ade02a40158c0f00f215541f68d069f3301743248273046a00741ea80951f0f0d34330c2fb06a10f0e0d9804104ba3da47c381f30ba61adc33086c707860a1a7c3c237047219b46854f7b812a0d42334c2230cd2164c7cc802900fe3e723cdcb8f173616cc5cb46699f3e3e6c7cc80410446104c02a802904ba3dec336879b197205f4041868b0cd21aec10b8cd30ad206cc0f9479b8cda1e6a7bdcf9b0c963dec10b824c9ef7353c02b82371f3e3e64111841300aa00a403f864b0c92181c2ff8273046a00640d886d91f423dec0518c9b0bc215d42e9856917fe3e1c60d83b700e62ec27d0c17d0306326a7cfcf990446104c02a8069005201fc7cf8c8500b609cc1188235046e00640d88c7f0db2028c63e817b1ef53e7e2c98f9c8d931b241434f9d8c96181c2ff85e10aea174c2b48c1a9f3701fc0348670987708e461d4f9980fe33ac03f8cb7044601fc01480691f323394641803f0826015412e80a302fa174c7ad8239042e333a7cccc83007e104c02a825d00b609cc1188235046e006436c8c9f030632dc7cbc0a31ec93da6679856f1aa101a60348f691f2d19fe3ac867e9eb73d6c1434f9780fe3c141114f95814e027c67a8c0d18793da6034856904453c162b38cf09a37028c65b4035806a01d23cdc0a319711cd67c28f8c8ccb014c02081b700fa103611486b90eb21b0a11dcf050d750896020807c80d300a47b4823b00d1067668d8c1a80d306747b4805300fe1ba42ff86070afa06544fa8223005209743258069193e06dc03e86b70d72198433286c70d8608a42c98cab181a178c65680a70baa1cd2034c64b044a067403f85ff0c0e15f41118029081a178c2e9819513ea3e1c0348f84881b067403f85ff0c0e15f40ca89f5044600a4056840d0ba63e147c3440d8c961782112c19d1ed2014c03f85ff0c0e15f40ca89f50052088c3258649139a26744f289eb1f2608942c985b90bc630346798cab028a3dec1e1c0a3198906767b4805300fe1ba42ff86070afa06544fa822300520974326864b0c92353c0b9840d1f2a08f404f89cd133a27941e18f9311ca089404b85e302861e6c64f8c9b13ae06747bd4f9580a630f46198c3700fa028c0bd8f6c8f3719243cd89cd133a27947c988e50b26))) (q (q (ReplayFast.packedGroup 6 0x2c36326864b00be0f642008b0f162a16dc5864ffd8b262a627fdc41d1aa53f7e6ad8d630b263f7a7fccd15048a314a115c6a30d8608aa7efc6070bfe3f7c67a49c384f2270a7fbc3371a3a330c1b283571601334e30385ff19a508ae1908261030a01441154cd384de334a7fac41d084a358a7f9c1b11ed93fc620e851c9fdf1074299851884e33fbc6a88d09081209c46a94fef881e102c68582711ab53fb612d826519cd3fae32582750b923f542f34fe9884a14727f3c1b71fcb15bc7b64fe38ace2d1a7f0ccf91aca181c2ff8d551fbf15f46a5c56f168d091613582448447088c6a54fdd9abe181c2ff857d1ed22d327edcc4f049e3f6611e8fc09fab192c02d8231046a02640dd8fd49faf10fc04c4fd5815a094a7e9c05b04ea08d400e864908460f52138c41f0c0e17fc02d827104ea334a7e8cd650912325a7e7cd13188234342698c0d1a153f361908489163d3ee62ed8c451a4a30347dc4fcb992a134c6474fc98e92199a7e3ccb902c2318a7ccc1591f3232c27e2c339035108ae2c9822d0456001419a81468b6b122403445b18b6216d45cb4f619ec235642078d5e9f871a1c0414fc186ae3efe190898e9f7b3d9412d8d049f77020c7ad86870eae1b1c4ea8d050472336a7cdccd9194206dc7b64f3d882a32a2145c093011a06c40db8f9a84d3020c1ab8f3d0515099e7dd826704d233b27ddccfd04ca352a7dcc4d31a3d3db67b681f29f6f181c2ff857d168d105e20b8cc29f6b08dc1184fa7812a024c2e685c90aca173c7d381f69f67096404a80930b9a17242b285cf03e63e9e78c828a9f3708d465c47438eb61d0c2f94ad58c922b5419c833d16613e5e3248aa716f20cfc57c4f8f8a122bda7bfc32106813d9e68a824319c53d9613082571a313d5e61b8fa518b13cbe2078d5493ab0d5c14541b9812a024c10285cd0372338a170c093011a1d740f882e11971106620c89d4847708ec0fb4ad58c922b5419d8a9098771cdc36d474f93ea31fc0c88c8b06ae064c64a8c3b02f2024c0418f5d0d0e08dc3ab8fa90d8e321414582210b9e1d3c5834c3b882a3232613c4110105307e68c82d9190d304e05d818300a60c8416c814713da3de43524be393ca2c024e4c009010627243314b9584de17325c7cb8f1961090e0dd8242971f0c8468a4b878376093a122c057048a08c25a7cf8f01052cfe3ac8aeb8d12020a557c26f0bbd27de3248c3b0216016405a815a93e334041908d1893df016c138424380b6090c11949ed8176042a4c5c4550a06135a42dc26d06991ffe1918a1a848f19cc05f8176806b015c0558247006909c60e0827104691e7e38c866e8e9f27d404a81930b92325432b8c968e1f0034015817702b51bf642d81ac8d931cdc34646778bb61722206c6770e050da63ad870e86bb1d443a74281994e27d464542298e1a1c8c3b3420d8eb61bf20acc649050208341b4879f081a27d41ae8d19191600fc66080a302fa05640498095032635241148d05046a3d9c00e8ced07aa09646a0805508223d6c2e785c90ba6352a114c0a300a6095c1148d4b0b92173c7ad85bb882a34fa114c4190d9105664fa835d191633040be803f1a321e7c326864902ba056400c801b017e05dc3ff8d05045216ec6a586c9080e104c1ea8d408d93095c0298f968b773304645864d0b76107c2128d431a9214e469f852509122f8a2ddc64b0132172405685e684533464682825700a6028c3cf8649012e0f546a085bb04f233b433281b70aca08a42e186c30b9e1b222ddcd191a0a095c02980a30b76352a3ffc9f5191605f4051803f0c923ea411a8073012e095413a83d11a96350402a85bb88263d921aec9f506ba16ec3cf860b0bfe192c17982ed03fe3d9c10482fb049a262a1aec79f0c1617fc32583531316279417982ed03fe3d9c1ae440d86d2329c20687ff13cb0d4c5578f2f16a51ffe1068369194e10342ddc36513b910362dd820d19460da4653825b0502182c2ff82d503fe327c175804105f6103413a8cb1193605fc1ab80a30ffe3d7420b8ca89317267c4f8833b136110360208ca119b206dc206875c8b770da41068281131616ec64f498b994e1e7c7b3898b13ca267c4f8833b13620bec1b049e58c9627924c5cca70c96262c4f2c24d041232924eecaaf1601262e575899e8b7708341b481ed06ca16ea3cfc64b00b6015c127879e8b7716ec64d47ef80821d740f882e1194116ee1b48c9f008208346518ca704b60a040bf835701462c043ff8b97050a3d7419f86cb080e1d2435d81f71f4216ec6584369841a3d5c1b48ca28f3702547d0435d84120932106c2810c1617fc1068fa30f360d744fa8fad03223e1c1a682ef05320a9c10189ed0b8a3e6c4f2435d850208343f7834906ba32923f7c2810f3608347d185f70bfe1fbc14c835d054e19b44f68ca11316080c32189e50b0a27ba4c5cc9f04be19942b285b30b8a27da3f7c281041a3e8c30585ff069a06541078f7e8f3708347d185f70c16181c2ff864b13e20a7414c8c2706920d340ca879b13ba0bba106c7ef0bee182c30385ff0c962cfc653898b053a0a64557820d0676309c3cd82eb13bb081c101855d183e15fc609479b8bee181c325821306061574614858b182508363f78b3f194e262c14c8aaf051a0a7430585ff0f36080c10682ea8f3717143cd8cb09317) (ReplayFast.packedGroup 6 0x100416c8c91185e32341ec8b0d0ade0cfc5da4ab7848a087455b8abd20062aec67a4ab78c922adc5694abd8ade354c6268abb87b22af42db8abe956f2b941db8aba80cf014464b8d631ff23d9c6ac80bb00cd109e30585ff031a0bcc03486070afa109c6798c8f1abe3da48098d5c884f051402d826b046201a42ff818d0c160bcc55b842716552ade2ff86070afa192455b8cfd19e233e4269856715a52ade3248ab715a62b242b48fd11ab12ade2698d650ad2142a55ac911120a0cec48349cd8166107404c418d828a016c13589cd046901a60a2805b04d608d4122864d0c1617fc3258677080206342128069195e32a46538cab193e32b461989cd07b20bcc63e82d909122ad2034c145031a1094325864d048a19dc200805b04d608d410e864900d235046a18c4b1a9234fc4e683d909a6322c2448ba0831b09ac80285c880d301440c68677028a016c1358235048a087480f8271139a2adc6798c8f1aa2356c6278d5d04ca0b6405d8489014201a255bd01f0bfe182c17986e900a2091433b805b04d608d40d88231046e090c55b80bb163e134c595c29915a92c7e6b08d5519c23144033c36d00460f64050806700122c567e48680956f192c32684010c923f2c6488c2f07b22c245d2833f156d273600c860b0bfe0864175812086372d3c03341458c0e17fc18d818d1f3206146a08ced1a0a088c2c9857d1a7e2ff42b78145168d06364e68ca7203e06324e6d01f1399109e2698fcb05b233e218dc81b0bfe0c6c303857d162a3e64305842705e60c8458f8cf3191e357c7b482d9152d2c7e58a831b1f32182c2ff842705e61fbc66c8b2b0f56107458f4c95920a0cf44894b3f85b2323464b90191a952c7e1908f610dd22c7c64a8cfd19ea2cfc65b4c9585b2323464b90190ade3eda58fc5ff0c0e15f454c8a970b2633f42b58d58962b0c6c7cc860b0bfe109c1798d0519ca321416c85b58c0e17fc684857d202e142e18e8a968637182c2ff842705e6142c6538ca1193e31f416c901f195232bc244831b151d142e213850b0c1617fc17987ef19b216d440dc2191a5116d680f8cd30cee0c8420386e90c9a14e458a8fcb103602ec6798d511aba408c2da4b158c922a4458f8cf905b2325240dc40709a63f2c67c8ccb201202ec16c80a51526020c344868b0eb21d243518697028e0684085450b8c1617fc1798d051a16339464282d9190a192480f8d091a2612242698ac8884f3e542858f99084e206a3c8cd650c9a1e424aec2930131206e2ff86070afa02bc58a8d4119da34fc111881b0ade164c4ae4b158bfe181c2be80af0642330c6798d511abe15bc58a87e91f2f0a5404c4cc38c921474595c3211656164c5a986571fc12cae2ff86070afa35646b284d316551e4629c8f971ac5109e7ca850b080e1fbc66c8427083a1ba43c88cf31aa2408c7f38d5e8f2317fc285860719b23e54213857d083a022c3f7879119da34fc111856f0b262ff44aecb4702863e144ae479186421e4463dcfdf1aa51e4619085ff0c0e15f437484070f22164c1158b470eb21a2404180a5196e15bc6614791880e022c30585ff19fa33340db80a501061a243ac86a30d86089c11b8791028e02d405c8c7b025e402c08c4b3f814a2cfc1154f978c920c848068b290a4a3332213c42708523e5c6a08d5d1abe0c8432b8fdc9f2f3e5c6a48d650642164c7f04f978bfe181c2be84d31ff62cac5fe859304452cae3248321201a3e5c595500b84320baa285c6770fde402c6568c9b014a142c669500b99a619dc7ca87ef084a142c80590232022332c0529008a047356c0528cc4a0230c84326853909a62c7a805cd43014a33027cac2191a051fbe3f7826104be33b23f7d0111a09142e3748425080e19dc66c80830a163e543f78bab080e1ba4041868b0e921aec212902319da402c69f502385aa2b5410c8d312043134c69d47ef880e1ba4041868b0e921aec048826f20421fbc64f5021880e1ba4041868b0e921aec212860b0bfe0864175875d19da33cc67c84d315a905361138005036e053467984d319f13e5613782a71a233e542e2450b8d1a1cdc38b86890eb21a8c2038d051a1632846848d0d1a2632e426985250a1611fc688501f884a334a80cd019192d3ef668f8d010b26349a7b2cf651f7a340280ec5e70b89406e35e875ca02b17fc303857d1a26405c80a50198b26321280bcd150ade339280acd1519ca3214809c65705b22ba2808c26519c916d616c85b48cef107c33b418d8312063464a89f5195d2ff667682230c92181c2ff857d1a7e15bc5fe4f978ad633f256acad51f2d403e1ab8f96989331246934feb880e3faa601c6570bc2174c601500b8ad601f27e3c2311a09270e32589c29a233f1c6884ffb9ff634248058d3f1aaa403632483210cae2cc2805cd59083e354a804c425083e358258fc64916622ca42838b1e939b06140c38d48847708ec041481b844633b432486070bfe15bc2be881b17fa2cac60080990b5e09ac5ff8d05052208844e6467784de19da803c2a104610f4602e83d0a00b016c11882a30131400e67282451879312e62582451a093f1e30585ff1f8e048408d813705d53f1e0c280970122014400c80b5017a08d40a6814906423f1a800c0831ee604327ffc64907ab01741ea4f8b8b9e2d4c2d98b159f162d22587c5d51eb5)) (q (ReplayFast.packedGroup 6 0xbcc09988bf034e069428680830d921c5a0a5c06706ca05147f6818500a2181c2ff864b04fa090c0a5822700ae02a404c841d0bc61ba42be8669064231ec1e186890eb21b0c11681b7045633f2116c22d0b2633341ab85d7160519a668a8cb91a1a0d5c1b5c5d51735089e033814506ca090c326864b049e05cc1b58abd029619247f88067028a0d94121864d02e60dac0db804106423fb40c28051044e1d6434483c518f5089e19080510d8608ac113823d18a50dae325824f197231041ab816311b2053619389128297019c0a283650fae10240a684091fda052c3318cf884873fb47de8ce71a0227c469387eb16a62c0419e822b0eb21ae43348d1c828b051413a805b046a06c4118823700ce3fb40c28051048633cc68f8cc500820d5c0518f5d1f663faa121c067028a09d43cd864b00b609d411882350376094c0d88243084a02a404c424386ca1934324836b0152026420f85390dd21b1467a8cb7048633e2362c051030a3fb4545868b0e921aec32581f30aca40721b5c64d0c9232ec69280a909a6026420f85391a4214945ba8b2906762fea0a2c067028a0dac6798d0b036e010468f8cc506ae028c7d9436b828a025404985c90b9e17342b2808700ce3fb40c280510c1617fc1b28a99032e0bcc56a8791156e0c84015804b02460dac3628cb71a36320c1ab89d5007e2c0436783bb1ed51b16190818500a201040db807d0d7e1aec38c87490d1e1b141168227077608dc0418f8d0146057c6098c7e86d73fb40c28ce7190e307c020807d06d627b255bc197156d1e4603383650c1617fc0a28095012617342e48a99032e0bcc56a85651fda0614028864d0c96093c0b98ab706421e4455d8abd996e3f6461e4abb808201f40db80410d7e1aec38c87490d1e1b141168227077608f468380828f23182c2ff82f319ce32ec60f879118892ade7f68d0119ca32e4642804106ae028c16c8fa69533019c1b2864b0812179c0a6c14d19f2134c55b47d780ce0d94672814d084d051603381451a160c8468f864906ca33141ab8fe90e6b192457c8b071f1e35720d6cd0b1a3e192c7ed4145828a107c0338fed030a014432483650e6a33946738cb701620c841ab80a30fae2c0457c83bb09a6020c67c86870a321d5c28f86ab035a06bc0b081630246317c61e803300951cd60a2841f0c9214740a646a3846e1cd20a6c04100ce0d947f6818500a2102454c832115762adc2698ccb06ae028c58083bb01061a243ac86a30d86053411c8ce1042e34ea55bc02b06ca182c2ff8ab6957700ac30585ff1a4a134c55bc96315aa0bcc0998f0c953300ac02f80b106ca10a430585ff1a0232e47e7900f12c60bcc494c13300951026326864b049e05cc204832112522a642698ccb1fb2314254cc64915f2265c1ab823d186d24a63248cbb188a34940b184d3123510263248d01188232e4689816306ae134c4944145828a3394190806719ce19241b28cb706ae2be42698fe919f10f0e20483c292c7182c2ff82eb06c22b520a2c0671fda19241b281451fd2052e0548041030a01442138321036e2a2c34487590d461b0c11382371f1a258c0af814b028e02ec7e54a8b878a34846638d610146309a1e2c4090106029c1e2496381521cd2213c64d0a7219246808cb91a263434121c35709a614945ba414580ce0d9432686490c9610040b98fe90c96093c32686490a720514190842709a6246c5848b2915f2265c03081a3186d051632685391a02310465c8d131a1a0f641ab852516b1019e033808d0126021c04a8179028a329c6558c9f00aa010413289631f3232c412182450462104c64e8c33046e008c545831b013a326a545c3d707b232b414e844692c7327c1328041195601540bc80950126023433b85cd195a15942048a8b048a08d461981b112c52a2e6558677195a102404980950b9a159464f81791516029464d4a8b84ca01047cd496381423db2485c64b0bbe358c62983d9175124162c98be28f23058c482466389a640343c845b58a7a144a213cc51199635840b183d9122906363248a9915220edc5454145903617fc033809519a6181c2be8093011a182c0a28cf31abe3da4213809519a6357c7b485ff0c0e15f43268649032e357432b8fdd18020c840a18d0b12c609140b9414580ce025466982670bfe181c2be8f610dd201440bc8093011a193430585b505e6198c0a2821d04860914118823502e608dc0d8818d121633c46418cb72006333c1b680bb02c6008c04e8009162a018a485c2d9191a31fc617856f013a3db20c6c18d1e0a15a40c6c649152e2b4c0a1890a828b17fc303857d028a06346788ce50642164c7f146638bfe181c2be864d0c9233f464b8d5905b215ac54b8ad3171e050c1228173121516d62ff80670c16065c10c82eb06c6142e8108ad4884f0bcc64782d9152e2b945748321067616bc6858aad200e2b9a0c6c2d9167e0c8464241458b6a01a61908ffc80cf2eac0a2821d00ce312c1218cdb004633b402080691f5e3504028826700b609ac11a81b11a7e0db40c68c8b0176060c00486630eb21a24041809d1981019e034814500b609ac30586070bfe15f40c682f3084e27340338cf3191e357c7b482d90a15019e325864d048a100402d826b046208dc11a85ff0c0e15f437481b1043a019c55b8abb043233aa55dc64b0c9a) (ReplayFast.packedGroup 6 0x1a3c34d8083021602dc62c80a518ed052e56a8d31028b0edc644807f014f0b64675407f828a2a82034c03f0082320a033c06700d20844652406980d2019c1088d2880d301a41b2806713de192c03f8d1f198a342c0d6835706422c1c5808735014e357c2d785e11605029e01589ef0c9609e421289c30b9209a4105824c80ff019c03489ef1eca0d940c680a703363d840d280b10c96082c1268f8d0422052c20e86070bfe15cc324860b1f0a0bb428e822b00fe06e466682391f810696190818513de336430385ff0422082c2b98271034a192c1278d27199a06747e0419b830a0d944f78f6519b2192c6808d151972104c0518357041617842e988011f75029e0c6806700d20d940c289ef1eca029c0cd83210422082c2fb864b049a17fc321822d19b2181c7b0857304e208c40548f8d0c9a05c4324804b027616d2118c6070bee192c2ae864d0802242c0d2c2310b263e2a0cdc64b0bc6340468a8cb91a1a0d5c2ea831d1605029e2138663064234946658357014d0636033806906ca06144f78f6519b2192c13c818d083e17242e685cf03360694190822d040608441058ad5049a09c41438269046308c41448cbb013e30da144c0a3013a3112143c40f07763fda138c0431a5d09a6058864900ae01e421d85128463020c34387570cfa08c465d8cd7188a058c011823f00c508c60ce8f5a845b1934324864b005a00ac7bb8031185a100c48d8921076e24520d2cd01197209c468480a3008609a20cdc279083e17242e785cd016206141b289ef1eca3364204805f00ae02640cd820315aa134c7dc8ccb1aaa3cbc1ab80a300861a8c144418d80ce09e403483650c96270c212901d04060844285414b9a76134c681900d1a7901a6107806780d2327c0208cab00aa019c6538fed1946056464d817f06ae028c0a5818d1f3232c402d841301061a1c3ab86c71eba275411b85ad1fe608ca0c6cca7193e06342078ca8831b01540c680a302fe0104134414b80ce01a46538365193e3fb46518c9b014632ac02a817f008232bc79e80830d0e1d5c37c86c706ae052c4ea85cf034a174c65841a58082107c2e485c304ea15947cd414b995e326c0518cab02b219343248cad0a7214945ba83b70bae10ca03ec0311e1901a603480671a820d94660807d0446346430385ff0c9617842ba85d306b22e6a03ecd291a3233040518ced04b2010403e8425042e336c0d9814b0b9e1eac04680930b9a15940f986b70eae1b1c143823704723f1a0a5c4250c92052a0c6c4250c92173c0a5c5c90126147203eccc102f601446a484110296107c058807d00b609d411a8fd5001e24a40cd407d883e3464051804104b2020c34587490d76341403e82171f7501f612c80410b9e170c2b2807c8297330468c8d4909a60d9432686491a8614e4292835916e905160c6833b157d01fe190890480d305140338fed030a014430585ff06ca01fc046809300d233cc68f8d5f198a01041ab80a3029635740cb82f3191e277416c8a8915660c842dc85af1a163ed4144406980fe024c046806706ca051430585ff0c9606940cb82f315aa01a4118822706aa32dc6668c7f05b20dac4f283b7045a2a7c2f085af15350d5611b860b0bfe0bcc56a8fed030a01441aa8357014627741dd84070786320c01f82890b5e0c74583440799fa0f0e0208f5c86ab182c2ff82f319ce307c1aa836a845b2b540a1833b156a01cc55f40698c1617fc17983651fda08ac1168cb71972333463f82d900d108b656a818500a20d5c05189dd0776406401f80830d1a1cdc36d822d0b261434672422d830a33f468a82d91efd08ae7de89f117c506960338365028a0f0c6738cbb1892349c69280410349029e3248af91602134c2c98d6480ff019c1b281451fda0614028864900fe33cc68f8d5f198a01041ab80a3014e052c6ae822b045a146434486b10e6e1a3436680830b622752116c4070d7108ae68f8cc5014601443268649189e05cc1138163012e24d449885190b72147c37e414b998a357c0c280510c9a192420c865701062de4583868702861d5c49a86ab1eee05cc0d480a90cd1029e68f8cc506ae357c1b2864b04fa342c0d6832100ae02a45808b070e6a02642d7841d0bc62c0a03fc06706ca05147f6818500a219240a5822d078608ac03f8cb7199a1474020841700b6025c20e8231198e08dc0538b0e8a1b0b641b5c31d151101fe7f6818500a219241ab80a30a1a33f403f836b0a321a2435887370d1a1ba4041436b99fa181c2ff864b083a178c67a857d06d514360518357030a014432480410a1a104c04186870eae1aac35c86890a311ae6020805b012e08c411b8f5c8a1b0d5c0c280510c92143428e46898a3e02a401581af0cd3048c025450d8082016c04b8ff5046208dc46f43c380ce0d940a286490a1a0d5c1e18cfd00fe33e426987f903491436324864b199a332c2698c0287870d941e1804108260d940d283570c0e17fc2be8d550ade0c7457f43c3814601047f6818500a2359420c84d30106258c807868b05aa1d2435d821703e206cc671422d86ca3fb40c280510c92339c65d8c491a4e01040d28d25045a1472121c04103e508b60208cbb00b6025c20e82351a4234740d880a51fc908ae32489c1044f016c32589e3046106967f6818500a2192430585ff09a6195c4b18ad516f2)))) (q (q (ReplayFast.packedGroup 6 0x19ae031866b03551a7e06481548d37062416c810a8d33065408d46978a6a1952349c4fd0ca916e62b08394849309242dc434198760d02347c2b9034917762ee86548d1b167c32a468b864206140a346898b420942343c26d0332273233bc1990cd119d6057804a818303f408280c1034905760ca815c8cdf06ac032866b8cfe1ab2334c27b1e25199e27186808ccb02f408d4009821a3c5c0044663803a0e5a322c6150ca9190e23e88608bef038c0e8801e85c70b8c2f9c195023d175627d86548b7700bc02545b987f201e22dac0bd023116c60538078818b006406281b903d5158e05683f700f115861b983710c25157e21385288abb13f40b942f1813e008c120855c85d30ba430282f08abb013c7c0455b80823db211dc0410475146604e8f908a1b00b4025450b96d62dc2275c25f0cc9051e028814683e301040f8414980a20522031c04f00c50f0602a83c08747010c1d141f5808207d20fcc04103f107de02081f6821f00fc087410d807e0432085c03f02150efe02a83be80cb013c03244e98ea21d12273c7510e1513963ad86f086ab1d241aa44e38e921a4a23ec7571f8511ee3ab86e688f31b8436844778dc21aa2219c6e10d3d109e391872088331c8c38a44178e461c32204c7230e05101e39186f687a71cfc39843cf8e7e1bd21e6c73f0e4d0d663af8358878b1d7c39543c38dba1cea1dec7190e710eee38c86b487731cdc358436b8e8e17ca1acc7410be50026335800886ab199c0044341864206141308340863b02ec01f8f74829705ec0a5431b9f463e1a170c05b1e410b4e02e83cc80f3015c03c42d18c2e1572167c61b059d0b3630d82d0859701741e7428b80ba0f4a11ac05b046908be02d822e8467016c11942898c3211e2143c64909c90a0632484e684e31924274426f8c92138a03bc05700ed01d602b807480f7015c03d42698c2e156a133c6170ac508c630b855e8457185c2b042278c3211f2111c61908ed07ce30c847a8373186c16641ad8c360b4a0d2c61b0595067630a864482af01640ab415580b205520adc05902b5066e32484ea831b18cc320415d84f63e7a098c1310289052e02880b902c2051a0a2c0bd0239029e27f81708107096c0518357050901fe015885c80d31d5c3504067833a34c40ce8d2900ce01fc0ce80550282182c2ff89f505da05641b08ad5077601a44f7820b1eca020c7b28d17197e062401f80a306ae273c7ae408380aa27d469a81b880d3019c0a0860b0bfe27d40ce82ed02b201fc1b08ad50776015402c8069014e3fb40a58145012602540bc815d1a2e066c65f89d301460d5c7ae808315121a2c110874918c61a5c0c6419b8c1617fc03389f5033a0bb403f8fa5044e3e840d2415d93ea31fc64380a30e9d05164fa814102b205147f680a700d22b541dd81ad00b219342fb86490c16181c32587a702ba006405a80bf02ee0b34054807303d6156c1fb804b024632240c4810b1ee6066a0d4c04f013e09040118062833b019c03f819d042233cc10b8cdd036635047f689f5191e00fc16c81f10d6e1d5c363860b0bfe0bcc68f814102b20d9466280a306ae2a241428221046e3ea4685419d8422085c4fa806900aa05040a5828119da330468c8cdb02fa096405181b3033a19cc0498095032635242dd8f6d0aca15a42e68222833b06cc12c80550282056405a80bf18de009c0ce8f6d03e60ee4122419d8ad634fa0a5c36513ea01a430585ff05e601540a081591fda2b541dd83bd076e06e40c482310126021c0ce8cbb196e32d416c828b05c21afc38c868f0cde020c04f8f57016e052a0cec1891fda27d4034819d1f4a08ac051835701063d7434382370eae3ea47c686ab02be06a20cec289044e099c1ab819d1eb9099e6228cd71a0208fc011831a846327d40348fed03720164324815d016a02fc1188cb7196a316416c81b3004e07c4122c0090f3e1afa118c64900b2057405f87a702be06247f689f500d208ac051835701063d7434382370eae3ea435581a98352049462e823918c508ae0348ce718ce335c60f81b30cea06320dcc9f518fe321c640817f01460d5c7ae823704723ea4642419b80aa0f140418d210146331a0c6c0b7024a042a03fc20f00fd052e0138008814f029c644407f9036019c0a089f50c1617fc179815900b2193432480af035a08641b1807f1f5209141358235053a0064339815b012a064c0bb814b009604ec29b844a829719343258401029505160a28ad480ff17dc03389f50c1617fc17982190c86066c1b18267015e06340dc81a50456048c09f8d3113ea05040ac864d0bee182480c807f014e33ac21d823102ee0fdc23d84c4834b05040ac89f5017e19cc0c981a5045b3e0c69e41b9842a086405789f5037208ac091813f1a6202bc0dc89f500d205040ac80590c9a192480c807f0312029c675823102ee01cc1568093012e057422580b50a6608b40854231831227d403487a713ee064c116c6990e6e406c0d2422b835a012a0dcc64b1f4a02fc128867301260ab20d6c02d00b21934324870e834b4054684407f95aa40641db807f05b233942c98cfc8337019c057826f0cee0864688829d1f5206361b1806713ea182c2ff82f30fde34c456a89f500d205040ac864d0c9601541dd83b71a0632240c480a700fe10047d2802b19d61d7435f87190cd2) (q (ReplayFast.packedGroup 6 0x207c25e8813101e18a428486bb08321d9c32e833b0fcd113e41b849302d620cc02880550a0a136438883690dfe139c38e852b0a52069c3b884c1101e204c2298f1f07c318a41d2848c873705ac41986150c9213cc32a839b106220dc02a80530d9a169c41788070b320f7e39984070ded0f1622b822287370f14279864907350f16279864902d620cc30a83c50dba20c21e2c4f30c9205ac41986150caa0f141ef881f0d8e1b3c40343df878a05ac4198055009e0f7c40786cf100e1b241f187990706169441243df897a12aa1e2c83700aa014c37783c50e490e6e0b588330c2a015402786c30ca9013641b805100aa013c026881f073617bc40784fb09de201c1f0881887370e6c227816b10660f7c40782230df2180c79587fc87bf013440f86c90f320e6c0b588330c2a12cc25488190c9219542d385a50b42201c221882510620dfc2168ee6809b05ac419804d0e820f7c3cc832d06621ff43e0830b08eb14f429b83670d0e0d8a1efc741073605ac419861507be20942d286550e2a1824111880e87bf1d040b588330c2a015402784750caa169c2d08807106220bc1bf83de8e8313d42f7880e88eb05ac3a0883287370e6c3a4880f089e11d436487990b4e1d1a3a4c39b0d921e642d387158bde05ac41986150966206432486548967014402a84b30d751b462ce85e687bf10b41ef439b900e1b441bd8055009e0f8c37783c507360e2438a439b86f6201c22786d108ea00ec1cb839b0e8f05ac41986150caa1d062ff86408df30cbc195878101ee1f02368c80706f6015402786d1101d0e6e02a804f0e821be41f14393872600441cd43df87be1be435f473f8c0e1952387c0ad00f11bce01b83ed0dcb0dbc1ca45fb8c821804168444f889e203c2f7816b1066185402880550bf61aec40c86490dca1952378c60f04551b96227880f00aa013c367880706fa1b4637283e28bf7113c40784b38e260f4c0b588330bf60dec1c088250e8212ca2fdc6d10e2117be2f7881f0de213dc38888070dfe0df42fd45ef80a2015402785ef0d762064278880708560df41ef86e58de61b4637f85fb9e3e204a2f7c055009e1c4c1e785ef103213c4403842b06fa0f7a2f7c7110dfe12a4329816b1066114c231837b07022094259c2690c021902227c83700a2015402784ab1032113c27d84f5100e207c1f0c42b09b21c4c1e783e0889f12ac40c883700aa013c1138289089e1c3c409871108320da4314850909ce1d9c38e84b3091e19742f7881f0a2614a47788dad08560fb440345ef8c0605ac419819d02d620cc2f7877102120c0c3e845ef82d620cc41b85fb062a17bc3e844b3906e18a4301816b10661274252881f0ee217ec0ce87d1062a1ff419e865c895713bc22b828882d705ac3a684b282d705ac412872d0da105ae0b584b30e9a0da4255881f0de21cfc40386e50e5a1d04373c6170ca91b9602880550c921b9c40c838b0dc91d1622b81f28e7f12cc3a6872d0e7e1d0641b805500a6167439288308e7f12cc3a683690956207c37884e50c2e05ac02a804f07c60dec37386548e73079416646e780a20154304864903e61b9a255c4b30e9a0da4272816b0e72203c255873f06fa201a39fc05509661d341b4805102d6139439c880f0d76206427886c90f321b8c39dc07302ed166e18481ac89570154259874d06d205ac2728739101e12ac396820d00a6166c2314739906e014402a804f0e1e136440c84ef03e60dec1c5880708560f7a393c2a70bc11b86153835e8db707840d644b3906e187c259863c807b18341688269007a0dc41ca44b38946204a0b5c6e30dc205ac40c80cf01ee03a4407877109661cc20b5c055009e05ac36d88310d871674361859f0b42209439988070f32101c393416b82d6207c3f384ed0c920c943e087358c36195236dc58b0db51c9e1f1833506620e0c3c087c101ee203a392c82f0b3316bc2cc45ef867a1ff20b5c0cf02d6203c255805500a61c942f7874c8e4b20dc0b5880f09563ce237cc3c50ddd12e6106850708ef1c74294416b82d61cd43c081a10df105ae39380cf106e187c028804f08ee05ac3c080eb0ee212e4296844d889a18f223bc4770e4a1ce429647278e4e1ce624f88128e6b03dc3704727906e1c9c39a47378a9a007a39ac429106e187c31e874d0e961cb477f86590b56174441886c30bbd1be619986f889b3141426c470f80a2015422784570e1d1cc602880550d76114c79b87108bdf083439684650b3717bc2cd882e8e570a9c1b347278a0e204a391c1a70a591c8607a81f28e3315342a5801e8e2f115c13747158da22092387c4db10311c3621d85388dbb1b7432a470b81ee0b32381c0eb05111bd639984070de91bf60f081a48df31dc407887c08def015402786f5885a0f82378c05100aa13b427a86e68dd30c441b346e790321b9635d880e8dc71e0419487e68dc31f0419287e68dbb168436646c780aa013c36346db904a169436646d1905e1afe02a80530d7d1b3e2d386cd8f321b2619387e686c30a641b046c7885e0f821aec35d0c791b1620e844101311b0e02a80530b3a209441786bf8a86166a35dc45309b51ae61398faa8003010437286e3132a1dcc00082428d6f13fc79380990d6b015c0b946b189e209c2355c03700ed018e0b380628d5313e40bb46a3805601da350c5a70805) (ReplayFast.packedGroup 6 0x84031479d804220da3cac4ff13a91bb606186ec8f270cf479a46db860e1b6a124c0ad049115be0288055195632a40298ca113de327c7e98cb10c0e17fc2b7478f8c92056c00d8793012a0f540c8806689bf064c26f440781d2207a1efc3df080e1cca2b7c56f0afa0132203c3310f3a1e3c02a804f0f6a1e842ce84070f291ed63c78055009e16942d08407104d1e7641d85a10f391ea621785288deb0cac19287d887bf1ccc1ef83250fd91afe3c38599881a3bf21efc78f06621bd42d283df00aa014c35f859910590f7e1ef878e8deb015402780530f521bd42cc478f8f6a16942d1878e8f6b1ed440285a706621e523dac58d0f6a1ef42cf83310f411ef63da878f86621e3a3dac5a10b4e20223c3c0d50fa11cce02a804f0f0e1f142cf859d0f861ed43de84078d7e1ccc203837f07c51e1e2c687bd0b4a1e1c19387ae963f18cc7a94b158c1e15e203dc0ad00f507e60db81f8961f0c941918866961b00e40814ae587060b7a56ac333066a2602564c4f505112afe2c685870b22304255ecbcf07062eca26fc0cb09bd19a60548668957706cc13281f08d4702a43514ab788ae0a1a170c551003d07060e082e08b8b13e44fa45c38b86025c2e24075806e01d255ac49b0942129c5e246eb89fe05da1dfc3bf0dd60522550c4fb03e52a7e2298462953717fc32a46df9e9619620b4c16903550e8e01083a288fb05f4051871283df109c36f410b8042013c05b817d106e0274340867d1ef20d5423e81ef02152a660c5848902192a2e2308394906f059c04e80648d1b00840b280da8ccf13dc34643a382ce19ba003c021013a199a001c2690c1a07ca000c56b04b2028c00083a30006001c41b49f78b3a1524134425f8c4618f2112c25f044927d62d0865493e3185c2d18f0893db083423449e58a920b422bdc61b1e11146602885188aef15ec30085768ccf059c33349e393c638840b28d9493c7059c0b08d8a93bb187c32c49d58b4e01cc20249d386da0efa4e7c4ef0ca92736213852a8ccf019433380da93930c0c48549c38b3a09a24e0c4511e8d2656150836692c717242bd492992523a0c2b38e86925315ac2b48eee922b19742afc55f0ecd242e31a8f3a8bab167c2ea490589e6195246fcf3308c51bc62d281e50de2069245fc3171e7521862a48578855711447a3852905561c6a42ec0d50df120de12c855a8ddb063c09a811a8d8313cc0bb45bd811602242e644df89be197a1dec3c10b7a0ef437644eb86ee184a0fcc25f03f10f0e01d83968507062408742438ade01542c981b70ab6090c27586c105060f0c2de48338c363c42418c2fb06c520be31a83030339209627c8538903f0be47a2481b8ca605cc0b8803300f1206615e80e70599204e28284d4901f12fc255480780ae016c2d281e504a120060ec824a8ff307640d642c7854e0b1c1b347ef8b6e380a3f1c0d30fa11f1e1208d9c8f83017402c84f305011e9e163808f011a0d441b1479f8c663cea3c0c36d1391066e048808d00ba0164301851b03351dce27b877286d70dac20484628ef3167432a476b9b8636e40b18d6a858f0c4c3c087f9058e1dac18383250f111dce2cf87ee8ebf1e7c3af83210f4d1dae3aa8591060e0c943e3447983ba092a163c7f90f160c4c3c087cd058e11e43bc475580ae016c150824e88f30c1c3b942c78f221f043f181c70ffa033c16487b105620b1c23c87551e160c443b547fd80ae01640b747f9864e0c1c19887b08f4f015c02c87a70ebd1fbe02e8057087610023cfc05b0f3e1fbc0b181651b811fbe3cf805700b6359c0b08d8c8fd7183c16647e788a611923ebc6311e591f46228849b08c91e063fa83070f011f0602b805b00b209443d5c65302e51e9e3d382d91b5e378c0b38d768f4f015c02c8e171b6a059c6c0424f8b42093a3cfc05700b601646c18e1902ce36da3b8c1d904a11d7e02b80590cf319e43af8dc502ca364236bc6d70ec519e63b88e1c85bb0b7433c87548f3708541b34799889610023c8c05700b213e40b94781864a1f2a3b9c3330f611dc66dd81671b0d1d7e0b081631ad9071601b80788387070c0e286128ebb03b40d6475b8c4e196a2f6cb85065a276a16fc5430aad0b6e16d85ed05bd1d6601c81008d4f1a9c34180648e2700fc80045e9831e030c0904273832209cc1a3441988321d9c38983d30b5e16542f486588e7713fc39d475784da0d4238ac3630e2a0d9a3a8c6f90a0e1bec77f86588e9f0cac510474994420cc44d24747862a1bda3a0c3150e4b1304323447589ea11d238ac6870a791be6228849508c91bde26186468d9f114436746ef8a0e3ec4371c52b0dbb109c3b346cf892a3ec423286cd8dfe1d8a364c4f90a6d1b1e14c83668d870c4c32345ef81d206e2259c1d90349113e074830d03710f8627a8654820b02fc0aa40ff820a003407f416b8b5e196a026c6e302d601321cdc60d04d105ae1cd881902d620cc41b805100aa113c3fe84b3103e141426c87110832139c3b383e1101e1304409877108aa3ec479283370fa20bfc1b143e1906e1414249805500a213641b4871d0a521c4427386ff08a6118c409849307c220da259c16b10660e6c40c844f0ffa124c41b805100aa130c25e87711026203c31485090d761cc420c80d50ece1f0432e830b066e0d8a227c16b106620dc0288055089e))) (q (q (ReplayFast.packedGroup 6 0x5da350c4ff0d413576279826e9aa30acc1588a9299c72be45798ce315e927764ee8afa945710ac6a84a25945628a45118a250a0a338a6adc34d05d1356622f82869aab27ec19f8a0c9aa710ac5204d5186fa12a47734d4b83ba09426a4c4f90ca92d7e5af84b1092e225a5afcb5f094a22526a1cd490962350a450c4af097622826a4cbc3094a22a26a1c497116135063018222869f0224043834e9a7f16ec10d4d3b8b06308269ac3070e5534c631487630cb134be314862b1599349e1898366887b022c28e4435887a10d404c4ccd89fa0a224c4cd2713110a5e14b836685c3153c17045518aa23332694c38503e51e4e31481090f261d8e114848e86bb3ec41ae876287c707440ef801e80bf017c1f14ae586221caa234c38308d22b92693c331140534961958a029a430cc45274d1f8b52195268ec761041a1f4268dc2b10c6213a2371c6e30cb9346627f8ca69a2f0cc44f34d15860a3cea689c0f7037134460d384ad0a553436314862b1401277628289dc8a2b108428a44eb884613ac1ea4705876e0f72219c705065610ca382c7051459342e281852a9a130ac4683c62d08a20daa682ccbb04e13406781863c99fb025422240c7818e0472654cca91de933e621083d099eb07841184cf388360f42678c497096222ba676c49d096e2282673c0f303d20b32672c4a9097312e478f4ce386fa10ac2548ce19e662a7a37fc7110dfe2a7a66ec3130e55336e22a85031e4933663028f3a99af022c28d4cd388420b2a667c37d1e3d33360fe8578999716744f24cc78b3a099a662c453076e12a41be842b08c60f741e78700990f003c00e83948827078c133418b9d7a3b1c209818a84570e1c1154c85990e32125b0c4b516c1330e6618a6b0952293a661c4b5095e291a5e2c41d078e0ffa3ccc05700ba021404887988487090c25484b519852ad612184a9096a22a455a8bc284872f142578242978b2ef42518bc48487125c5f2418b9d8a3b1c6ff8eb91ce63a7c7498ebd0316090a661c49d1785330630f86250c422ba265fc11b05d1074e2a681d3045511de4c5850308ed32ee210851a997312dc24e886c88330edc20c45278b2229fa291c4bb094622ba290c5211dba149c72445218a4614847224cb79c8e3b6c2928ede996b016402b8174984f309c201426b84d608ba1a5c0db069606aa3bcc6170ef132c61b782ca995f140c23b8ef496d303ac0bb49dd8a0e2da226ac50913b9106622a85090832135226dc14109b532b6314865a995704241898e009953139c3884ca78b3e1912652c5ab0bc126fe19889be99470cac5c24ca1867a3ec264fc20f0aed32166428a34993b18dc2a88612993714242828be498f731ec4be4c9782da07ca648c42b0a51323e0758002991b0ecc1d883ad1dc52f862518be091cb2b5448044ab866223921e1c4ef08ae088c255836f0785322e2a681d305a1314e21185e4974b16745d2475b8b6e314c7b7875a98bf16742ef4c5198a20cac1998c5e91c70ccc4714c5d89fe3d42628cc5118b9042e020810a9903106c6404c878656321a644c5b70c4e1962643c3311369321619689809907320c1958331136d320e4c1832d146d320621d83d098ff034c43d4973955e30ea394c973066a23ca234c4690e5131f6283865898f70cd447d4359856218bc1ac4b958552179a39bc26705a20e3c39b4aaf955e179a204cb950bcd0e962138417081218a42288507074931de31b82ee98df1524627c637189d1c1619889ac88670cb44bd412b82121c14219812a98cf10ec2ef4c6385523e5a62fc33111b1317646a832d11dd316619888e889d70dd42754c538a8a16dc2ca4c51865e314246dc33111b5238e19888e298a30cd44b84c4f840615e2626c29d186d11a6204846898971a8c12945e38836178a624c41b0595311614e85e69883301c24a8be8987b0e0c78e4c3b8846173261bc1dd04991dde19983250eed30ce3ba83290f5d1dee199877a985f035c3984c2d8836112a460c1a3033e23025cdc29904360c440254b8f97362e3a613c3d508361012413c8271259307e04a834e8e4313ec1c6872086bb187c1ae4c1385f60ba2601c191069911de1b4847696570c945954c018646284a5fec3231429275650a8323145523f647e832513a92fee30b8f0897c70c9457c4b31864a2cc25e7c14102e52ed61958b8c97670a741294bab8c560cf432d48f7865223da5d4c4090e512e961bb836f04d12e860c780c302ad2e6e199832b12652e3e480832f14692de62a48b708f8b0a643e24b758c4e16cc32c4b718c6615ca5b5c21904a52d4e18a8362969f16bc2db8bcc968f035c06a8854967f16bc2db8a789027114c40943a588c612341d285289093035c06a88488bc7108c2f14b2b86562c123ffc7ff146127561958af491fb283c1918a248fb30e0478f47bd8fb21ef241dc29904a51d0e2a1874283cf0e3c0f3822a906f0ccc48e482d87020b7a3e2c1dd04a51ed63e287b4904f068444c481f84ea1782404c0bf020520160d18b9885370a6c12947ed86660c9448e47d986660c9449047c586560ccc19289128f6b1ed43e1c32f064623b23deca1b065223f23dac8ef065228321dec4130779090e12b82428cd7027433545f783be17da062c0bd01890e8e04e83a28ea318a43a847a181621432334c0570cd11a3605c868c80c7) (ReplayFast.packedGroup 6 0xb647398207040a0a2c13c83bc80a700f40e98b610b3a322c01e8ba503a601ac1c3818b01960324061814f0026133c64185130b3a322c119861704fa1594627831906923a4c7568dff1d8a34e432b805304c2062430985c10ae216fc75c8e73013210540db809b0ab509f6289859d191608cc1688617059613ac13e8db5180609dc14a8fa31a7e0b94309427d8b3a10dc13e44eb8b7a16ea13ec5e504fa2fe221bc21310f90b2e18c86391a72184a0c5c01f1b821ff2035c03d09fe1674035838b191d01ae01e8ba50b3a322c0c582690c1a183c2a5806b1ac2007c0df808d0a361f02035c59d031609a42a5860f0c1a322c01e81d3174a13fc613805700d6007c06e8243059603340898111098a320c28983490b3a09a42a58c2700ae099c4fb8c8b0466338c6608f390e963bfc27583ff086e026414a827d0b561b7c5488659154d09f632b820904f913ae2ce82690c02183c30382670c2e0a2c27582130cad0b2e06e859d04ce030c26282ca9ac313fc06e8d5902a603341388111078e146a5fdc11305dd062e01e818b0c0e16745fd418b807a13fc0c586b580b21ad2671cbdf1b6e358476f418b807a2e942ce8c8b070e007c06e84ff0316117c0a986b10de605d20c5c03d174a16746458387003e0b4411981d30c2e131412185131b8a338c1808113189e082c10a8d650315394630186050199371610a828a99c713fc1a480670ca92e962ce838f0825074e27f859d0c2e0a9c79186550bce09a41fb86d8807b167430b803d03ba0a744f281d305a12da605480788cc3152c1c48268848f099c168854b072900f62ce8617007a198427e8dc3174a27dc12385e71b8a2da2123c03d0c2e167433084fd048d2e96330859d1ca200f430b84fd19c616742f384390c2e35dc6a48ba51ffd39462ce86611dc5370e2ce83910825338e39382470bce10e46e1836496d31b646a4487d85d2081c168873f8c1e18041764661842a0aa401e859d04ce0e440e2804b03c713f45b4403d8b3a078c4fb803d0c2e09a40e9c60703a50b2e10b813e83a73524771403d8b3a078c20982a704d2152c30381d3007a185c6a48b610e7e334c16581bf003e023428d41e383c6167433085e70ac63c6c43e8dc10d5121f60f1859d0cc2179c2b184f90c2e338a330c2150cc1204e19d887c8cc3078c2ce861705a2181c6a441e38b3a19840f18617048f362c2f38087015a091a330c2150cc11cfe6418c8510260cb4728466183c6167430b873f05a1078e2ce81e30cc231bc7714661842a19826b6c6370af119862ce864d0c2e0b443078601006216e20f1c59d0cc213cc32686171d12178477185ab13ca078c1218d6d19053a262ce866109e6193478d861700620e5400e854b05860b442dc820716c2320c6b685ab1d1135b678d8395003a0b0c2dc861d06f632146b68f389d1315dc31c4661854e362c044808706ce19841b24b6199860cac5b0481987222062741c45708b6197a0eac54d03aa0b4272cc17702e602fc3ac4dc1807604025fcc4371fad2f7e64d8bdf17f12e766e08b9c99c735243548173048e192406e8c55012a28961e88066902728941928afb15f21414671429184a2094c14882348dff1bfc4094e55864625ba728cf390e963bfc728833b064a3d3c4bc850512ed3946195896e9b43016400f4d9f9e0a152c16847c79d121f1c7284c5380ba3a0a145cba505160f5421b8c529b3336647458da1047e39626cccd99047209046cf4d999b3208f472a4f0b867a0cec4c24f0585a2099c3078ce707293c0e02e859d0e6e054c0b94ef18672282a777c6030af135660a98d58848f195412381728503146c1404cfd810e33f2771cd8b0b7a1782743c18f023506ee0dd82328233063c061811898ab064432f46d982e605dc02c86d9017e315401d80671d070dbc00f4e21896a12bc58b4e1d86620c944cc4983864e0c944c14e19816e043270bc2a104a51b6600e80190c92197c36c80951bc73ffc033469985de1a64175443d810e10f26e2c43b0e1d370e13d85cc9b832d5c19c8af09b77101c65f4db79b6e26d2553caa70a0a2aa2669c4f319a5195e7568ec50cae3b1a669c45f02a60b2c6698270859713cc6ae82870596054c0df415182a20a1a2f1c5e307a1362e2f38d8b0bc10b7630f82dd1e712c1e193832d160d2ac66b08ab09b732ce42838b24877b3b1c7498eb91d7a0db42b38593077936de1938b048a4712d42914db58112021c1a64daf85a2183c0d24dad85a2183c2a5854d059a3676071801e9b230aec15e801e90330e2440c4d87857e361a2b1c0370ac536364ec84a91379358e7148d631d263efc7564d659aca173404a81bf0226356a6b2c27b1aca007a6c5c41f0889361e160801e9b0710742224d818b9a17926bbcd490bc23d640334d018c3e34026b6c74d0e96083477f8a910cb628945518325153e2be236fc61f0dbd206607b881895632c1419f8ab097bf141c5ef4d67960e0c9451b481990320b3415d801e9acb044c17449dd81ee06b232cc65b0cb20cfc4ee4a918cb62a4432c4b8189fa3be400f80e505112a465d5833b152614145484b6581d206b2547c33b067a2a3a5b0cb6116ca12a45c04b61895e2d826b1cead1d3e0d5c72048938672224a676c4a919d922ce28188b295472bd419f8aa29ac30cf419d8a9c9a5f187c6974d5f89fa)) (q (ReplayFast.packedGroup 6 0x99613281f6954f2e4c57f833f155909d613a823495230bec101821a93a312f4320495392a632640b38c3092a705940b08c3492a325440b281611b2525466c481671c3d25364a68d70929f36f40b18dc6929b37240b18dbe926f363c0b08d849257059470d47cb867e19e2342c82b0f4a07243e543bb87761a120bfc09d02fd23e613d85c887c318641f0410d81760432407c3e5101d238605d814890fb08f412b828490ab021c04a8446901f106c65842c3801a0b0a2b0c325134111d60c9815483eb065c08f417f82fe07d417d80af010e0224237c35106c90b0e00d8396835f007400d81ae83eb05fc0d8c0af06cd06be161856082ff3e2425f831102fe016423a417f89ea3e240918855097e14f41888537083a0d4c28f86e9041e0a9c14c8293042a05fc223856305aa0f5c40787a7025e02640bc81af0d5a19fc6bd8ded1bca058c011806482ff13d47c4812310aa12fc29e83110a6e0d4c28f81b1035e05fc0bd880f025e11bc6f341b18d5e098c27a8f89097e14f41888537083a00c41538299088e158c1eb838510fa203c09780e108de304c3d3801f036207d40f8856b04ca381a407c4f5097e14f429b841d027e203c0cb851c90fb1ab433f8d9b1be21e740978dce90ab13d47c48107097e14f43e183110a6e0d8c237c46f01d606640828199083a21541f282710a39215620e8ae5088d1f0e18884bf027d1f064a6884f034e24ba3c3c87110da141c43d45218a4232da061c0c31d0d040601681008e4f047c08e8087001a012a381c703170622740d089348e071c0c4a9819f118d1c0e0d381a310a91b5e2ce87268d431684126468b86221b82334c20d0f0d196607881ac8caf16fc2ba4639861e078466c81a48b030c342c0435d893e0d7206fcd91003e037c0dc45818b3a0784645851705a20b3c1b9803b01be007a2b8c92b0ae218e42c0895119ba253c4a68657126e168c345465787ae349c14c88e10b9e0c4c2d48f3b0c0a19ec32b45818c7225342b885810b0a253a2c0c59d0b02252a31cc571125618e4495894f163e16444a846398b42238469a86568b170d141af42f583c20bd22b8c92b0ae218e44a7865912a216142c5894d13ca252a32ccb1f06263cec4a6860105a21a2a31cc5710c72252c2c1858f129a2c7c4a84639854e332c2f385e104ce107c2e685bd04f2086c1888f888ae315c44708639129a19644a78cdd12a2160433446598c7225342b888e10cb21a2e2bf894a8c7315c447086390cd3252c32cc1e10caf0cc447c4639963e18e22b8c2990ae2252c69386398b1e25422b8c29903ba09342ad895105a215242c4894c8ab72c7c1898f491dee086a2acc2fd06bd0bd617a868e89d70a841b244d38c561b5c79a4437816214cc6c144139c6e38cc2448dea881313bc55b43c58c7613321dfc6290dae3ec21dec4fd0e050c66228848c85e739b4176c4891ce90b96307860105dd0b2e2d082a10bc10af603b8252855335b430782f2852b070c11a42458366091455d41b7824a06da147c0730d410a2e2ce841283cf169c0f34283833219a213ec32b0f85018e04e806284c313cc6ac41d58b4a07520e9c4ef078906de0be8e18831700ec1ca4189857a06e20a7c59d05a1045e25f8ac8822312fc29b40cb8812177a064c25304a20a3c11a40b58a0a3cd204dc08901161722029c093012a172201ec59d007a0784168860f19ce0b3407b8d9f09fe1ad46d6403d8b3a00f4029807303ba2eca029c03d09fe014c05a838b013502d62ce843b155e177c4fb8c3b07fd026e2ce803d09fe014c21d87730a7a2e946458387003e132c2ce85e705522abc2ef80dd0a723c54212814f022239442e689e50a92081c2bc4053807a2e9427f859d1916014c1c5866104d218340f980e5003e01ae02b805d0805014e03584cf007a074c5d284ff0b3a322c029826704d2183430786010a96026c12180b5003e35645e2851b032e03247a180ca81930c6475a83a71d7102d602c805d04e1026e2ce803d09fe014c134854b00d601fc613405380d600f40e98ba509fe167464583870316014c30685490ab2026c0a982710de63c0a04dc09b0c02183c0c58189036e144c12180b5099e0f5c0af80c91d723b1475e8e29082a0db42698187077d032627f80c9022e084417941b789fe1bcc0b941898c02183c061818903fe084460182ec83130bcc08bcdb50095026e04d80890095026e18c820500960aa410d40538b3a322c0358053046600f427f859d19162e940e983870316117c0a98271078e0f943798d59016a057c08b8c4f0135045e2ce82d1016a026c28d8f430126045c2e684370bc9026e267831906922d8475f8e291d26369c75c8ead081601440c2868b04c2028402189d080a700f40e98b610b3a322c119805305a200f45d281d300d60e1c0c580b5099e057c04d8565189e0c641a48e291d263ab434586a504c608941058e72813716746458053007a2e940358387031613fc04d80c9817a05c204dc03d070e144c2ce8c8b00a60b445d281d300d6062c05a84cf07ae057c064809a81970bb410482f28193167416880c91b6a16ea064c59d05a2133c2ce8c8b0466144c21b828b042e38a47498dff1d8a3ae47568ebd09a63f3204dc319013637fc76284891d71026e2ce8c8b0466173c18c83491c523a4c6ff8ead04c21a2c3528f790506) (ReplayFast.packedGroup 6 0x94a49dc4f50a7924ae49580d301aa23fa495c93d01a2293246fc96701a22a0a455cb2d064a297a449cb3114c514560c98514894f16842d3844685bb0cfc15b8109094e0b72443c3371a0122162fa8a9a8b6316c40b74881864e285243fc1990a35213e00f8ef9070a2d82420c60f0c020baa3eac5a503ba27923c2c7850faa0cf419f888685e3059c1784245816e0b64122483f832205ba41ac3e90e1e0044624482b806e314a0f8cd7103e20eac6b941f183e220d46b441f1905609fc0f8821b107e01f409e8d75075a35c241fcd6f074e35c241cc4f503e504860ca812083e308446b54005800a07c241ac2191ad507de78c81f69057085c6b5482981d604123a7cd6706461d3a409c9b50646268a401c5a1053a22023fdc7c7064e0cb4506476b92561daa3fbcaa7169a0ce457447f195c62e3419c8b448fd31fa4555833f15f91fa619e833b15291f96553833d06762a5a3edc7db130e263c19f89b68fb73c2c4c6833913491f563c2889311391e163c288848fa72ac45ce47cf95520cfc57d47cd8646264a3e5c7551155054627981508f8f0cac1988325131d1f165878887065621923dfcd991ac51e9e55e8c10820700ec08147a38f4615a42b58d568f4733ec2b38cee8f13213c49d80d511f51e16409887e8eab2d1c63f89028d9b0cec19e8a928c6b0cfc48a448d958e2c7419c8b6688f32c9c567833916e50c7622a848c85eb18d468a41478d9a2a7a034c0bb0d0219f43418f7900d20ee418e8fc5028d0b1e1d78ee8810b130c289405b80b61e142ce8689010a07841868dae810b016c3c280850c7600f4163847918a10b1e3c282c700b61e143aa82f50f11016e042858f00b51e5e07b87c680b7016c3df879706561fea3cbc05b0f7e1e143aa83310f2d016e3f2878500b60c9c3cb47858f0a1f123c6c37b19811e163d387850f1a1e8a3e3c4fd19691f16042858f0b2220a223cc29d08f11ec6228849908c91e9e2c880848f4b168c3d2477185ee3d1202dc05700b616843b8455d80ae01642ae47a589f60e2c035478b8b4a1f123c4c78b0f120c9c3d8478b864a0cc43c5478d864e1fc2140c091011a017402c82808f07017402b840100d610a41bd88de8f030a742f046859dfe32b22e3c5a71e110d1e187879e855b18143078572849f1a5c2f3408f881e1e02042c3471392093c04284790d0a0d1c02d883d106a1e9415687f50442023c2ce85e70f1a0c0410b807d04cd0ab6127808508f21e9441e87f50442015c02d82110f8d023e3428835107a0244047805b0b8e20fc2d682ad1d35021634283470122023c02d80851e920a9c14c883d106a1fd42e3883f0f4a08842d68e9b041e0ab62b58e64810b1a141a3824f00b6272441e8835010a0a743d287f50442083c10c878c810b023c042805700b61e0c156478d9cc615ac7464685868e31bc1274347849e02440478685068e08541078ccb0b9215da1a3c24f068e1a123c2c5a500ae016c6a5434780ae016c1a387838b4a352a1a3c2150432023c04287a7055a167416886011e76023c0468347002a08143ea88030fea20d419c8aac8d0b1e14342475f93c62532342c24f0ebe1e0c19187830f9a023c00a86851e761fdc319833d040a2ab43f44685810a002c34247838f4e1f6c3d38479064e1e323afc7a70f0511e602b805b08f1093e127875e8f0b023c04687ca8ebf1d7c415858d0f0a20fa3e5c7a7068d1e1616387839a4e200a3bfc60516291d7e047808d00ae005402c8689062e3cec3238633026a04ec0b78351040a1d7c2c1878310721fa43e587d28ebf015c02c816f0f9e1dfc3af87e48d130214005804a8337017402c8603033613b41384685862e012a127c9c91056093c41f857f106a18dc1018962849f2104048808f00b620f46ac8d610fea0cec12782f7057212cc3d282210d0a080c41a85cd0b6e3a62342c08d00ae004c02c82e91b7632fc3c2812f0cf1093e02d87f500ae002c00a868503d60854127468580ae016c344805b0f4a1a141108e529ac30d4c047808d0699356641e88410122023c005805b002a200c15387550fea1e941108d590d0a07ac54888350b9a16dc72b4d599a6a200a693c3230fe91f1e10587c692c7024404789629a37058c0d54ce38c6e080c2bc860f05d51cde2d187369983168c1344cb783b22d92358c455076e346c397859488eb006c22e86b108ea09ba658c0eb0e750f1e1e3850f04dd1b9e2d286e6993302ac03b488183b20932422c8631102035c4224c8f8286283a641c3f7072531061fb86aa9877185c30a861b14e6035c4ac4c358c2a18641214c318c36185430c8cc30c2e36340e48c4117912fbe1928e20902b185c30a8619179216345e946c5927e03544804201819e185430c861b1862296c5e180d7128e185430b8be9102a124c32885f90bea186412185830b1a14dc29e8abb17de2fc40c986c5040217042ba4c31895e185c30c858f177d309e18386e086c30c4c1b046938c321a4a331c00f0cc52f160ee85a505a1273e27d838b04450bc61ab825b05e11d8e30c8649139d197631487630cb92da622886291f62141c24a8762869702dc0be834a956f00ac5b449379bc60dbc03347079e3a114438348f9884a23e2495cab7125624da5d9c5a304cd2d8627e81f28d1f0bdc3474abb8ca205c255bc167126d2ab6753856b1cd1))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41708d6c904b18dc412860f1ad903be65b811701de313e1708c4e9893088474943cb8b1e0f2a5fdc33312bd210631b8d6d0c1e21041778337020e2da24abc5071a21249e1958a5881cf039c00f43cb8b222d041e58956904b142422a82eb05de0cdc083865c8bef18346b6450f85822fea1e5c63b0aa616442038926878f143c13783c7104a0f2c62444078c6e101c15c805b0bee0bdc1018698924f33ec538449f868a046a1aec63706ba127c2d58337124d345619a89da85f3077c17c449f8a0e127c36f4cfb864a2d02678ca6d19df0ccc4aa49578652255a07ec0bf01f91b2618886c8869704941a54ced83b20d6a444c59f11112cc635485c50cce2ada41dc59f0af50efe08483be90670f8c144471580fe20ea27bc4f710651b263c887150d9105d627f817492c713e40b88b31027d070e0e18232872f03344b1801e835f06bc1cb484f8e42213a1e1c3c30e2d336633a821a99a7086c0188674997f04640b84cb78c1a313a4aec07f0d51136e0c884db104a0fe43d5485d832205c21dec4fd077a03ac25f853709be05c2206c2a512b90d3642e840d0699136e42a8824851f169c322417580e60a3c0ba83b509b532b62d3807304a1329e2d08780993b0a641838366955b0e145564c9581e6367263fc1e50b4a36ba63ec30906c51cd62d184f70e69315607b870b0c222d82564c49b1e391d16277874493a3274425e86031591314e2d28692927b39f42b58ed888bf117c706435b80e624f20f7c1ef06b5313607b8b610c2206e2620c4891c292c4622f8e0a8b37163460440f181e20c243cd859a959f10ac2188b10923f266c19a891e947b2adc0bb40038b460e2c27d80028ee3180411845f780361dc42fb868e8383094c0e045d78ba2175c75249e594920df451e49258b462792163c3a7058d1aae3118ace890713d4113445f88be12242408ed488bf3b5c2418ede87f71924309845f08ba007a13ec3fb0d55096e13e88ee81070ca41928900800b0b64041825b000a1b2a336c1c10cda0baa454c1910d3d076e0ed88a9124930de77d8f01175530a608488f490a324ac42880d710ed2b1e54a8923064e23a255ecef30ba63a8a200c40102dd1b060b7817709e63152200c6c1166102ae5638abc80eb13dc21d85e7080202ac03a43e38c22116422d83e30e1515d623f84811c0d0ffe302860f0ae901d6200807507fd283e1c0836a9283107c22547cb83ba0a7466386d1164e094a3aac7550f9625040688a509223163c5bb41db915232520e7c1cf03b6007a454c911115224d2081cf1b020522a619f8906908f22a44238864915303440698a0e90a725642c689668d8b214c36280d301a2293a429c8a910a6035c43c4c25867a308e19d89f894433bc451048df91be2342488c33b06722442610cc211c6a174c7274c218bae174471c48898876179a423c889122e0354423488981ae0344444480597120c8c5a047f1981220144b347e98fd21fc260ec6050bfa182c30882949827183c302860b0c22070c4f782750ae9246648c8a11065223d248cc333064a2462530c32514c12b3e312861f159d1d0e3a187088bab18642ea4c119a5e18c45784c0597be3012070c0e101de007a540c17b15010e9624b83a490fb18a463e4475879211d204fc09f10f92c7600c8b1c977b183477749d3881e274a5cec13b0a191fee11b87fa96e713ec69443c789da0f1a5b3c30d196d1a8615086a08b170bf42c54b478b42385a38bc4ef0e2d2cc60c78f5e965b17fc30385790b852c9e0568c4085231684148410b824a042a58ec00d19a5031600680c4914322846a14b158b4a313228ac2bf193906f62708514807300e40de4a81813a346a086c18302191a6e09c87a0800b3de413180050d3529fe01b836f07da0e5a53bc0f501ca0b82482c649120929be28389149463168434942b782120ada104c63313ca082443042b7867e0adc1df47ff84be0e943a947b1856e1f5a38ac4f90e290ef625f83bc8e7b080c60945278f62149c51887fe8bb3196c39e85d894631ec453f8587163e29da293c5271501286e27a85388f63286c19187b114611ef625e86c28f631ec466e8a808f631ef431d803d0b1e29ba2ccc0d30b321ec2088c4f502211c3627b870c961f13dc21d853c95d3169414c8c36958f2b1c61085b718492b1e2d785b318392af66118c2b0b5a30a2558c30f13c5228625188a0914733b467888a3094a2ef2556c4fb044509de13b8204954f0694302819c954b12f43234aa1864a268a493c8410ae90d3624f825e84f7249c1a6819904f60d4417d81b095372a0c1928b54869b09ec0cc834c952f05f40d54927833219dc02c81730f2213cc7ce48d981a20354493414d829a236419188d6829b0cb40a64a95866a0ca44d148a5801e006407e475980320074643873707310b2616487588f131e2445280d301ae21d2452c8a501a2292a531c30903490b4e20d82d2811f01540474a5f8b421d8a4f1ccd903711c0e3818e40939b2a3c55249b797be302a2a9cabf0aa6163c2c48c0e8aa72afc2a98c148d4f14440a845538aa62afc69d4025804a02740b186a7029126d609d87a0934b0c345b247518c5231f469887510ece04944e6499389f6329a4c6c5a10542179a4c3cd9105991fae3f5823092c70e3455042f985720be407682ce929b0764347493d8b4e) (q (ReplayFast.packedGroup 6 0x8341d28ccf0bd916062d0844f16d915860668acb11060a742b08efc84bf073c2c784eb04be16f42d080cd0d560a7431e874d0ea608342f283a5199e16042f6cb7b11122d6a2f2cb6d0656226212fc0cd15960a7412f85618e9a1d4c10683a5199e2b5c4448ab889d713ac5728c9d05b9113e61b85ab0f01073e2c781cf087d10ce30d844f01d2182c59841cf839e03342b08c2685c30d243f48eac839f163c219858f15ca033416e8989071e073c44c42dd97d6109c42d86bf05c1073e0e782dd10e516f630d81d9061a200c60981a48b17163c2c88c1715ca2ed22c0cca5186d10fe21f8f3e8ac334d41a445598b1e3cfc2c7843f865a17b21e2c9df07370c9c5a042f785ee25ea1c7c3250662266a17bc327039d0ba62c48b48848f01bc12341958e1e1eaa077c387198103961c58cc0819b039406680ef032a31bc167c591059d07fe0f081fe81cb1644174403989fa168c0018bb301ca00e2174c589110e03341928b4885cf0eac38342cf8b1229e214bc97d064e2862145c331064a2672134c26912fe0c9c50e4269866215820d1cef9034507fe02d82310fd6152c2a680e68383026c4a041a381c2045a01cc6610c2e016c134860d0c0e180401c40cd8c7603bc01e859d0f9603320c5c03d18a10336077859d019a18ec01e8c6f0ffe062c1a68c50832b0784347411585fa0d1408a82e8819b03bc2ce80cd03fe062c29181948317322c02d82f70572078428b82d1059e152c073818a832b18ec077803d03fe221c066828b0b120a5c6e181c1078a068c0ca8e40852f133c07f87890cae37340d1c7c1033e068c461428b8b3a016c17d82a70dae179c67e841f052d07fe0778ae50c7600f40ff830118a2167414e81dd049a27bc10d41ff80b60ae42c041c18b12195a089c05b04ce0b441c88718819b221c0778113174a03340cac59d042e012c10c82670b7a0652066c887022607041a68523019a07fc2dd8215087e16f42f241ff81de1674061826719a60b9c4f7807f041e092c3df40cd82260d3406685bb041602240438d5a819b03bc2ce8daf01de1674168873f04ce044c66981ff0c1e1834145863b007a07041c7834d01fe300c066438f87160e6c4e7428b80b6099c1c3873683830f14089c0ef0226077431d828b071e0e1c02d803d1b0e1604628859d054e1b5c2f3858b0ab1044e077828b071e0e1c02d859d1916007c08983010c762334262888705a2180439f850f041e04fc2ce88cd019e1b4419b863b048613141fb81c1049636642c489d713d626ec36789c4851703bc2ce805b176609a4300828b06021c64105850e92232fe42f348cd80b619841c5800304d21534070488798de03ba420c3f30ef1209614e85c50b4219242f38c811aed01ee03d8da28fff0be42cf843b12e601d23a5c9af064e2bfa32bc657125d17b61938afc81df162407743cb968a0c8c5c640ef8b1e03bc1e58ca314da25342f645579752155a381c323065a267236fc32b14f9195e1998a2e8bef13b432a458b8686162c02d841f009202622acc2a70ab10f2e1a683ca8b3300741174531897e24ea275c2cb0b56340419b84ea8a2b021c66b414d829a0cbc19a8329131d142e196899889ab193c2f344998ca614c42ef40e781f2039a1c2c4fb09320a24111838501c1126627d84591df203841c68226880f146c0c9827085f3167c63342a98b1e2d8a0cac07d0bc900e601c81f281df0f2c1a682a901de065444c840709460be2203c58f14590be61e5834d055203bc0ca885b040615dc2d58d010676073e2c78a16832b080c31b819481df0aa41e5834d039e0be444c8407093203bc4434407880e0aa417c885b0e06338a154c3cb069a0cac42084a307960d3419587ff039e080c28a850b055216ac20342a99e721d2c77f88410c6e340426a8337122217dc276828701860aa2285c2030a02142c36f451587960d3419588410ffe073c1018301104a24442bb85c119c6080c02d84ed177a145402486768a2b300c14340ef8602080c31b850f00b603ba203c2030aed0d764668bcb0b32256a0e7c2030c6e18ec0e7835d099a148c2038515032b0ae417b81948a2b148c44c851512ad101e42d84070cad0d760e7820306020be442d889906ba255e2c78a649133163c52a48878b1e292242dc58f14e9213e19788f48e0716ac443465785ee1c0a0e7c203039e0cac29187ff0cae1454420c58f16d9195e2c78b7a8a2b3ce43a58eff10fa142e2d58576884f163c5e542e18b1e23320e7c32b0ffe163c31d850b0796338c19b8301040618dc28782e100b62dec5b68b63104a141c7d88619196e2ddc3b3864909de109c28a8c9116b6210432b829d043611d40e7484181d6213a3ffc58f1719195e4968335135912d625a858f17c10b861e582e1069b0bec39542e1895e0b8442082f70b1e1ffa170c65705c2163c1a688988caf0b84195884105ee195a3ffca7514ca1ffc52a484185c2080c31b88410572065617582ef1b6a065442d8d3e9083163c4204657895e1d3c5fe8f390ea6109c19187c512ae2842170c2030c6e0f2c02d83010a1e338c688834506860124023809905c2195a688c58f1a21338e1808ce29a230be418082031a210be618082030c6e143c02d82f8869b2dec1a68b6c9a233444195884194ea29944208a549a232dec5b68841171933ee0cc809885f3) (ReplayFast.packedGroup 6 0x14547878ebf08562ee41738c1503ce0cd44f942e787020b9a2acc42b1771142e2a18a0e895f0c242628243020912364b3832916a90f56184864706123cec302813b03710d4604b8f7a84fb066443f809706a10326643827d0191058e0b18e24820b02ac2ac4035835a041401a876a87070e0c25743878616191a1c1cc9d09190a8e192852685230a8c03b829084570e0c4fe41e783ce201c0f286f1034a03b41c341758fce2a7c067817483cf07942d382cd03ce183c11541e783ca201c16689870c1e079a12fc25f0646142a17ccbe3145101d63b982690b3a03bc03a82f91112108c63183d50a221c321c3c3871b21097e12f89aa8b7b0cb419588568b17212446c88948547168404482a3183a09322c4c8511256229a2acc5c31d8d01c60388323065a264228bc8070b4a0b4430785168a370cac436451799ce36b20e7c1e1039d0bae17588c1104e2dea25fc4bf0d9113963118c10802b17f4609400f802a003a24fc0ef0e6d073e2728797039d11d62788474848b193436c40ef8a9603ba0c2c45916e501060208244811f010c0474069830a01a2007c00f0eb10bbe0a28cbe85d724b442681a71295062610182ef1e8a02f424f82ea81830c1c2a481e119ea1b6c01d80c0823b05140c4811c891b123419a8327124112364cf832911cd0bde14c83070966186c17b848c81cf039c19687cc87c7157407b83e3199913963cb8818897712ec4d88327160112ee1968323133d12be5808329126101b62d3806d0535094612984af04a112d6656835b095f0a3411a44a384ea15da246cc130d462002038c071134d11be2468aa3067a0c8c546442787fa1aa2145c79705150f2e19f87b0877b175c55e417586f605d21c7c91f064e3d3217bc5a705ed07a62d7887c839f03dc62a8b6103d2073a17bc3070c36076414c84b318260932174c2990dd10b8602d86030aa23be216ec92716dd0b3e20f85c8857b1f943fb42a9944e0c8c50842a18e061d2a14bc19906c504164548191020a06e2145c0f71065097e1938afa848f260c3a4421b85ba0c9c192896c83af086c0ef81d103ad086e0d281ad01e636420ebcc951b2206e20a7c7c70ff639544b840e793520c9c57a4071864e2bca02fc33311b500e6038805f0c76154c01c80cd00b616442c48ae7029e16940ea8c7f178a145c186860f0a960dec467873909763bec06780e70e9a27b45e6414f80be01c42c8858913ce0c9c174405f80e200e40eb805b00be086c2ce81e11b5a053c3078ce68437163c03885890072075c4ed83271679075e06681138b42200c0ec829d1dee094c10d830d00fd017e038805f007207840a7860f0cf6053202fc5890b1e34544aa403980e218ec2c7858900720b3c536803d0b1e162453682690b1231ea01cc5890b22163c0eb8071019a091c6078ae71836189412f803917620a5c14585a503ba1984133811306f62c745ff83b70c7a0cac3a68b9109ca017c3c5429789462fb2145c5910b1201c468b4039871600e212fc0710b1216445fd824780e2091c2c4858f0c7600f4145424784be01c412341d784be01c42c785910b12075c6078a79179a16940ee8bc5095e099c29f837b019a2b9c1588625179a0dac2288bec848f16843e585890b1e33ba0ebc25f0b4216242c7807103ae0a5c536829d03ba0d6c1238252852f18ec01e85890b1e01c4145c3251679075e03881d704be09a62d087ca84bf01c42c4828b052d075e2c4858f19e1073e0eb8ef8831710f429c407183161f540e780710b1507fe0f089a4839f062c0e7825f00b607fc36d867b07120aec073425f8b2201c4134418b80e216442c7818b100a01c42c8858f168201c42c8858f0551062e12f807183161f540e7818b00e21684150829d0bce110415e85bb019a163c25f82170fd20d2475383ad05c10af60e785a1053a0af4165c07f04a50af62d0829d0bce110444484f5097e0ef4165801105790b2e02d82cb0aa2198c6a042cb84a6038459382268543073c27a85a10c32016c52f82a10596263432a84411902019c33b8d4f022201fa038c18b0faa062c038858f096a03343f48ca70b5634041e54071831601c40c580ad842e2652038c2cb0b7e26343508b47015a111403889ef1735062e0e782f703160e3c2ce8661019a332c21385bf0692378c1f0438f83160bdc66581cf0b3a27dc213838f054e01f4368444f866a215a1c7c05b0a62044422086770d15062e17b8ccb03c20bdc31d838f03150e6e0c9851a871f0bdc66581cf0a9203942ce84270b82033415386d119fa11ba17bc5591a6a163c17b858f071d073e0e787d5089e0e6c2c5c5910b031604191832d134116064d983271605113e22781cf060e07840d2877f041e0d9a2b0c1e1124913ae07f81f0889f0e6c2c88268884f178410385768737073c3ea81cf199618ec01e81e106bb0d741938329064a23521aec35d12de0ccc46b435d866a0cc447642dd93f20cc44c242a9993a0c9453841cf839e163c2c88be7178e0aa44028299193a29c435f86e911910aa60e7825f8b22163c4ef858f0b220e6a0e7c1cf0b1e128c2578bbe839f163c0e785a1019a13ac12f8ac1084e113c154425f839e163c066825f17d62b8c14e8efb0e9a08346678baf0ac20b74676835c8ac3162c2de885a84bf163c0e784eb0b42097c2b08581089e0a7477d874d0ea6))) (q (q (ReplayFast.packedGroup 6 0x31341ba80350c36092c25981d916ce182c30283068497110c1a485a904be008c1da8493120a092a12fc3bd1d920ebc769424b8fd211bc3ed8381064e0cb4583825f0dfe2be20c4c36f0312007a0e6cb9906462d520c4cc4d088613140114049898a073200dc0350692007c024818900ce20ec00d42439daa0eac76d401b80360d1c2e1401b806a0d240c48067003e012427f857b0072014c3e9824b07fa007c024818909fe1ad40eb817300360dc4121865e8497007c12585ef01d218443078cb506f2075a125c01f189a13241e641898092007c12581891a3217fc79d4189803e01740eb801d04ea01241258803006a00e41b78c4d09fe0d243e9827103fe03a40bb8387031220d41c083bd1d9109c600f8035009201740eb803906de31343e9824b0b3e0d242678ab51a8e15ea125c01f00ba075c1e4801b08461724029827904962cb42bd424b8cbe0fc43d54049806a007c02486390c8e3cec2498605096606940dc81c7019e03dc038424389e635741388425073508963f4846f057a037c22885410aae119a0a6cb3b17060ce456d4049803e053402485ef0c1e2d9c30880e903fe08941bc805b03ad08d61198654839b110c0e68022844b08cc51e414d803e133407383e3007a0e4c184802281cf026c0d64049803e053402480e91561012600f814d00ba075c1b7842301ce008c024844481cf007c02e81d706de31342624071887e039c25d846900e1037e06f84788397004400e805d07f60f420a6c01f00ba075c0a6836f0846008c0588444829b007c02e81d706de313426340df939a0cfc5478af6804732341638ee707563b9200fc14d0966183c5e2814d0966181479d814d003e12cc30584f7029a0764011829d0b42312a011c01f029a0eec0ec8659006a0d241c983e700720f542a984b30576181430586110ff2076406f861b058a15940e580231cbd072e62581cb0d46092a0e5c6530112025c253813b0a79008e11b828d193208d46d58e95004606d40e586b31ee208941078e78803f05342598291006a0eec06f82bb003e076432c834907ce00e426282430a260b6476f43e78fd2163c3e94291877605340ec865909660aec01a834901be00e414887d30726110c20283d587aa0f9c5e444059d962e9c3f88e42831300e415740df83be1d7200fc01f08ea004c06f40ed9d9a3a5c0c483d501da0f9e1be838117590f561bf8381173d0e1e1c389bc879b2ad475643c597a630245f886cf185501862898be505b2018470643bd87560e9c76543bb835a02c40458035069e01fc07c8089015e186c0a684b303b21844302824a871f00e45634387864e2c6a1c1c6490bed0cd63e980ab1d5d0a06140853919f20de2185cab5077a0792184c0b1035908160448204860f186c0d6807f015e022412542f79d4e0eac755414d806a0532140ccf306f1007e23a84f10502007a173cd05050d0b665ef89b7180a140c5f942b996960c9c4f441ad8b76012c01681ac84970a5412542af93c20c9c5a1429f93c216344f940f98c9a19243258067126e03e2145cdfd1d560b6473840b38a7a14dc05985dd083a111a079c697088500d601a83070f3606b201ac307006a03a407981b1009509fe0cc84da839b08cc14583928353008c12081a907760732119c4fd09fe0e4a01acd35006908861f38378806b00e401a41e78a46047201ac353006a0e0a0e0cba717722f4c5158c0883132f441be8bb681f310141e840f18d2e10d42d44035806a0c1c07881b10b76012c07c81ac823b047425b849d1161047646284a517c904167618ebb0b263a42064c38b088503063078378806b00d40608493070e2282060c3070382032426581050182047415c86370311047608e8dff0b1a2fa4465810915c1070606484cb060e04145e988d112ce034c6eb88a505ee27cc5aa8233189103260648639193a16341c740ed963208844dc40c981922c7c31c8bed0b062f9a064cf490616047407680c9121a042458f89690b861fbc4af40c99e92032407687e30e020f3418586391e76327430281a5038e20b41e240ed963e18e44678583119103265e08bd5114e0c2c08e8ac502122c7c2e18b4f1c050186462810915b100d60e0829f18fa0c241b3826d05be0b9c19b827f03ce0abc19a83d5092e2fcc4a385af006a34f4076873519322e8c6d480c900c2271a1eacbd7095e16bc69e8734866b0c241b38c7d05ce079c157826d05be34e476385af0a1625aa157c335091a125c1ea41e798fa0c241b382e712ce2fc45e98c2b006a114424b8629019e34e42328701079a0abc0f38c1485bf23e4167853a853f070414f849305ce31f419b830906ce09fc16f848d0b7e251c4b585af0c5217642168561127116fe63e830906ce04ec01a450b81922a52257cbc317ae2e7c2d78629085a1762246c335091a16344ac448d866e00d4067848d0b1a11945f48c190df616bc342448d88a20f562c68be8866b16345e442df8aa604ec36d429f85ce12320f3c30906ce03240f2c9f3064e2d52064c3090de216940f281e7053e032437342af8702142c16f82af038e298a173c30906ce130c10a8aa683830c241ea84af05ce13141218335181616bc2c68ec7180e070475f8561174d0cd617384c5048610c475f844303823b1c2d785610b1a3062173c4c5048630ac604896717e22f4c28386291d8a) (ReplayFast.packedGroup 6 0x39cc31b80190aca0d4c16a8ead0e7a0d7c13280c3053209ac35e8e2906823a4a119c431055507fe2828f330fcd07ae0ff8b2b143d073e2d281dd0e2903be4e4823481cb080c31b82a7039e08cc69f8019008a07aa001c0030a9a0392070c6270dc5000e07780e100050a06282825a84e3141c12dc5290dba2dd2125cad518b1035e4de80d711d1007600e84428487199420041ff86460c9451a41f791d2034442f41c793b2217c0d088e882af030c0ab81fe81fb0e0451c40f5838e2e041c680f5044d02f631b820301fa02f43bf8698817b0b0405e81f68107020c50f8333124508d611a8981064e287a11ac331154108ce31b82030a1e011c62742258952189c110c3a10a0e1c1a103cb9906562a0a0ffc4ef03fd08165d38559181107fe22b82e683ef080c63b416182c2262a00ac1f70509002e005801483f7024c04a85cc8033006415f81fb0d31077e03984ff0e76077c0b941ed813a19ba0f2c69106c507660ec804a83c313fc1fe8c9683bf02fc6e041d98162317208ec11d12ed075e33182c31055074e0f6857683a30cbc12d41cf854e2a4207bce1d01ed073618b8724838f11645564185830a0e5a020c0270081070e3148a6e8383057c423402582f60092030c79109f20f1c03041bb864a2c5a0dcc843065221920d6c6010a1e1c620d2cab702dd067627c86e6833700441ae4195827628f20c5c2fd06cd062630b838282af065c204414d8022053a014c299005104761938a1282270c944cb40f7910225e202fc05f0e51038e06f83a105790046071830f12160042071c039006a038c00840ed8e121242071c94d01c501ae4a8894f03e1005600b839900d5004600a8011061a03b40ec829d0b420b2a076c03500220c3c0764053829a1b343e7401580220c3c01a8039039a00d400a81e100220c3c029851701d9014e01a8011061e044c029858701ed014e01c805282270054008830f0faa0e3a07bc039065e2582076c03901c5014e0298b0481d327bc25140618d4e0262029c32912650056008830f0aa60184008830d061e014c27c807f02ee13e434d80f70029014e01a8011061e0c3410b8211007203a43e9834900fe0b341ff80530d3e19e442940e980220c34108802d0096026c2bb40e797e6234c0848af080c30044187855300220c3418780350432085c108806101ce1dfc38540e781d2133c55a834900fe00b434d804b011603e4089839301da039a089c4cf0c36171c01c809b061503f65de828880c300d4008830f061a085c108806101d31dfc166406181d20d24016869b0096021c07e85b5099a145420480ed0fa6148403040e986922ad426783e71c8e0bac07680e881fb02fc043815701fa1d8c266851503a60f0c1f5871681db16442c7880481d316343f840e783820f5477340e38226204a060c497127d025e2dd82150882179a024c03100fa2e54025401f9dba0eac76b401d985a100a00ac4cb0a79004600f80150c360044219801d0cce17fc3058f3b037203dc2658b0e803b005400f8011009207840ec8433037600d400e86471e762a9455b86030c0a18041c981b9012e066c0eb837909f205cc27089b50a71025e01a8015003e13e430d8011009207840ec8433038e077c0dd8097003a2a9479d86050372033c08e80e30bfe35241c986010c0607441a480c11b42065412f40c187260a0200ec3490072007204bc04903c2076400a801f002210cc0dd8035069200e41a3801d8fa6007407b895c809300d41a4801f002a13e430d8011007210cc0d289dd0c22182c30285c50cce1de479d81c30fa600761c984cb114203b2008c01f002a13e404b8015003e186c0c5863903120e0c00887f9037216a41e484270181004600f8049002a062c0c4845d0c360e0c31c8011003a00d41a480e9035a039c79d81d90c0216a40ce82f6835b1fa42c182bc8313062c00a801f031203a426189628313062c4f18015003e13e40c4419d87ea08820c5c0490b8600d401c8349066906260d687a10315047623787e907020622073ccd9040a06b2024c035068e007c01c87d3009206e407b85ef01cd044e193832d1609039e1a488a109961e841214049803e01245b2820b0efd025e35a81d68093039c156401b812e307a00ac01f002a075c35a803909fe13cc2ae811d107a20744058823198a204200ac049003612cc40180150225006e00f8049033a00f400d8039039e0abc2c182b8839f15dc156820b0349067679d811d0c0a344a08ec6471e76073c26340498036012400f801d03fe04740f280350692067475741e5806a007c02480390fa618e400e81ff023a07920ffc1d9096907963f482bd0afe160208ec01b003e00d401c8349068e1f4c2bb82ad034a17bc0dc8207023a133406780f71d423b842e983c4839f18142f7419d8b0212ec2d682a0831311bc06f878509360892038c5690ace39ea024c03506920624033801f0072006c0248071033a073c31c81ff0fa602ac125419d803e00d41a4818900ce012430d823280e3186c15686fd096616a411a40498312006c00f8035189a030425981a50372071c0f080cf00920794038819d0c0618041bc4071892601c2024c54f16e201220f2c035007202ac3e9834901823b4425987a703ca15fc157423384660e4c07b87f91a3d030630880c08497133c55a8ee08313062431c801f06de)) (q (ReplayFast.packedGroup 6 0x10e00c80431ce21494052818104ca373c11a804f1ef21abc0b4404f84ca373c05b8043046a2a647364025826a39ca00cc1f900ca37c41328dcf008601a40db8f790d5e013c11a801901022a5c28f81e1004a366c1fb85630886111414e841f04b9006602180651be201a41328dcf016e006473784110302015411a8ce919d61c4c23e809d1cce366c01583f70ac6015c124829d01e501a62448e6c80cb39b403e81350495013e1328dcf02be059c5938d9a8087010c73983ad1cd9010e73680b91cda010c1d38e6a808739d420e853303c21114225859f07ae00647378e6d081e124c1328dcf046a0fcc1fb8d9b013a059c3ce868109c63de47c4817b026a0e8c6f88043036e121c02787830d19001e1328dcf02ce001a031c4070a2500660318d9b1c5a09946e78167000e019400c814880c701a403b8e7100c6036a050c6a30b8a2ada03bc14900c9018e1328dcf00ee366c031800702ce38b2031c06300c901de01b81e107da01dc0e2836f19d60e546298a7e80d30fc41f7824280cb0194739880f076239aa003c0a104ca373c00380b71be239c40f080690b7502861328dcf000e02dc6f8810d1ce2334c034c135076639ca003c00700cb09ec7394007892604341bd8e71014209946e7823503c200c47c48e2d026a37c4736840b000e39bc1b7806502fa00841d1834b07ae2a2a032c05d1ce2028428f85251cea10840de8e230856013e01f82651b9e008411a81e100ca1464034825519f639a2003c40b007e0284010804f07b20db403280070d0219f42718f7906aa11ec06c81b7056a0f04243848b0a8e0daa086ce7101b70ebc73540b9875639c2031c3e50291010e1328dcf02ce008421482351be202dc0be802500c6138c06d804307ae1e741d1867d092a11ec23b89d31cd9010e6f8802502fa09946e78235017239ac1ed83a30a3e010a05ccdf104ca01f409f8e6d086e0bb2021c1e10085018e01282651b9e059c04e823503c21a04357879d152e0f5c28f80439b060bca012c2651b9e02dc0b38021046a06dc34a8f17063e018c06c401987ae0ed41f283e902ca39ac6cd86810d0619fc027809d09c63de41dc80250032388a012c09d04ca373c0b38187092610a411a80b9150200943468461195e04346f88135098d006600c819309c23fba00cce6d008609946e7823503c239d400c8181037e2bac70c82551be2063c7be41499cda106c0f08ce919d6052421b8447088a39d40a58d9b005601e42e286a2830f08d428f85330356060473a41499cda388c20d826503c210dc2228e750a6a05246cd802b02e201da0b2c2651b9e0f5c1f4879d1b35052e28f8e2d009e105402182651b9e08d40f08181013a059c32181ab04aa1abc7be8f79031e37c42448e18829309946e78021009e1054021851f046a02e40c381651c5a0274540866b0c861ab411b82551ec605240a584d1043e0b4c2cc8e62837f12240df80c31be106fe23f8489037e39ca132ce6d04ca092a13dc3b31ce109960f08b9c84bb39dc12e8e668197167462f84250f3e032a131c51b112d094601c80c484970eb4739424399d233ac32a4235824607847c481f99cd60e9c73641e1816239c41d58e6c82f705ec0be8e230dda37c20dfc1351be100a658f81cf06c2170c01441a58c66132a0cac497138102f60a380bc82a701cc2d281d503ba09420a3c607178903ae5128654818b2d2c19280c4816b051c05a40dd85f61b1a062c01114f5029e0628b10812b12947a3408d8a0e157c43e405780fa04fc01b805700fa0fdc593856301ba03ac1c987191789018e341833100c502162398dc080c3126c24a8870804716342c38a6c802f0c4411a83110532004400b8647013d005e188836305260a9c152831103f2011c14c8c9f011a005c011808502761bac04a8673054a0a4c32f84df00c20d444e484c503c21a4a042c29305320c440238c9f011a0a9c15281f9002e008c0a980a70b4602142a940a785260a641888047193e023404a82a7054a07e4107801700460d8c27f88850a1e1d5a011c19509f213742894017802e08540538023027616c2011c13f00460374075800f037e0dcc0d2881b05a20e4a0d2c647093e154a046c293054e0a9418881f9008e069400bc059002e0234048855d0ffa1adc1ca813b004507e61b181990d0e1e440fc423586c60a0c13d41a5852e1032097c4d10a25029e09780a7025e06920fcc05901221adc22440d781ae26020f3c24b11c9073e1898994838f3a042408df2823705dc0b980bf020103c63298b6a81df29dc5b040e5892a141c2288750819b0d2403340bd8c2e02f2062c57508bd02f62d18f06813f00e411a4015819a00340e780ee801b20c417d809f0c6e005436380e504060d141a18f4911ba10340068c7705ca17f405e80c505be15f2062c4cb01e2286a05ec4250af9003641883450236003404f820305f61b1c0628cd8813f3d2417d8284803339b420a8e74802b3d2417d84cd03ce005400c8345069a154c101807f048631dc16086c1020213f405e401985f6099200acf4903ce133417d835305aa01fc6d3828d0686390404e82850aca18dc10180191ce6027c11b82991d3e096400a409f85f60d4c16a822f1d2607e413186cb013e3a7c10a8e5d047e03340e3428d85f6079c266826584ca1b842a942858e56154a132c2fb0406) (ReplayFast.packedGroup 6 0xa9c0794013802616742f380b100ea362c45f85ff0c0221044e140f381e605320e2c03d04d1006600c85690ace39fa07cc01101f2295a059c211016503e61928b22809b36d407c4009809a0022020c04d008106fe026823a837b10c46a9401b803621fa07ec37f01f906ee2cf8910837300446004195802222aa08ecb2f00222982089c113023905b600882f882270cc408941518022224a08cc4431bf9036606c823f048233fa06cccd1047a335204bc13702310036008800c812b17c432e406180c20542028c01102d9013601c804d00221bd43d983230f5d013602681bb0d86130c25e803500a2015627c806880a301340dd86c3006a130c2498051012a015439980570eea191406984ed0e621eea02ac6c3006a130c2498054812b1e3c2b740558c2a0f7c1c180550ed230bc3b7405581aa1cc4199877c80a301340dd86c3097a00d43bd87b6809b03640dc81bb00221b0c2498051032a06fc026876d08aa140c4c5871109ce3d1c0de404d812e0154028804d1dea136440b404d8e22139c1928b1f009a1f7c22a85030129025e028805500ae1ee422a85031316025c38887ad09ce0bfc04a81c4832b06540dfc7bb064a1f820cac6c309820c540ca8325039d06560df871109ce1ee40ca87b6839f06fc38884e70fba1f7c0cac503032a07163cf804c837f014402a86bb1dea203206cc821002203ac06c41bd963e01320ddc011037506e600881b903771f2419287f28373004430a81b90e66241461941b980220f7c30a89050eed06de57b83250022289a0d6c01111f905ce4ba83271421012e02580a902e506ae5c38252833301fc14d804a831f28ec1928b08831331a46358654830f07dc4c041819a5e13945f9417b88ae3fc20bac1f50a6d05b602b832500c901de42280771212035447541698942070a0b2c0110c762fbc661416381d6036a0b0c01101b500be0178413047a38bc71884891bd105762d08c4482af0cac06d40c588621274052409182c2342a032c011012222340a88065018a1f12048c0910b06223a048c0110122054601c889082970c944464149963e27241a4413f853a2222086c43104e103d627e80f48173188405c410383062382001c7a5000503ee01c8a8281ef0efc2f8879281e707546538275162903ae192805281b7036401c8a6a81b3275406c8a69039e03da06cc0f70b1a299406c8a6b0faa161453340d981ee163453289d5018b0a6457481dd0ab502ce319886080a702cc4e480b30022285406c83130d86031402984c681b32bec008832b142902ce01c8b3880a7222c0598052819718cc45f40c5964213040218035142a0c547a4879f1e762a4c59a8601018a1bec3ec8ccf1e3e2ccc3c68b0a818b2c84021845106b2151459b4053818a2a4c5908109024607d402940c596422a4c0848123106e2cec59084fd018a2ca428482ef1c0103160ab80539bf20d8c02940b39aa2222c5498b2102120cdc2f987d70daa19a41998043123a09f47008b3b06921424594845702a20792052c5af0119025e6548cda80c30c94030407b864a223a032c05706622162030c01100af015c43b80610b2221e2030c05710ee01842c6887280c3019443a80570b0e21da02bc06110f6015c04b887280af004c02b406180f60184434407b8372167c03d89930c121c8403f824503b101860308871007221e425e86c30f89018643d842b012e21cc65c8061007a21b443281c306760cfc052886680c3025c439842b00c221e44368065011a21d42db852680c3187c2268843089e32442828060814b3d24431406194be21ba02bc0a510d621b4030878710e2131c1d2875300ae3ce443c4057874a1d9c43e85ab031a21d411282ab070210a402b40a590d621b4030878710e221dc05288730862164412d887900ca21d2052c58d10ed025e04b858310e9025e01c887901232c7c3e2407b807221e203ac07d0b76099a009c59d0312004a017cd971b2a12246bc4013812201d42ce8617012e004c1688cc70c0e183c3008031022216e2009c59d042a179c2208c8b03ba029403a8ab7012e085c37b85e10bc600f40598013027e2e843b580391742016c4b28949127205741db8e271d1e3aa41908922802700bc2ce82150bce004404b82170dee0244059853709ea00f40ee80750bc216ac1058b0d0206202400989f7138614fc0d68039018a032c03d8006819725944a38901129224e4358890e80f715ac03d81631c7902ce2ce82150bce085c21c820b012e01d430b8535026a1a5c33880ea812f024403a859d012e0b44663854b006201f450d83948123036c2ce8091016600f432385fb031a084c06c40b380ea33e42ce809101b603cc05940918196024428e40b38b3a01d430b819903f6019c2f08499016503ce21e80750b3a036c0088cf9199627dc02d80cb0332065c033821707c2040c09f85ba81b714cc29780750b3a177c21286171fd2066407540d983f61782065c43d1fe23c5203ac70d0876167403a8c5f01962abc21282090b9901d601e80748173189c3168bf2814b08bc135881e813b004450040818d8a13aa03bc0d301a227fa034c07f023500ce01980bf02da03ea032c549163e219c5e285bc80af317c439404f88a605d2021c0110376291a012c12311450066742856b1dd5001e71680431be200640038d9b1ce239b41d4802500fd)))) (q (q (ReplayFast.packedGroup 6 0x7c212dc0c503cd056e268815a80530a1c01442558a2200a2129c4f30051093e2778028848713b401441eb8c9200a20e8c32b03a100fe1278242801300fc004411981ba0462090c37702410316062824f01f503160d7808303d6037406d80c5031d082624a808c838f0c9c10440f5899a03d2062c0c50449029e0538567038d029e0538f5509023bb20e3c569038d04f65ce81f3098a131c09e8f3a83930acc15881c8849f07ac126c0ad013d092e00881ea815b02b41888994815b02b403f8b4684930c940fb417982f207aa0b2c33d038500e601c816483ab00e40ea4245807236e20c3c039030d060601c8180848700e454d41eb807207aa103c039040d079e01c81e6810700e4041420580720812073c03901cd090601c859a847f00e4362423d8072237a055c039015508ee01c8c84847300e464d423780722e3a11ac03917e108ce01c8acc845f00e459242258072296a10fc03912cd084e01c88e8841300e450f4201807228220fdc03913e507e601c8ad883ef00e45ab41f180722fca0f0c0391815076601c8b12839f00e44d141cb80722d520e4c0391539070601c8b1a837300e43fa41af80722a1a0ccc03915d9065e01c8980832b00e4480418f80722d4400882a2831700e410281ce80db0984014401d8b4e01cc1ad879500da0a7400e418988ae00a2026c08b009903be3a2802880f303bc03c417980de28c20bbc26f00510536204802880df192c326814d05320934037818b06ca0d9c35c813902e101be0a6864b0532094c0378198829b085410b836681bb037414c836513960ba40a6412b81a61f8c24d812a82cb05945a1416d8c1619b46814165864a004453941638d863142054c0290c9202a2002c005035d028600280a082a300144fa4121800a072a08ec005049d04660028824822700142e240d9800a0a52060c0050ccd02a600285c6810300146a44079800a184a034c1c1122e035447640498022058a021c4f1005100f601e819a805704440cb87c2805300a403c816c805300ac0408043024601a436180c1098e13f4177802900922b445ec8109015210b466e8bf68153030401483d700d20c4c66e811880930544060851300520f5c034842b01520124283831319ba110c760404980d2012458f858701f102a603480a9163e337407c857f17b902a603481510182144c04085070b0602a458f8ad2815300ac0408043024601a436180c1098e13f41778caa8087030401480690d86124c06c80a90e822d4c0218bbb066e10ac0e18150815300a406083d700d21b0c2498b1f1172160c45b80a902a1036606080690d861184263803501b2294c17489be81b301a45a9831500520df423080c107ae1b0c2498081199e083438e81130b9e10b42c3844301b23c6c3cf812117ea37f43d484891d6d044e0348cdd03290366060802907ae110c759842b085a2fda060c06919ba01a4015808109f20c4c1b181e504fe22147a94029818200ac03484ff01b200a414740d9806a044a06bc9f10bfe3d4a060c035031d02a60348013116a22b445e889f085e029445d4081939201a203cc32b037101a601c811c80932f6c0098bdc80570044015832511ed00ae48d83331425002e0088a74800b00140f0864f0bc2185c2fc85f50c2a15cc2a940058016012409e8139000a31e41d68c74800b012400583110c3206b4024800b042e193c0f0802b06220c04108824d046e04e4099813d024600e430a861b043e33246918c9319ee00146a2827315762e3a015c00b009204e409e803903c2185c30a861900d200ac4f089bd070201e410f8d4d053e05e426a40798ca2316c63c8c7102ca05e429e402b8016012409c865100d23e4c0b88311060200e40f0802b18b6319462b81f904720d5c630827318d900ae0058049027219440348f9302e20c44180802b015201e409e80390c2a186430d808103f2030410f8d208183078469181d9047209cc687408199be08941008b0f092e2052034c00b009204e409e80390ca2185430c817700d2036404080d7196630e466f81670182080206bc00b009204e43288177007207ec09e80690c2a186430d81c906020c445278901146a254c139821f03b102060f08c5b18ca09040f840698c2a186430d89bd01ae31e424b89c6809300e400581e10ca2185c30a86190c9e186c10b807f00d2094c36281890102316c632824103ee012414f41f78c9e078412986170c2a316c6328c7103e2155412089e083b307846a28d2306ae33220c4c6190c3604e407f41798c2e1864641400b8016185430c8d2d075a084a005c00b03b234ca005c6190c2e193c32880b1083e0824223800b07ae147c2fc85f50c2a154c1178d2b03ee01f40918d2d0af20eb413c8d37013226d40bc8189074632f2117c3a71a59082630b86150c32082421d83931a5600e41ea4225986a337a10fc4970401084e2628d368413078426a41fb8c2e185430c8c3b179107e630b86150c3607e45c540d983c203646218c39047230fa0b2c61902ca30c20fcc1c9146907de69583f7188d07860f0820f0bea17e42bc86170c2a154c2ed87a304a107860f082191a65078610c81d9875634b20eacb5716aa16bc5a84015802200520e7c4431d850036658800c829b01fc28686a881e7140c1194017802e1ba2053c47f188101d605380f900e301c449e40138026) (q (ReplayFast.packedGroup 6 0x4407980d111f6050c50c4069800602440cd80690d86124c0088a5514da29d408680a101b502460cd8069002202440568a708123000c049819b0d86124c0088013028e02f452c88ff14f22a1414780db0c5a141c02181070e12139c10683690e3e024437c40938006066c0348011006a23cc5228a490026051c05e8a4d051e036c0218431191e034200bc0170005020e0088a850b0e29f2034c00319ba01a2040c003008b00d402286c2802f1d1c00b4069800600440348057062a01be00180110b0616343cf8a7880d3000c01a86c30246011602284c680c714242828942806b000c18986c700c600d41ae406380060c4c001806309fa3cec30181f301ea1b0a031c0030626000c36184c103623e22030ca5914662a1407b8a0680bb1e7c001403f807e22cc463403f8a1200fa029c431050100fe28288ae802b000c008803f000613f400a8646807f13f40b1401589f6005201cc32b1135005610b86a301e100363238003849603040088015012a00540088003064a06ba001c015001a078400181810072004419280db040203ec24e8634802b00e40e58053045e07dc2188014801b004404f8039002203140418325001a014c11781f7159e00560ea826e801b01a412785a70f3201cc06482990355000e0088061018a020400180610c960ba400a40038072003410282fb001a000c31b803900d200fc0f5824f0312110c02e80dd0126018c212818f01b2041202ec0690006003417d803f00de18dc02e80ab0406045428780b91976053205cc189049e20a40aa81f303ae078a055c03f03d6005201fc2fb00720034221803e80df31bc001403f83c204bc760400d800631bc034803909f61e640308011010601bc006403980220932001c011049a004404f8011018a02ac2e180030182063c1288069007214040f0814d03d6016400a854500d2078428080dd076a16541e987650e5e053406180b9039213a401f875b048a0cfc0cc81f903d208ca01fc1f101ce12147084039802203141248011015609440c7854519121d843968597043a2ba401c857f007d000e0a98553000601a20a9c0c10156170c188818a820f0e8418e40dd831208e2049c0931e8101a6008809f020e0b14041825d049601a406e832500a607dc0e0817702a61f540b682510b66082411741778072163412e417186fa3c720b6c053085e076205ac4a9016905667988f1c82830714380411786fa12a454f411184860954014410780220312050c2e9014103ee06d843101f503d60d88b9c81a3127423b40c9996203d2060c04505d20182058c0c700510286008801701ba020a022c011002e011400b801101050256192822481030c940dc406986620c940e740178f7a004402a87bd0626004400b806781fe00de01b8dd11ba60eac03e8dd4806f0e9c6e9402b867e00da00bc0170056019c1898b1f0e8e00443c4872b0b0e1622033c02b002e004411f82e903cd019604a84d2806f01a40324017819e1aa406e84f9002e14e401b8171010205042ff8159181a019c0c88fad06860c6c0b682cf0459020606786a909f2005c29c80dd01020fe455b40618022027a00bc0cf002d011606e809e802f005c4ae4037819e13e40b886a9006e0a9c1b38365008a0304050404583260c6a01bc0cf0d5203743868ab68057033c0158045006d00ae0158110806f00dc3de80b0806f033c01b80450f7a0044064811100c1032606787bd006e0114015801100c3096c19886c7030d00ae2988117005605ea022c6a9097e01fa01bc0450f7a033c1888011006e20e4301860d00c208f410b8211046215e455f4061907213d429c86090d521a4c0b883f910aa3a0a01bc4f5008a14e43de8036808b0c4402282fb03e9011606780451072183418887bd0022085c03f86a9047a08c42c68038808b033c18887bd00c2032429980111f1201fc02286750d5208f4068809b18410346092817f1afe0eac6be40c989ea089c03e853c8163018401a80c901a202c2064c7bd015a071c0cb40b1806a1ef40ca87bd015a0cc4109405b9bfa049471f403d839a00da01dc26b0c8100de0bc80c9007a0e4401d8037007200442c680fb0d52087a01ec0b102f2041c1c5803d0712032402d8447083e15dc0fe81a300f9041e01c858d02f2004407d81fb02f2032400880fb04ca081a064c10702f2110c1fb838d07ca032401c82410b1a00f4214823505c212740bb823509f606145e78476830b004410f80fa82ef093c0318238820f00f420f8577040601f4083803d083e15dc0bc84730309041e20e8179019200e40bb81070bd205340088237092616341208199046a03ec15886310a0611540c78743091d08de01e841f0aee05e40c24177807a107c2bb817902ee061602d844303fa0e120bbc03d083e0ab42bb841d083605e4064803900b611ac238858d0482110c0bb8199046a00440fe81850c62140c22a80fb031e050426b82b10a863ca20bcc179002208dc0f34239849e05da0bcc01102f208ec572807c838b0f3c382403d839a098411c80c9038a00f411c4237815a08da137c49d011903de2508507067a03da0e6c1cd00f909ae260807c84d3004436f4267802228ba132c0dd043f0ccc10f426184c22a9434d89d084c309442c3825d802200fa0fdc33103f508e612885830071069626581a51e75078611c81e10a06) (ReplayFast.packedGroup 6 0x13e402580110235041e006804b018a0692047c08f086202e2053cf891d6101d606d843114f1018600380608037006c510809680c301d406e80df014e24a201dc01101f5005e00b8060800700ec0014105802e099a026c0170099038e00b80e28027004c00140cd802e0332081c1490005037e00b80de8203005c2c540fd802e1ed207dc017029d03d600b82dc81e7005c0ed40f19392000a073c0170fd1037600b82bc81b3005c3c240d7802e1f6a068c0170f8d032e00b874e8193005c5af40c7831a000a062c4c30005030e3208002818318fc00140bf8c66000a05ec01716b902ee00b89068173005c5be40b7802e2bca059c017126902c600b81b6815f005c5ac40ad802e288a055c0171711029600b8b7a8147005c44e40a1802e28ba04fc0171465026600b8a2c812f005c51b4095802e2dfa049c0171135024600b8b84811f005c5c84085802e27ea041c0171555020679d800280df005c4d7406d802e2aa2034c0171565017e00b8b8c80b7005c5cb4055802e2e4a029c4c10005012e25e8002808f005c4894041802e2a2201cc017141900b600b8afc805302cc001400f862e000a004c0170006003c0088009004600a4686802d13f606dc283808d08a214a42d5871d0e3e083427384630632123c16b84e90ada28bc5bc8381145900b600180111a1a003c004802300520cf45008507011a114429485ab0e3a1c7c10684e708c60c641d08381140a2de4501402980060004256802c8013000c01c8029001200440008dd91c1200b40928e44807300e401480090022003c020801b000237647228edd008e3b6c094813300ad011e09b81f480830004280850504a6006c01385208073000c0008317002e00440118009001e015c01c88ef0342034c6e54039802e00440e84029866e0044007802900ae05a4019c017055100a6001801700020c141a440098006005c004800f007212dc00180010606004401c812301fe033c007804104a600a4019811a8053004400d80010072048c07f800f019e01041298edb004e38240e1815f1c56060c05d81030d4a3de4087862b122a14040368029010a0b243068ecb046239842aa8a54808307fc011403980060044000802d862e015a007c011001e036a00dc017184a3552007c0170006006c0008303001e308c4fd401b8006005c000800f067a0c0c6aa400f801e006a013c00306060c5c04b81f50161006e0018001062e015c01184b1060603fc00d8edb1bc20b8c0168e128037000c00b8001062e03fc01180570606006c171834f043201fc10b82111f12009c0168ddb074e377a016c05701a630a403b40279b6637dc6bf8def1bea383c06981b3070206a200dc00300020c5c07f8057004612c41818dd901a601dc47a81091c12019404b811f018e1424088400f8006000418b8054801300041818348800f005c1a440018006000417a80388003000c01c80cb0006005c0258039026a37f471f817d00123a74016800f000e130c0238ebb1d6e103c2b580010036009a004c215001100b60518e3e804f003c0038259009600e40df81350515003e10580098006012c01c879f139204d409d8dfd1baa38fc0be80b70012003c1078e9c8013000c00b804b007204d46fe813b1baa02dc72d80271c7e05f44e4879f098600b400381b3008e3aec75b836d00820024755801b8912006c7604047800600e40258eb70982014c2b583a7026a04ec0238da501f23acc6fe8dd51c7e1b941cf839d07ae042a029c0030072012c26086f300bd003e00180a31cb6009c01c804b09823bdc7488eb7036a095c1d3808f1d663aec00786f304ee36941788eaa80973afc1d68eb68073005c02e8eb7002200b402b804b074200e2025c017002200b413140459216000a016c0030022014c02d8dd5005a01140918069097a040407f80bf09f2012a034c123008a014c02d8dd5098e11cc02fceb3074e3ada029c0030246242c3934045800638fc0918ebf024e04a46fe8dd5105e051201ac003097a24ea011c1ad002f000c1898017006a0e041bd86c700d201144718022806b1b1c01a8011008a017a00bc0350d8e0044022805f0006005c363872b00a6011436184931e761874037808112be251411089688103014c02280230b0e12aa037c333004501a63cd8068802f011400b87ed004501ae03583a70ebd0166313862901f101161b38299000601141b1836704da1b0c55b80af173a05bc41f805901323d241a8406980061dc479d40458006011400184ff06c61b0c034813b10b901a60f28f490005008e0018011163e01bc01180f90b0e2962011c0030022008c0378b1f00d229042c38a3e80df3374001406980060044040874701b601a458f80350d86124c0378a4d14f218b41d087070a0e2a12037c00301021d1c00880db085601bc0018b1f010501be001801101021d1c06d8069163e00d436184930a0e09c42948159149501a60018b1f002202043a380db006a008c361849300d2004c0de852700de0df45258a4d04e22942037c0030022036c01186c3092629040528a4280d3008c0088035008703f44f2402380060044021806901ae2c7c01140698006020418a801100862b9406b806f14e1014e58f80028087000c58f80030d86124c008819b012602440348147017a0a3c06d8043012a297402980f8812b000c21886c30926))) (q (q (ReplayFast.packedGroup 6 0x15c06d81a701e23434005809d148a0cf425686e30a0a07ac039400b8006001c007805701b603c407b89ff01ca0cb42d58ca712d9001e07d80010006008c00780570016036c2568007194e025c2d5808d016100562828ce08017000c0788085001e015c0118097000204fc05880c9015a05c437d86d3079600e2004c0130001001e214815d000100160f5805e8003003c0288011000600040028014800300bc065800900020424005801702460b5403285010a12090c00f85390246001c70383a700fa3812000ca590b0e03e42c6800114a9005e00184b1094a2912005c003004a036c00a800b034e008c04b80190161002e001802501b6002400b84310b1a14b438d8eff0016161c0828a7d00522eaa005c0db086214b438d8eff004e008400540278c5605ac293401785aa005a004c015004e03c4004401996d2049437740098006036c0678123140e282c042807713fe069c256832d12da0024371852b01c217ac38e8037041a1f54231873b0456280a004c00301b61414129843100320022013c027006600c40788a00806703c45054031800600c407889fe8063149c314803102d603c450340318936005406981230ec20834018803301e2281c4fe8419187a07ac0ce8a02806705c4478403180061d8401880f100ed00c61b4820d009e02a200ac003002a03c400885270036032c6868031140e27fc5008d1d02d500c60018023002203c400a85270036032c686803102121f4437d8eff0da6196c16d85ab03a62cfa018c011002a00ca017c0f1003500a62e985d1005100ae0018042802b0cac00a80f1064a0102013c0f10435007e01381748033000c00e8442802b000c1958023002a02c408486690d3a04b200ac0030962008a002c0d50045000e07880350a3e001c00a805900a6001400c8069000603bc00f80d9007e3b3c1d38ed6803f00d400a800500b2000c03480ef00320044003801f0162037c0d380cb0a0a392200fc005002a014c02c800300d203bc03f8019006a140c01581a70342357c00f402b9c9a0e9c725401f808e02cc15b80ba803300d428f8005025e07ac28a8f0f0baa360a002c01500a6016401a851f000a04bc28a824f03123e2409e4005802a014c003800508d611b422d818904be01fc00c815b00d603ca00cc01500a60014236807f1abd0016008800509fa03f2002c01500a6006400f80d901be004402c8551006a147c015804500fe1a2403180010aee15e43bf80050c0e01e409e809b01d203cc0ae81a1005e035a00fc011002a014c02c8007008a018c000857704be0016344807f00623e2404480870116013400281bb0b91006600a803d03e6014c01a8007005601147c480630112022c6c085c9003201c400f80f90a0e2d341918054807b014c02c80350a3e001c0338473008a04f40318089011636042e4825f0033037c06e80e301b200644948f55021210c42838aee802b00d428f80150186180c05f828900ce00f402e804500c61434044808b0a2a36042e58060807b030c00a8603007a088a01ac035009200f40258069090500d601a8161006a03aa014c1a703de1c8a000c0290001009e013800080d31a6c000406782620002031c2110001017609c800080b3030400040458432000201dc60b019a04846f1400f801e0002006c325016d00060228001001a00ae09a87268003000401581dd007500ae000802b05a21804040402b800200442d280fa80431f54123400180220174031800101f2161c07a4001804200ac031800100ba0164008806702ae019c00684930a0e01a408683a10e0e0c641c0841715be1d9c6504069801a124c0348c0f15ba10c40b24069801a124c008838109720cac03a4067801a124c0338069011e02441c084b880d3141c08683a100d202aa033c0b9014a019c036406380020174015800d00b200842498063016201ec03780b9014a01b42a083811a1101be283806f070202441d08319082e1d9c0738fb080df141c25c870708520cc41d0815d00dd01ee00684930022036c05080990a0e0e84034c3810e0d018e04085ff0002017401580590042004403183810656036c034809d067a02d4039c173065e054412988f480d3003424980110a0e12e43838429065a0e840ae897c80c70044692800100ba00ac00680590042124c008832b01b629b452a83a10a0e3284114831880bf094c0a840018002008a01bcac301aa2812000c011001a014c00080570296004400680530002015c02e858300f500060068053000226d403e805f006e0e9c71d4037801a014c00089b50056008403e80ef025e01fc01b8d7b1b6238040b38d5f00c500de0068053000226d4092803680bf37ec02f8e3c800300041d583af001a37ec7588e3d08e6017e0928dd2805700ac195805f0022160c53a405f80560174134402b805602c2016c325005900ae02e800d09260044015806900aa025c02f80a30562150402980230702341a033c451001a124c0088541070215fc78e809f06b21bea015c06900ba042402a83a11bf5007603981df1cb20072010c107001a031402580110216019c015810f0216003402580c50a3e37ec03f8ea71b46272c01080a71c7a04940b3817d10960df40f6410f8f120e8448c40678022003402580c50216019a015c011001a012c08580c501fe00dc3aa802b00ed042e00680c500fe) (ReplayFast.packedGroup 3 0x140a08a9e802b000c0098023070200540018023002e02f200ac01301f6001c199800300460e0400a80050166005e67280b0802b000c01184a9022e1c041e78705002a016a009c02d000d002e2c180030012004c00584b1094a2efa009c0070012003c0a5400b8006008c003800b065602c4317845102120e8433480ec801703c4004858301060cac003c0cb000e002c000400781f603c4000815d027e10e40038119022602fc081803a800f000c007805701e2001c011801314162974481819f0255004e003884f000603c46868001027e008c009802b194e16ac007805715921bec77f801b0cb5002e0018007001e)) (q (ReplayFast.packedGroup 2 0x2c006835d00061684003800f053a040407f8ddd18e60472006c0030026002c00a80230702001c07880b11e3a1c041e7800d07ba0ed4066811301a1002e00180230016124c25880c7001e024a002c001000a0056214815d01f50016001801300460e040058007002a02e405780c70926025407d83330ae2) (ReplayFast.packedGroup 1 0x220024003832b01fa000400280fb0006003c27f813f00390016002800100060e4c00980230702))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25537 : (runProg 6 (evenMask 217) (s25537,get4 s25537 0) p25537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h80 h84 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s25537 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4457,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z950 84),(R Z5318 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1974,(R Z5831 u127 127),Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z7254 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4803,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨Z2196,Z6180,Z2196,Z2196⟩,⟨Z3375,(R Z7614 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z490,Z4950,Z490,Z490⟩,⟨(R u84 Z1428 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u7 Z714 7),Z5206,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1726 36),Z5636,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2668 52),Z6919,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4667,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R (R Z5339 u93 93) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z7300 u80 80) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4859 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5432,Z1223,Z1223⟩,⟨Z2249,Z6248,Z2249,Z2249⟩,⟨Z3441,Z7701,Z3441,Z3441⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4975 u93 93) u117 117),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1461,(R (R Z5552 u93 93) u107 107),Z1461,Z1461⟩,⟨Z2459,Z6516,Z2459,Z2459⟩,Z3762⟩,⟨⟨Z771,(R Z5232 u93 93),Z771,Z771⟩,⟨(R u36 Z1773 36),(R Z5717 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2813 126),Z6988,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4732 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5370,Z1088,Z1088⟩,⟨Z2076,Z6056,Z2076,Z2076⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7449 u28 28) u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,(R Z6316 u80 80),Z2284,Z2284⟩,⟨Z3506,(R Z7760 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z5020 u127 127),Z599,Z599⟩,⟨Z1574,(R Z5574 u93 93),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5278 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5758 u107 107),Z1894,Z1894⟩,⟨Z2858,(R Z7070 u80 80),Z2858,Z2858⟩,Z4295⟩⟩,⟨⟨⟨Z267,(R Z4783 u127 127),Z267,Z267⟩,⟨(R u7 Z1143 7),Z5395,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨Z3318,Z7534,Z3318,Z3318⟩⟩,⟨⟨Z470,Z4930,Z470,Z470⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨Z2336,Z6392,Z2336,Z2336⟩,⟨Z3620,Z7793,Z3620,Z3620⟩⟩,⟨⟨Z653,Z5049,Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),Z5610,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2611,Z6680,Z2611,Z2611⟩,Z3882⟩,⟨⟨(R u84 Z905 84),Z5301,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5796 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7163,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4543,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),Z5325,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),Z5850,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z7260,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4816 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R Z5418 u93 93),Z1206,Z1206⟩,⟨Z2207,(R Z6196 u28 28),Z2207,Z2207⟩,⟨Z3384,(R Z7633 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z503,Z4956,Z503,Z503⟩,⟨Z1432,(R Z5534 u93 93),Z1432,Z1432⟩,⟨Z2413,(R Z6468 u99 99),Z2413,Z2413⟩,Z3718⟩,⟨⟨(R u7 Z722 7),Z5216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5640,Z1746,Z1746⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6924,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5344,Z1046,Z1046⟩,⟨Z2030,(R (R Z5871 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z7358 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4866,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1227 84),Z5436,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2253 36),(R Z6268 u99 99),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3458,(R Z7735 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z559,Z4983,Z559,Z559⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5559 u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6536 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3782⟩,⟨⟨Z779,Z5237,Z779,Z779⟩,⟨(R u36 Z1823 36),Z5738,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2821 u117 117),(R Z7000 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4738,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1118,Z5376,Z1118,Z1118⟩,⟨Z2080,(R Z6064 u28 28),Z2080,Z2080⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7458 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R Z5473 u107 107),Z1328,Z1328⟩,⟨(R Z2291 u107 107),(R Z6334 u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3546,(R Z7769 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5578 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨Z882,(R (R Z5284 u107 107) u127 127),Z882,Z882⟩,⟨Z1902,Z5777,Z1902,Z1902⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7075 u80 80) u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4307⟩⟩,⟨⟨⟨Z287,Z4788,Z287,Z287⟩,⟨(R u7 Z1149 7),Z5400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6130 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z478,Z4935,Z478,Z478⟩,⟨Z1388,(R Z5502 u127 127),Z1388,Z1388⟩,⟨Z2346,(R Z6410 u28 28),Z2346,Z2346⟩,⟨Z3663,(R Z7823 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u30 Z664 30),(R Z5055 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1659,(R Z5617 u107 107),Z1659,Z1659⟩,⟨(R u52 Z2620 52),Z6890,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3975⟩,⟨⟨Z910,Z5305,Z910,Z910⟩,⟨Z1954,(R Z5805 u107 107),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z7190 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R (R Z5331 u93 93) u107 107),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7277 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4824 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5423 u93 93),Z1212,Z1212⟩,⟨Z2213,Z6216,Z2213,Z2213⟩,⟨Z3413,(R Z7647 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z520,(R Z4965 u127 127),Z520,Z520⟩,⟨(R u84 Z1437 84),(R Z5539 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2431,Z6480,Z2431,Z2431⟩,Z3737⟩,⟨⟨(R u71 Z745 71),(R Z5224 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5644,Z1758,Z1758⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z6937 u80 80),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z4221⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4699,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5348 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2047 36),Z6038,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3034 57),(R Z7431 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4874 u107 107),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2257 36),Z6292,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3472,(R (R Z7741 u28 28) u99 99),Z3472,Z3472⟩⟩,⟨⟨Z575,(R Z4987 u117 117),Z575,Z575⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5565 u93 93) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2482,(R Z6548 u28 28),Z2482,Z2482⟩,Z3806⟩,⟨⟨Z811,(R Z5243 u117 117),Z811,Z811⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5744,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2828,(R Z7043 u28 28),Z2828,Z2828⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4748,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5381 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z6092,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R Z7502 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z452,Z4901,Z452,Z452⟩,⟨(R Z1339 u94 94),Z5481,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨Z3570,Z7775,Z3570,Z3570⟩⟩,⟨⟨Z629,Z5040,Z629,Z629⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6632 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3861⟩,⟨⟨(R u84 Z892 84),Z5290,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1921 u117 117),(R Z5784 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u52 Z2884 52),(R Z7129 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4351⟩⟩,⟨⟨⟨Z292,Z4792,Z292,Z292⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6138,Z2173,Z2173⟩,⟨Z3326,(R Z7592 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z482,Z4941,Z482,Z482⟩,⟨Z1392,(R Z5508 u127 127),Z1392,Z1392⟩,⟨(R u126 Z2382 126),(R Z6424 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3672,Z7837,Z3672,Z3672⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5195,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5623 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z6894 u99 99),Z2657,Z2657⟩,Z4031⟩,⟨⟨(R Z938 u20 20),(R (R Z5309 u117 117) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1960,(R Z5814 u107 107),Z1960,Z1960⟩,⟨(R u57 Z2947 57),(R Z7217 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4631,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5335 u93 93),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u7 Z1997 7),(R Z5862 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4832,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1219 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2245,(R Z6234 u80 80),Z2245,Z2245⟩,⟨Z3427,Z7659,Z3427,Z3427⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4970 u93 93) u107 107),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1443,(R Z5545 u93 93),Z1443,Z1443⟩,⟨(R Z2451 u127 127),Z6500,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5228 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),Z5650,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6955,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4708 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5363,Z1077,Z1077⟩,⟨Z2064,Z6046,Z2064,Z2064⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7443 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5458,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,(R Z6304 u80 80),Z2261,Z2261⟩,⟨Z3500,(R (R Z7750 u28 28) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z586 68),Z5010,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1554,(R Z5570 u93 93),Z1554,Z1554⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6556 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,Z5750,Z1883,Z1883⟩,⟨Z2839,(R Z7058 u28 28),Z2839,Z2839⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4770 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5387 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6112 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7518,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z461,Z4924,Z461,Z461⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6364 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R Z7781 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R Z649 u93 93),Z5045,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1620 30),Z5601,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2596,(R Z6652 u99 99),Z2596,Z2596⟩,Z3868⟩,⟨⟨(R u84 Z901 84),Z5296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R Z5789 u107 107),Z1928,Z1928⟩,⟨(R (R Z2902 u54 54) u64 64),Z7140,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z296,Z4797,Z296,Z296⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6154,Z2185,Z2185⟩,⟨Z3339,Z7597,Z3339,Z3339⟩⟩,⟨⟨Z486,Z4945,Z486,Z486⟩,⟨Z1423,(R Z5513 u93 93),Z1423,Z1423⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3689⟩,⟨⟨Z705,Z5201,Z705,Z705⟩,⟨(R Z1706 u99 99),(R Z5631 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6902 u80 80),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R Z4068 u93 93)⟩,⟨⟨Z943,(R Z5313 u93 93),Z943,Z943⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z7248 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4464,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),Z5321,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1975,(R Z5836 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z7256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4807,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5415,Z1198,Z1198⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨Z3376,(R Z7615 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z491,(R Z4951 u127 127),Z491,Z491⟩,⟨(R u84 Z1429 84),(R Z5518 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,(R Z6456 u28 28),Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u7 Z716 7),(R Z5207 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5637 u127 127),Z1729,Z1729⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6920,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z5341,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5868 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7322 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4861,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5433,Z1224,Z1224⟩,⟨(R u36 Z2250 36),Z6252,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3443,Z7723,Z3443,Z3443⟩⟩,⟨⟨Z546,(R Z4977 u93 93),Z546,Z546⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5554 u93 93) u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2461,Z6518,Z2461,Z2461⟩,Z3763⟩,⟨⟨Z774,(R Z5233 u93 93),Z774,Z774⟩,⟨Z1791,(R Z5723 u107 107),Z1791,Z1791⟩,⟨(R u126 Z2815 126),(R (R Z6994 u28 28) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5372 u127 127),Z1103,Z1103⟩,⟨(R Z2077 u100 100),Z6058,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7453 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),Z5468,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2287,(R (R Z6324 u80 80) u99 99),Z2287,Z2287⟩,⟨Z3519,(R Z7762 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z609,(R Z5022 u107 107),Z609,Z609⟩,⟨Z1584,(R Z5575 u93 93),Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z6584,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R Z5279 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5759 u107 107),Z1895,Z1895⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z268,Z4784,Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5396 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6124,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z472,Z4931,Z472,Z472⟩,⟨Z1373,(R Z5498 u127 127),Z1373,Z1373⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,⟨Z3645,(R Z7798 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z654,(R Z5050 u127 127),Z654,Z654⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5611,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6688,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3883⟩,⟨⟨(R u84 Z906 84),(R Z5302 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5798 u107 107) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2928 u128 128),(R Z7173 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z999 68) 84),(R Z5326 u127 127),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u7 Z1984 7),(R Z5852 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z7261,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4819 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R Z5420 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨Z3385,Z7639,Z3385,Z3385⟩⟩,⟨⟨Z514,Z4961,Z514,Z514⟩,⟨Z1433,(R Z5535 u93 93),Z1433,Z1433⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,Z3719⟩,⟨⟨(R u7 Z723 7),(R Z5218 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨(R u52 Z2677 52),(R Z6925 u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4688,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1047,Z5345,Z1047,Z1047⟩,⟨(R u36 Z2041 36),(R Z5872 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3031 57),Z7365,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4867 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,⟨Z3469,(R Z7736 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z569 u28 28),Z4984,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5561 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3801⟩,⟨⟨Z780,Z5240,Z780,Z780⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5740,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2825,Z7001,Z2825,Z2825⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z4741,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R Z1123 u94 94),Z5377,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u100 100),Z6068,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3197 126),(R Z7465 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1336 u94 94),(R Z5475 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6340 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3547,Z7771,Z3547,Z3547⟩⟩,⟨⟨Z623,Z5036,Z623,Z623⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩,⟨⟨(R Z885 u20 20),Z5286,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1908,(R Z5778 u127 127),Z1908,Z1908⟩,⟨(R Z2876 u127 127),(R Z7077 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4308⟩⟩,⟨⟨⟨Z288,Z4789,Z288,Z288⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z6132 u28 28),Z2164,Z2164⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z479,Z4937,Z479,Z479⟩,⟨Z1389,(R (R Z5505 u117 117) u127 127),Z1389,Z1389⟩,⟨Z2347,(R Z6412 u28 28),Z2347,Z2347⟩,⟨Z3666,(R Z7826 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R Z674 u46 46),(R Z5056 u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1666 1),(R Z5618 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2623 52),(R Z6891 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R Z3996 u93 93)⟩,⟨⟨Z915,(R Z5306 u127 127),Z915,Z915⟩,⟨Z1956,(R (R Z5806 u107 107) u127 127),Z1956,Z1956⟩,⟨(R u57 Z2940 57),(R Z7191 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4603 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R Z5332 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z7283,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4825 u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z5424 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨Z3415,(R Z7648 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z522,(R Z4966 u93 93),Z522,Z522⟩,⟨(R u84 Z1438 84),(R Z5540 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6484,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3738⟩,⟨⟨(R u71 Z746 71),(R Z5225 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),(R Z5646 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2735,(R Z6938 u80 80),Z2735,Z2735⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5349,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2054,Z6040,Z2054,Z2054⟩,⟨(R u121 Z3046 121),(R (R Z7437 u80 80) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4875 u107 107) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5442 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R Z6294 u80 80),Z2258,Z2258⟩,⟨Z3488,(R Z7743 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z580 68),Z4989,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5566 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2485,(R Z6550 u28 28),Z2485,Z2485⟩,Z3808⟩,⟨⟨(R u1 Z814 1),Z5244,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5745,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2830,Z7048,Z2830,Z2830⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5382 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7503,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z453,(R Z4903 u127 127),Z453,Z453⟩,⟨(R Z1340 u94 94),Z5483,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,⟨Z3572,(R Z7777 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z632,(R Z5041 u127 127),Z632,Z632⟩,⟨Z1606,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2560,(R Z6636 u99 99),Z2560,Z2560⟩,Z3863⟩,⟨⟨(R u84 Z894 84),(R Z5291 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1922 u117 117),Z5786,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u52 Z2885 52),(R (R Z7130 u28 28) u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4352⟩⟩,⟨⟨⟨Z293,Z4793,Z293,Z293⟩,⟨(R u71 Z1169 71),Z5406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6140,Z2177,Z2177⟩,⟨Z3331,(R Z7593 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z483,Z4942,Z483,Z483⟩,⟨Z1393,(R Z5510 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3674,Z7845,Z3674,Z3674⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5198,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5624 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6896,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4056⟩,⟨⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1961,(R (R Z5816 u107 107) u127 127),Z1961,Z1961⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7220 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5336 u93 93) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2007 71),(R Z5863 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z334,Z4833,Z334,Z334⟩,⟨(R u84 Z1220 84),(R Z5428 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2246,(R Z6236 u80 80),Z2246,Z2246⟩,⟨Z3428,(R Z7672 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z4971 u93 93),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u30 Z1449 30),(R Z5549 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6504,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3758⟩,⟨⟨(R Z754 u80 80),(R Z5229 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1764 u100 100),(R Z5651 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4711 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1078 30),Z5365,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2070,Z6048,Z2070,Z2070⟩,⟨Z3071,(R (R Z7445 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5459,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2262 36),(R Z6308 u80 80),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z587 68),Z5016,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1557,(R (R Z5571 u93 93) u127 127),Z1557,Z1557⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6560 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3825⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5753 u107 107),Z1885,Z1885⟩,⟨Z2842,Z7059,Z2842,Z2842⟩,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5388 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z462,Z4927,Z462,Z462⟩,⟨(R Z1362 u28 28),(R Z5493 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6368,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,Z7787,Z3610,Z3610⟩⟩,⟨⟨(R Z650 u93 93),(R Z5046 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5602,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2607 u116 116),Z6656,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3875⟩,⟨⟨(R u84 Z902 84),Z5298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R Z5790 u107 107),Z1931,Z1931⟩,⟨Z2914,Z7147,Z2914,Z2914⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨Z297,(R Z4798 u127 127),Z297,Z297⟩,⟨(R u71 Z1175 71),Z5410,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨Z3341,(R Z7598 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z487,Z4947,Z487,Z487⟩,⟨(R u84 Z1425 84),(R Z5514 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z6446,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R u7 Z707 7),Z5202,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6907 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4083⟩,⟨⟨(R u84 Z945 84),Z5314,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,(R Z5822 u127 127),Z1968,Z1968⟩,⟨(R u121 Z2952 121),(R (R Z7250 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u67 67),Z5322,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1976,(R Z5837 u127 127),Z1976,Z1976⟩,⟨(R u121 Z2957 121),Z7257,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4812 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R Z5416 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,⟨Z3378,Z7626,Z3378,Z3378⟩⟩,⟨⟨Z492,(R Z4952 u93 93),Z492,Z492⟩,⟨Z1430,(R Z5519 u93 93),Z1430,Z1430⟩,⟨Z2404,Z6460,Z2404,Z2404⟩,Z3715⟩,⟨⟨(R u7 Z719 7),(R Z5208 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5638,Z1743,Z1743⟩,⟨(R u52 Z2671 52),(R Z6922 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,Z5342,Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5869 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R (R Z7355 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4863,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R Z5434 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2251 36),(R Z6256 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3445,Z7729,Z3445,Z3445⟩⟩,⟨⟨Z547,(R (R Z4978 u93 93) u127 127),Z547,Z547⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5557 u93 93) u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,Z3764⟩,⟨⟨Z775,(R (R Z5234 u93 93) u127 127),Z775,Z775⟩,⟨(R u36 Z1819 36),(R Z5731 u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4736,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1105,(R Z5373 u107 107),Z1105,Z1105⟩,⟨(R Z2078 u100 100),Z6060,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3120 u128 128),(R Z7456 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4887,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5470,Z1288,Z1288⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6328 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3521,(R Z7763 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z615,(R Z5026 u107 107),Z615,Z615⟩,⟨Z1585,(R (R Z5576 u93 93) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2518 57),Z6586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R Z5280 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5772,Z1897,Z1897⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7073 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4303⟩⟩,⟨⟨⟨Z269,(R Z4785 u93 93),Z269,Z269⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6126,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,Z7577,Z3320,Z3320⟩⟩,⟨⟨Z473,Z4932,Z473,Z473⟩,⟨Z1374,(R Z5499 u117 117),Z1374,Z1374⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨Z3649,(R Z7799 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z657,(R Z5052 u117 117),Z657,Z657⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5615,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,Z3884⟩,⟨⟨Z908,(R Z5303 u117 117),Z908,Z908⟩,⟨Z1951,(R Z5800 u107 107),Z1951,Z1951⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7178 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4555 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),(R Z5327 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1987 7),(R Z5853 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4820 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),(R Z5421 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,(R Z6208 u99 99),Z2210,Z2210⟩,⟨Z3386,(R (R Z7645 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z515,Z4963,Z515,Z515⟩,⟨(R u84 Z1434 84),(R Z5537 u93 93),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2425,Z6476,Z2425,Z2425⟩,Z3722⟩,⟨⟨(R u7 Z725 7),(R Z5221 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z5642 u127 127),Z1756,Z1756⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z6934 u80 80),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z4204⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4691 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1049,Z5346,Z1049,Z1049⟩,⟨(R u36 Z2042 36),Z6032,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3032 57),(R (R Z7413 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4868 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,Z5438,Z1232,Z1232⟩,⟨Z2255,Z6276,Z2255,Z2255⟩,⟨Z3470,(R Z7737 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4985,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5563 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6542 u28 28) u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3803⟩,⟨⟨Z782,Z5241,Z782,Z782⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5741,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2826,Z7031,Z2826,Z2826⟩,Z4255⟩⟩,⟨⟨⟨Z194,Z4745,Z194,Z194⟩,⟨(R Z1124 u94 94),Z5379,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u100 100),(R Z6076 u99 99),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z3198 126),(R (R Z7471 u80 80) u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,(R Z4893 u127 127),Z436,Z436⟩,⟨(R Z1337 u94 94),(R Z5479 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6348 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3548,Z7772,Z3548,Z3548⟩⟩,⟨⟨Z625,Z5037,Z625,Z625⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5580 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩,⟨⟨Z889,Z5287,Z889,Z889⟩,⟨Z1919,Z5780,Z1919,Z1919⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7078 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z289,(R Z4790 u107 107),Z289,Z289⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6134,Z2166,Z2166⟩,⟨Z3324,(R (R Z7590 u28 28) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z480,(R Z4938 u93 93),Z480,Z480⟩,⟨Z1390,Z5506,Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6416,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3668,(R Z7829 u99 99),Z3668,Z3668⟩⟩,⟨⟨Z683,Z5193,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5619 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z6892,Z2625,Z2625⟩,(R Z4015 u107 107)⟩,⟨⟨Z917,(R Z5307 u117 117),Z917,Z917⟩,⟨Z1957,(R Z5808 u107 107),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7205 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4616 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5333 u93 93),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u7 Z1995 7),Z5860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7289,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4828,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z5425 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2243,Z6224,Z2243,Z2243⟩,⟨Z3424,Z7652,Z3424,Z3424⟩⟩,⟨⟨Z525,(R Z4968 u93 93),Z525,Z525⟩,⟨Z1439,(R (R Z5541 u93 93) u127 127),Z1439,Z1439⟩,⟨(R Z2449 u107 107),Z6492,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3739⟩,⟨⟨(R u71 Z748 71),(R (R Z5226 u93 93) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R Z5647 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6939 u80 80) u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5350,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2058,(R Z6042 u80 80),Z2058,Z2058⟩,⟨(R u121 Z3048 121),(R Z7439 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4876,Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z5455 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2259 36),(R Z6296 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3495,(R Z7744 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z581 68),(R Z4990 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5567 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2491,(R Z6552 u28 28),Z2491,Z2491⟩,Z3821⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R Z5746 u127 127),Z1871,Z1871⟩,⟨Z2833,Z7055,Z2833,Z2833⟩,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4750 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5384 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6108,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7508,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z456,Z4921,Z456,Z456⟩,⟨Z1341,(R Z5487 u127 127),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6358,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,(R Z7778 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z646 u93 93),Z5042,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1609 30),(R Z5584 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u52 Z2576 52),(R Z6644 u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3864⟩,⟨⟨Z897,Z5292,Z897,Z897⟩,⟨(R Z1923 u117 117),(R Z5787 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2888,(R Z7132 u28 28),Z2888,Z2888⟩,Z4364⟩⟩,⟨⟨⟨Z294,Z4794,Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5407 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6142 u99 99),Z2180,Z2180⟩,⟨Z3333,(R Z7594 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z484,(R Z4943 u107 107),Z484,Z484⟩,⟨Z1421,(R Z5511 u93 93),Z1421,Z1421⟩,⟨(R u126 Z2386 126),Z6432,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3675⟩,⟨⟨(R Z703 u94 94),(R Z5199 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6897,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4059⟩,⟨⟨(R Z941 u20 20),(R Z5311 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨(R u121 Z2949 121),Z7222,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5337 u93 93),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5864 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7298 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4837 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R Z5429 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2247 36),Z6240,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3433,(R Z7692 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z4972 u93 93),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R u30 Z1450 30),(R (R Z5550 u93 93) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6508 u99 99),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3759⟩,⟨⟨Z762,(R Z5230 u93 93),Z762,Z762⟩,⟨(R u36 Z1767 36),(R Z5652 u127 127),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u126 Z2809 126),(R Z6972 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4716 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5367,Z1079,Z1079⟩,⟨Z2071,Z6052,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5460 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,(R (R Z6310 u28 28) u80 80),Z2280,Z2280⟩,⟨Z3503,(R Z7755 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z592 68),Z5018,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1560,(R Z5572 u93 93),Z1560,Z1560⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6568 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3826⟩,⟨⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5754 u107 107),Z1888,Z1888⟩,⟨Z2848,Z7060,Z2848,Z2848⟩,Z4291⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5389 u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6116,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7527 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z467,(R Z4928 u107 107),Z467,Z467⟩,⟨(R Z1364 u28 28),Z5494,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,Z6380,Z2325,Z2325⟩,⟨Z3613,Z7788,Z3613,Z3613⟩⟩,⟨⟨(R Z651 u93 93),(R Z5047 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,(R Z5607 u127 127),Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6664,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3880⟩,⟨⟨(R u84 Z903 84),(R Z5299 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5793 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2920,Z7148,Z2920,Z2920⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4799 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1177,(R Z5411 u127 127),Z1177,Z1177⟩,⟨Z2188,Z6172,Z2188,Z2188⟩,⟨Z3372,Z7604,Z3372,Z3372⟩⟩,⟨⟨Z488,(R Z4948 u117 117),Z488,Z488⟩,⟨Z1426,(R Z5515 u93 93),Z1426,Z1426⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨(R u7 Z710 7),Z5203,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1723 36),Z5633,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2665 u99 99),(R Z6910 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4091⟩,⟨⟨(R u84 Z947 84),Z5316,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,(R Z5828 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2953 121),(R Z7252 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4535,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),Z5324,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z7258 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4813 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R Z5417 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,Z6192,Z2204,Z2204⟩,⟨Z3382,Z7631,Z3382,Z3382⟩⟩,⟨⟨Z493,Z4953,Z493,Z493⟩,⟨(R u84 Z1431 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,Z6464,Z2407,Z2407⟩,Z3716⟩,⟨⟨(R u7 Z720 7),Z5209,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5639 u117 117),Z1744,Z1744⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6923,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5343 u107 107),Z1044,Z1044⟩,⟨(R Z2024 u99 99),(R (R Z5870 u117 117) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3029 57),(R Z7356 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4865,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨Z3446,(R (R Z7734 u28 28) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z553,Z4981,Z553,Z553⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2472,Z6532,Z2472,Z2472⟩,Z3780⟩,⟨⟨Z777,Z5236,Z777,Z777⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5736,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u126 Z2818 126),(R Z6997 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4737 u93 93),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨(R Z2079 u100 100),(R Z6062 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7457 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4888 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5472 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6332 u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3545,(R Z7765 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z620,(R Z5027 u107 107),Z620,Z620⟩,⟨(R Z1600 u93 93),(R (R Z5577 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2525 57),Z6588,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3840⟩,⟨⟨Z864,(R Z5283 u107 107),Z864,Z864⟩,⟨Z1899,Z5776,Z1899,Z1899⟩,⟨(R Z2874 u117 117),(R Z7074 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4304⟩⟩,⟨⟨⟨Z270,Z4786,Z270,Z270⟩,⟨(R u7 Z1148 7),Z5398,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z6128,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4933 u117 117),Z476,Z476⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3661,Z7808,Z3661,Z3661⟩⟩,⟨⟨Z663,Z5054,Z663,Z663⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5616 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u52 Z2619 52),Z6889,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3885⟩,⟨⟨Z909,Z5304,Z909,Z909⟩,⟨Z1953,(R Z5804 u107 107),Z1953,Z1953⟩,⟨(R (R Z2930 u116 116) u128 128),Z7179,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4571,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R Z5330 u93 93),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u7 Z1990 7),Z5854,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4821 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R (R Z5422 u93 93) u107 107),Z1210,Z1210⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨Z3388,(R Z7646 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z519,Z4964,Z519,Z519⟩,⟨(R u84 Z1435 84),(R (R Z5538 u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,Z6478,Z2429,Z2429⟩,Z3735⟩,⟨⟨(R u71 Z742 71),(R Z5222 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z5643 u117 117),Z1757,Z1757⟩,⟨(R u52 (R u36 Z2680 36) 52),(R (R Z6936 u28 28) u80 80),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z4211⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4695 u117 117),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1072 u117 117),Z5347,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R (R Z7427 u80 80) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4869 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1235,(R Z5439 u117 117),Z1235,Z1235⟩,⟨(R u36 Z2256 36),Z6284,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3471,(R Z7740 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z574 68),Z4986,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5564 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2481,(R (R Z6544 u28 28) u99 99),Z2481,Z2481⟩,Z3805⟩,⟨⟨Z783,Z5242,Z783,Z783⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5742 u127 127),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2827,Z7037,Z2827,Z2827⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4746,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5380,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z7482 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨Z1338,(R (R Z5480 u107 107) u127 127),Z1338,Z1338⟩,⟨(R Z2294 u100 100),Z6352,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3550,Z7773,Z3550,Z3550⟩⟩,⟨⟨Z626,Z5039,Z626,Z626⟩,⟨(R Z1604 u127 127),(R (R Z5581 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z6628,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3860⟩,⟨⟨(R u84 Z891 84),(R Z5288 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u117 117),Z5781,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2878,(R Z7097 u28 28),Z2878,Z2878⟩,Z4348⟩⟩,⟨⟨⟨Z290,Z4791,Z290,Z290⟩,⟨(R u71 Z1165 71),(R Z5404 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨Z3325,(R Z7591 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z481,Z4939,Z481,Z481⟩,⟨Z1391,(R Z5507 u127 127),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6422 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3671,(R Z7831 u99 99),Z3671,Z3671⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5194 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5622 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z4019⟩,⟨⟨Z928,(R Z5308 u117 117),Z928,Z928⟩,⟨Z1959,(R Z5809 u107 107),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7210,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4619 u107 107) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5334 u93 93),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u7 Z1996 7),(R Z5861 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7294 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4829 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R Z5426 u93 93),Z1217,Z1217⟩,⟨(R u36 Z2244 36),Z6232,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3425,Z7656,Z3425,Z3425⟩⟩,⟨⟨Z531,(R Z4969 u93 93),Z531,Z531⟩,⟨(R u84 Z1440 84),(R Z5544 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6496 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3754⟩,⟨⟨(R u71 Z749 71),(R Z5227 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),(R (R Z5649 u117 117) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6943 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4707 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5351 u127 127),Z1076,Z1076⟩,⟨Z2059,(R Z6044 u80 80),Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R Z7441 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5456,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2260 36),(R Z6300 u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3498,(R (R Z7749 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z582,Z5005,Z582,Z582⟩,⟨Z1553,(R (R Z5568 u93 93) u117 117),Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6554 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5246 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨Z2836,Z7056,Z2836,Z2836⟩,Z4275⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4768,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5385 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6110 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z7511,Z3231,Z3231⟩⟩,⟨⟨Z459,(R Z4923 u93 93),Z459,Z459⟩,⟨Z1353,Z5488,Z1353,Z1353⟩,⟨(R (R Z2318 u46 46) u61 61),Z6360,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z7779 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z647,Z5044,Z647,Z647⟩,⟨Z1614,(R (R Z5586 u93 93) u127 127),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6650 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩,⟨⟨Z899,Z5293,Z899,Z899⟩,⟨Z1924,(R Z5788 u127 127),Z1924,Z1924⟩,⟨(R u52 Z2897 52),(R Z7133 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨Z295,Z4796,Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5408 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z485,Z4944,Z485,Z485⟩,⟨(R u84 Z1422 84),(R (R Z5512 u93 93) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),Z6434,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3677⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5200,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6901,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z942 u20 20),(R Z5312 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z7243,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4655,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1025,(R Z5338 u93 93),Z1025,Z1025⟩,⟨(R u71 Z2013 71),(R (R Z5865 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z7299 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4851,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5430 u93 93) u127 127),Z1222,Z1222⟩,⟨Z2248,Z6244,Z2248,Z2248⟩,⟨Z3439,(R Z7693 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z4973 u93 93),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨(R u30 Z1455 30),(R (R Z5551 u93 93) u107 107),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,Z3760⟩,⟨⟨Z770,(R (R Z5231 u93 93) u117 117),Z770,Z770⟩,⟨(R u36 Z1770 36),Z5715,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u126 Z2812 126),Z6978,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5368,Z1082,Z1082⟩,⟨Z2072,Z6054,Z2072,Z2072⟩,⟨Z3107,(R (R Z7448 u28 28) u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R Z4882 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5463 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,(R (R Z6312 u28 28) u80 80),Z2281,Z2281⟩,⟨Z3505,(R Z7759 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z595 u80 80),Z5019,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1566,(R (R Z5573 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2507,(R Z6576 u99 99),Z2507,Z2507⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R Z5277 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5755 u107 107),Z1893,Z1893⟩,⟨Z2857,(R Z7061 u99 99),Z2857,Z2857⟩,Z4292⟩⟩,⟨⟨⟨Z247,Z4782,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5394,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6120,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7531,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z469,Z4929,Z469,Z469⟩,⟨(R Z1366 u28 28),Z5496,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z6386,Z2334,Z2334⟩,⟨Z3618,Z7791,Z3618,Z3618⟩⟩,⟨⟨Z652,Z5048,Z652,Z652⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5608 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2610 u116 116),Z6672,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩,⟨⟨(R u84 Z904 84),Z5300,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1946 u46 46),(R Z5794 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7153 u99 99),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4800,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R Z5412 u117 117),Z1182,Z1182⟩,⟨Z2194,(R Z6176 u80 80),Z2194,Z2194⟩,⟨Z3373,(R Z7613 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z489,Z4949,Z489,Z489⟩,⟨Z1427,(R Z5516 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2394 126),Z6450,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨(R u7 Z713 7),Z5205,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1724 36),(R Z5634 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2667 52),Z6912,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4100⟩,⟨⟨(R u84 Z948 84),Z5317,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1971,Z5829,Z1971,Z1971⟩,⟨(R u121 Z2954 121),(R Z7253 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4455 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25537 ok25537)
