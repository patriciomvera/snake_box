import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s42743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 7453250305681208459296) (lf 57349)) (node (lf 12819095703) (lf 918836583665713163) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1026926274868150312) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 720652914447876108) (lf 1859683) (lf 1859683))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 7969930297422576746566) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 1026940571136852058) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 8633995055385167888428) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 5903633718300100444168) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288473609) (lf 100064618266648) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 102260353220632) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 8043645207327418089526) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091))) (node (node (lf 48929945346057) (lf 136347495235595) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 7379562406379015110684) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912791167120) (lf 1116998268757917760) (lf 114912791167120) (lf 114912791167120)) (node (lf 3260675) (lf 7010483406417541988374) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335429) (lf 3391797) (lf 828759099465662500) (lf 1335429)) (node (lf 105563922088080) (lf 900825487919087680) (lf 105563922088080) (lf 105563922088080)) (node (lf 141300197695665) (lf 125351037157416) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 972859991139221526) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 1117019160754192486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166964805) (lf 900819985864507444) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458493610) (lf 6125057697579801018376) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 128651921014808) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1117002666804314136) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 981884780365398070) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147479) (lf 7969714092754625363980) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 1035922479140667403) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 981870486714236956) (lf 1531963) (lf 1531963)) (node (lf 14497235092) (lf 1035937872303800392) (lf 14497235092) (lf 14497235092)) (node (lf 3195149) (lf 6494019608349008805910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3277119) (lf 1071957877524906022) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 918844280247222283) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 94563771777068) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 909817292937314340) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 105557411561496) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 918844280247222324) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 8781442887394336833544) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 864776894657298443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1117018059967332376) (lf 1466419) (lf 1466419)) (node (lf 1062963875027697804) (lf 8043645209526441345082) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 140754200477880) (lf 6051207677487115059220) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129505521685) (lf 5771788299) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107373) (lf 94563771711528) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495359512) (lf 8412697194487219961932) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 8781587010278994346006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 7674737344151785357360) (lf 13221798021)) (node (lf 125355869642884) (lf 1053954472051294284) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907571876035) (lf 9150422824656682041388) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016421) (lf 972891876573773904) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302667) (lf 3506557) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 105557411659800) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 128649974693940) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1076488969238724782) (lf 5903624713299868942348) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 3489988619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 8412490002516081475612) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040714443) (lf 8634103149472806371386) (lf 16040714443) (lf 16040714443)) (node (lf 2105583) (lf 828753600833699860) (lf 2105583) (lf 2105583))) (node (node (lf 846763051944411276) (lf 918834388602028086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405487) (lf 900819985864507432) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241869901) (lf 8486529214475047567450) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 7453250302382673575962) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3260715) (lf 882806692772347936) (lf 548869)) (node (lf 35736342732825) (lf 981886979388424203) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 109956934729768) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 101164465954828) (lf 7181459523) (lf 7181459523))) (node (node (lf 900799099506311300) (lf 3440987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288670247) (lf 1117012563415990362) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821732469624815622) (lf 1035922479141011500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261412394) (lf 828744803935240200) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5436219409) (lf 105562176487448) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 900825483422728216) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478226456714) (lf 7527172402059630149686) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233353) (lf 819749699241558060) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 8633941003393546321948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151171) (lf 8634103152771341254720) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 8781370837496880168982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3522869) (lf 891813892295540772) (lf 1597575)) (node (lf 2885984291) (lf 105562176667712) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545760) (lf 1035947767908483112) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 738678308073668640) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 85764591550488) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436416071) (lf 1026920777309929524) (lf 5436416071) (lf 5436416071)) (node (lf 893035) (lf 7231862342004387381256) (lf 893035) (lf 893035))) (node (node (lf 5570207763) (lf 136347495104523) (lf 5570207763) (lf 5570207763)) (node (lf 4362477613) (lf 1035940071326973976) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082885) (lf 1116992771199778870) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 828753600296828940) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008776339) (lf 1116987274916986924) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104749883086422042) (lf 9150566931048665137180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 48934106488855) (lf 8486484168583169130568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 7674638250666331865110) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 7305703380186586021930) (lf 2483200005)) (node (lf 29140078370853) (lf 1026930675263766600) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 1116987273641361452) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 101166479220778) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3408249) (lf 385041) (lf 385041)) (node (lf 59926403915789) (lf 119852807553048) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1035937872303685684) (lf 119310502125765) (lf 119310502125765)) (node (lf 1067481769849749676) (lf 972878683709308936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29138736029701) (lf 85767678558219) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550856883) (lf 85765396955164) (lf 12550856883) (lf 12550856883)) (node (lf 5436465227) (lf 8043681238323460374586) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707))) (node (node (lf 10478164982626875817996) (lf 126452897726516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 1116987273641295912) (lf 12684992669) (lf 12684992669)) (node (lf 51133398212635) (lf 9150611993433217990732) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293463) (lf 7453205266386399789082) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3342663) (lf 972881985465417790) (lf 581639)) (node (lf 30239724199971) (lf 1117004867103031372) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758963909) (lf 8412580083304722071596) (lf 13758963909) (lf 13758963909)) (node (lf 843817) (lf 6272523563778688778248) (lf 843817) (lf 843817))) (node (node (lf 1433735) (lf 9060024331) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 119852807651352) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 1117012562409111604) (lf 58829979623499) (lf 58829979623499)) (node (lf 893009) (lf 6493920523659648335884) (lf 893009) (lf 893009))) (node (node (lf 84023517546408279781031942) (lf 102263909990440) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 981870486713958428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1712209) (lf 7527172407557188288576) (lf 1712209) (lf 1712209)) (node (lf 16577847487) (lf 7674728321559367811092) (lf 16577847487) (lf 16577847487))) (node (node (lf 2214846487) (lf 1026920779659116598) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 1035927976698888232) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241755165) (lf 9150621008329054142554) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 7453340374375221149722) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 7305793446681575456800) (lf 548875)) (node (lf 4362346521) (lf 1035930175722176523) (lf 4362346521) (lf 4362346521)) (node (lf 106115691389089) (lf 1053952271081603112) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 675621316220600340) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 2751766537) (lf 1053967666190827620) (lf 2751766537) (lf 2751766537)) (node (lf 127007486189767) (lf 9150566939844758159404) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307900334283) (lf 6051252706886319079432) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14026940557) (lf 112159246352408) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1053947873035026456) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 8486403093894271664182) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 10330573015638421438472) (lf 900814488306286599) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 8043681221830785957916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 918844280918343752) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3359035) (lf 828759099599880230) (lf 1335443)) (node (lf 11476967587) (lf 1026926277217255488) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1053967664244621352) (lf 1597507) (lf 1597507)) (node (lf 125909249589412) (lf 936836691275677728) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1026906483658555416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528713) (lf 900822184887795764) (lf 4899528713) (lf 4899528713)) (node (lf 893029) (lf 8781388844198808289288) (lf 893029) (lf 893029))) (node (node (lf 10403094675) (lf 774704906874748956) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 125351037157400) (lf 106114751783085) (lf 106114751783085)) (node (lf 112713566560397) (lf 9150566945342316298294) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023655) (lf 828759097855049740) (lf 2023655) (lf 2023655))) (node (node (lf 8043492070650799079562) (lf 102258474123275) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 9150620974244193681436) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 8634103157169387765832) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 7674755355251759988778) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1117002668079775816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 8043600165833586163756) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 101166881923120) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 11068532857727317475340) (lf 136347495235608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 981896874993221684) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 7453367386077380771848) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10537312389) (lf 1035913685262712860) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 85767678656540) (lf 12550824083) (lf 12550824083)) (node (lf 7449731147) (lf 9150485882748046737466) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 6493974571253223391252) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 128652189450292) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 112155286732840) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388745191309338) (lf 1026940568519524438) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3490073) (lf 6272640667264605274138) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1630343) (lf 3342667) (lf 936857586492899398) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 125351037157387) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 900814489246040108) (lf 13490495621) (lf 13490495621)) (node (lf 827465) (lf 7674476113383164837896) (lf 827465) (lf 827465))) (node (node (lf 1695919) (lf 85770966892568) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 136347495333912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99740291179273090748661770) (lf 1117019159478976564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657385143260282928) (lf 7305577262904345001996) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 100065692762246) (lf 109960491499560) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957911) (lf 7379517370382741323804) (lf 101717107957911) (lf 101717107957911)) (node (lf 663629) (lf 8486403099391829803072) (lf 663629) (lf 663629)) (node (lf 2105593) (lf 8781587009179482718228) (lf 2105593) (lf 2105593))) (node (node (lf 4228112407) (lf 1116992772206690358) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 981886979388424232) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241853473) (lf 9150639028225121796196) (lf 6241853473) (lf 6241853473)) (node (lf 3178789) (lf 828752502127362080) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1116994970222805003) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 1035940071326973992) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772442819) (lf 747680009770287126) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3473761) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 1117018061242564708) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035941177416278150) (lf 8634112148975479734316) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411765419) (lf 7231844327605877866504) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 119852807421963) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 981894675969933336) (lf 12819226795) (lf 12819226795)) (node (lf 59928820162629) (lf 8043699250522946633782) (lf 59928820162629) (lf 59928820162629)) (node (lf 958565) (lf 7674539165976971395084) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 94567060389932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136352328261814) (lf 9150485866255372320796) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352149) (lf 8633995070778330677320) (lf 14564352149) (lf 14564352149)) (node (lf 3260681) (lf 7969732112650693017622) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3506491) (lf 891813892429758502) (lf 1089541)) (node (lf 12013854883) (lf 1053947873035026443) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 1117021358502264872) (lf 5033746499) (lf 5033746499)) (node (lf 7449927751) (lf 792723702222815268) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 94560953106456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973286981) (lf 105558888153140) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 7674593206973476683784) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 819740903148535836) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1053962166686400536) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323533) (lf 8634112154473037873206) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147481) (lf 936849886958714892) (lf 8121147481) (lf 8121147481))) (node (node (lf 18143888236565) (lf 109955995041803) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 837764092583575592) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526426882073) (lf 9150639012831959007304) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 7674728322658879438870) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 972878686393663536) (lf 11074117765)) (node (lf 125355869642914) (lf 981896878281670732) (lf 125355869642914) (lf 125355869642914)) (node (lf 11953940559313576148996) (lf 9150404810258172526636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108012517094375590) (lf 118759604838488) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 94563771711512) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013001) (lf 1117004865827602484) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943823) (lf 7674755336560062316552) (lf 16040943823) (lf 16040943823))) (node (node (lf 30238650343447) (lf 1116978477548142603) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387172460461703188) (lf 1116978477548240924) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1712335) (lf 8412697184591615311930) (lf 1712335) (lf 1712335)) (node (lf 1941693) (lf 7969714097152671875092) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638221) (lf 837769595309211702) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893935505438) (lf 126450682724392) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14698504347) (lf 1053967664244621398) (lf 14698504347) (lf 14698504347)) (node (lf 3244315) (lf 828755800259641370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3539277) (lf 972891881070067792) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 136348502523990) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311429) (lf 8633977040986658373676) (lf 125907840311429) (lf 125907840311429)) (node (lf 991305) (lf 6493920521460625080328) (lf 991305) (lf 991305))) (node (node (lf 2214731789) (lf 9328459800) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 981884780365135896) (lf 1433647) (lf 1433647)) (node (lf 129206509478091) (lf 9150422830154240180278) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007735) (lf 8781316788803793485836) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 125351036780555) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 8486322014807327686684) (lf 135802102669479) (lf 135802102669479)) (node (lf 114912791199944) (lf 8486421113790339317824) (lf 114912791199944) (lf 114912791199944)) (node (lf 3187075) (lf 6051252714582900473878) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 900822184887795719) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 1116994970222805032) (lf 12819325087) (lf 12819325087)) (node (lf 193520221224992) (lf 666609718516678668) (lf 193520221224992) (lf 193520221224992)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 828759099197227040) (lf 90117)) (node (lf 1302679) (lf 918836587893719098) (lf 1302679) (lf 1302679)) (node (lf 35738356162593) (lf 1035933474257109032) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 738667312957390860) (lf 7181475939) (lf 7181475939))) (node (node (lf 79791760605869320014209030) (lf 3342681) (lf 8781587036667273412678) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 1035947767908483083) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687948871) (lf 9150503889449974857772) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 6051207670890045292552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 100059182202891) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 1026922976333217816) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 8412580088802280210486) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 828744804203675660) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 136348770959400) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 8043645193033766928412) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912656949392) (lf 8412697187890150195264) (lf 114912656949392) (lf 114912656949392)) (node (lf 3293443) (lf 7305631311597431685142) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3424565) (lf 7305703376888051138596) (lf 1597573)) (node (lf 105563922071696) (lf 918839882200645639) (lf 105563922071696) (lf 105563922071696)) (node (lf 141300197630113) (lf 126450683002920) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076771388835266596) (lf 765696607303057434) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3457381) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 1117021359509012586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528773) (lf 918834384642424884) (lf 4899528773) (lf 4899528773)) (node (lf 1062978719843958954) (lf 6272631650169745866760) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 128649974185995) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 112155958018072) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 1026920777310191670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 1053936877918584843) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1026906483659030556) (lf 34638576050203) (lf 34638576050203)) (node (lf 118761350267028) (lf 1053952271081717832) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244301) (lf 828755799991205910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3309887) (lf 7674728331454972461094) (lf 1409392645)) (node (lf 1351717) (lf 109960223178824) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 981879282806980652) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 936838890701586468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 3506547) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 109955994943512) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 109956934729780) (lf 5436416009) (lf 5436416009)) (node (lf 15906676941) (lf 882806691161735176) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 900805692213133323) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1117019159478976536) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 9150449853951027707962) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315055288) (lf 6493929535256949604372) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129505521677) (lf 119852807651339) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107357) (lf 981879282806915112) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 9150566957436944203852) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 6272613645666841002010) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3227975) (lf 7674755358550294872112) (lf 73735)) (node (lf 1368103) (lf 1053954470104891403) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 7379562415175108132908) (lf 13758931139) (lf 13758931139)) (node (lf 6913040425) (lf 5460866824533992112136) (lf 6913040425) (lf 6913040425))) (node (node (lf 1433739) (lf 3539325) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 109955995041816) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 136347495612468) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 909393) (lf 6051198665889813790732) (lf 909393) (lf 909393))) (node (node (lf 84023517438318590189256710) (lf 100064618266664) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 9150359765465805717532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1695943) (lf 9150611983537613340730) (lf 1695943) (lf 1695943)) (node (lf 17248936127) (lf 6494019607249497178132) (lf 17248936127) (lf 17248936127))) (node (node (lf 846764701413179532) (lf 918834384642424843) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691405471) (lf 918834384642424872) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241869853) (lf 8634103167064992415834) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 7674611231267590848538) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 891813892027105312) (lf 155655)) (node (lf 2214830105) (lf 1026922978682372154) (lf 2214830105) (lf 2214830105)) (node (lf 106115691421881) (lf 981894675969933352) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504023779) (lf 882782501033508876) (lf 15504023779) (lf 15504023779))) (node (node (lf 109960357789828) (lf 3473755) (lf 109960357789828) (lf 109960357789828)) (node (lf 2751782921) (lf 1117012562409111563) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821735768226848774) (lf 1116987273641639980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288167125515646877738) (lf 7305586267904576503816) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9731940489) (lf 105557411430411) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 105558888153112) (lf 7449468967) (lf 7449468967)) (node (lf 8634058123378647646346) (lf 900819986804178998) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 84628054144109948558278664) (lf 837764097751072812) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151123) (lf 9150611986836148224064) (lf 5839151123) (lf 5839151123)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3359031) (lf 7674728330355460833316) (lf 1204363)) (node (lf 3422855203) (lf 105558888153099) (lf 3422855203) (lf 3422855203)) (node (lf 9445602264933595480224) (lf 1053962166686400552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307497435301) (lf 792721503199559712) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017453136196747268) (lf 3457387) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129205167038635) (lf 85765396856856) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120453641) (lf 1035927976698888244) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 7305649318299359805448) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 136348770959384) (lf 1812127763) (lf 1812127763)) (node (lf 4362477609) (lf 1053954470104891416) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323595) (lf 8412697182392592056374) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040055) (lf 7453232280287582666764) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 100064618266676) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 8486529180390187106332) (lf 103916399583387) (lf 103916399583387)) (node (lf 47834326425623) (lf 8634058121173113978952) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 7453277332776530870314) (lf 4630683653)) (node (lf 55528357437477) (lf 1035937874518523976) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 7084369473998944649260) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 909820591472197674) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 3424633) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 125351036780568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 110514274869385) (lf 1053952271081603124) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7305766411889671651336) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 981870486713761803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 864776894657396764) (lf 12282388643) (lf 12282388643)) (node (lf 5436465223) (lf 8412616119798322495546) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 7969687075554907602964) (lf 1007675) (lf 1007675))) (node (node (lf 10478164980977407000588) (lf 126450682724363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044787617948) (lf 100059182432296) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 50033349713947) (lf 8634112166567665778764) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 7969714100451206758426) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3162443) (lf 1071961177267748926) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 119855827861590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 8633941012189639344172) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016361) (lf 6493884492663606050824) (lf 8121016361) (lf 8121016361))) (node (node (lf 1695879) (lf 100064618266635) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 125351036878872) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829979639883) (lf 1035953265466703924) (lf 58829979639883) (lf 58829979639883)) (node (lf 892977) (lf 828743704692031500) (lf 892977) (lf 892977))) (node (node (lf 100615985488019) (lf 105562176487464) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 1026906483658752028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 663631) (lf 900825484362317888) (lf 663631) (lf 663631)) (node (lf 2023615) (lf 7674737328758622568468) (lf 2023615) (lf 2023615))) (node (node (lf 4228128799) (lf 1026920777309929483) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 1116992771199516712) (lf 12953575607) (lf 12953575607)) (node (lf 1794255) (lf 9150639022727563657306) (lf 1794255) (lf 1794255)) (node (lf 3178785) (lf 7453376403172240179226) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 7674728328156437577760) (lf 286739)) (node (lf 4362346513) (lf 1053944576446644282) (lf 4362346513) (lf 4362346513)) (node (lf 141300197744825) (lf 1117002666804314152) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772475619) (lf 738671711003901972) (lf 15772475619) (lf 15772475619))) (node (node (lf 221195) (lf 3375457) (lf 221195) (lf 221195)) (node (lf 3288670217) (lf 1053967664244621323) (lf 3288670217) (lf 3288670217)) (node (lf 927851487757353094) (lf 8486529189186280128556) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130307900137643) (lf 6125039683181291503624) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 112155286503435) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 1116998268757737496) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 8633977046484216512566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 900814492534374444) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 8412616103305648078876) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698569923) (lf 8043699260418551283784) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7231862349700968775702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7674638259462424887334) (lf 1597587)) (node (lf 12013838499) (lf 1026926274868150283) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1117018059967332392) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 936836691678330912) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 1035913683047514136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 1116994970222805044) (lf 48933703852101) (lf 48933703852101)) (node (lf 893005) (lf 6494001586253917896712) (lf 893005) (lf 893005))) (node (node (lf 12013707411) (lf 774704900767711243) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 128649974693912) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871693) (lf 8486529194683838267446) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023607) (lf 7305703363693911605260) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539944263818) (lf 105562176487476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 9150638988642703196188) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973401673) (lf 9150611991234194735176) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 972878684648833046) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 7969903260431649685546) (lf 11074084997)) (node (lf 125905692565667) (lf 112159246434380) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512800755778) (lf 8412535047308448284716) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1108016365720846534) (lf 1071953476592713776) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 11068532859376786243596) (lf 94561490010136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311039013061) (lf 1026932871938015284) (lf 119311039013061) (lf 119311039013061)) (node (lf 13503516619794991923246) (lf 7674728314962298044424) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85771907383428) (lf 1035913683047514123) (lf 85771907383428) (lf 85771907383428)) (node (lf 837769598262853778) (lf 981870486713860124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7449731143) (lf 8043699252721969889338) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 828750302298767380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 86322065875085) (lf 136348502523956) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211743) (lf 5771788328) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584816600607743361050) (lf 1053962166686400598) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3522841) (lf 828753601236353050) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1071965575314260038) (lf 1122313)) (node (lf 127005875298467) (lf 126452897726550) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571875973) (lf 8043681230626878980140) (lf 125907571875973) (lf 125907571875973)) (node (lf 827433) (lf 5903624711100845686792) (lf 827433) (lf 827433))) (node (node (lf 7600842271574581133446) (lf 85763786211339) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 837769590141796376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291233317385788735498) (lf 1117021358502264884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 7453151215494289850380) (lf 958563) (lf 958563))) (node (node (lf 100066162565254) (lf 112155286634507) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091751) (lf 7527091322972686172188) (lf 105015777091751) (lf 105015777091751)) (node (lf 663625) (lf 8633977051981774651456) (lf 663625) (lf 663625)) (node (lf 2105537) (lf 6272586621870053474326) (lf 2105537) (lf 2105537))) (node (node (lf 10805829787) (lf 1116992771199516683) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 1026922976333217832) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241787937) (lf 9150639029324633423974) (lf 6241787937) (lf 6241787937)) (node (lf 3195173) (lf 7231862355198526914592) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 7674593222366639472676) (lf 1106053)) (node (lf 88521290514576) (lf 1116994971498381370) (lf 88521290514576) (lf 88521290514576)) (node (lf 106115557171361) (lf 1053954470104891432) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772442787) (lf 101165137092630) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 32438747488291) (lf 1053968763756265483) (lf 32438747488291) (lf 32438747488291)) (node (lf 1035941177349128326) (lf 9150620983040286703660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 7305631303900850290696) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 125353386082328) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1026930672914726936) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 8412634131997808754742) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 7969687071156861091852) (lf 958517) (lf 958517))) (node (node (lf 85232590957989897477251082) (lf 981879282806915083) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16644513974) (lf 8043699236229295472668) (lf 16644513974) (lf 16644513974)) (node (lf 14161584277) (lf 9150503904843137646664) (lf 14161584277) (lf 14161584277)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3522875) (lf 909828290939273254) (lf 872488965)) (node (lf 15235080355) (lf 1116998269764829248) (lf 15235080355) (lf 15235080355)) (node (lf 5570650179) (lf 819749693805723692) (lf 5570650179) (lf 5570650179)) (node (lf 7449927719) (lf 792723702625468452) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3539313) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 3489988632) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 981890277923356724) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 6494019600652427411464) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 819740897712504843) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 1117012562409111576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 9150620988537844842550) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583256) (lf 7453376395475658784780) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236557) (lf 112159246352436) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 864785690750451752) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8120901705) (lf 981896874993303628) (lf 8120901705) (lf 8120901705)) (node (lf 3227925) (lf 7674737329858134196246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 1071957878195994672) (lf 13221601413)) (node (lf 1026915284114751620) (lf 1026932871938015239) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512800755716) (lf 7379535393577343860780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1108016365720617126) (lf 936856482484977732) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 981879282806915096) (lf 130304007577771) (lf 130304007577771)) (node (lf 972891882211819716) (lf 119852807929908) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040943791) (lf 7969930263337716285448) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836387863) (lf 94567060045864) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363716796102272647188) (lf 774704901304713244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16040730831) (lf 8486484160886587736122) (lf 16040730831) (lf 16040730831)) (node (lf 17181802684) (lf 6125057704176870785044) (lf 17181802684) (lf 17181802684))) (node (node (lf 720662262378037388) (lf 837769590141796363) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 128649974415400) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 1117018059967332438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7010528444612839030810) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 1071971072872398928) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 136347495612427) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369543813) (lf 9150485875051465343020) (lf 15369543813) (lf 15369543813)) (node (lf 991273) (lf 828743704423596040) (lf 991273) (lf 991273))) (node (node (lf 3288473613) (lf 94560952975371) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1026920777309929496) (lf 3288719403) (lf 3288719403)) (node (lf 120410282221763) (lf 7379562420672666271798) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 48929945346069) (lf 126452897726504) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 9150404801462079504412) (lf 135802102669463) (lf 135802102669463)) (node (lf 941365585509941392) (lf 8633995066380284166208) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 6125039690877872898070) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 900822189115768890) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 900825483422728232) (lf 12819292335) (lf 12819292335)) (node (lf 193520221159456) (lf 666609718919331852) (lf 193520221159456) (lf 193520221159456)) (node (lf 3227943) (lf 7305658338692754096160) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 7231916398394055458848) (lf 155653)) (node (lf 1564831) (lf 102263641784378) (lf 1564831) (lf 1564831)) (node (lf 175926223028272) (lf 1116998268757737512) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 792710508083281932) (lf 7181492323) (lf 7181492323))) (node (node (lf 79174032212100) (lf 3359067) (lf 7969930299621600002122) (lf 79174032212100)) (node (lf 2751782949) (lf 1053962166686400523) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 981879282807259180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 6124994647185017716744) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 3288604689) (lf 102263641554968) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1035930175722176536) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 8633941017687197483062) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7231799293808627335180) (lf 679987) (lf 679987))) (node (node (lf 48930482233365) (lf 94567060111404) (lf 48930482233365) (lf 48930482233365)) (node (lf 135801968320663) (lf 8412580074508629049372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 8634058116775067467840) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3473717) (lf 7674638258362913259556) (lf 1204359)) (node (lf 1335331) (lf 918839886160166976) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 136347495612456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497681093) (lf 909811795379175450) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 1117021358502264843) (lf 102816082665643) (lf 102816082665643)) (node (lf 40136939708425) (lf 100061329932340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 6493992579054663139336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 128652189450264) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 981896874993221656) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939107644646129676) (lf 1035927976699150390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798679) (lf 828752500785184780) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407060603027) (lf 1116987274648551468) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751532957909034) (lf 1116978477548617756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14094467220) (lf 1117002666804428872) (lf 14094467220) (lf 14094467220)) (node (lf 3260685) (lf 7674611229068567592982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 7674737338654227218470) (lf 2483134469)) (node (lf 29140078338083) (lf 109960491614280) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 1026915279751774252) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 101166210785318) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 112155286634520) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286921) (lf 981894675969933364) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 891813890416492552) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029715) (lf 918820094950866972) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959857203) (lf 1117021358502264856) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027648652) (lf 7527172404258653405242) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905708208312) (lf 828744804740546580) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10477894764999764770828) (lf 125353386082356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 1026915279751708712) (lf 12953559213) (lf 12953559213)) (node (lf 16644776136) (lf 8486529206778466173004) (lf 16644776136) (lf 16644776136)) (node (lf 3227927) (lf 828750302701420570) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3260743) (lf 891817192172601406) (lf 188423)) (node (lf 30239321546787) (lf 1117004866834595916) (lf 30239321546787) (lf 30239321546787)) (node (lf 125907840311491) (lf 864785692227010604) (lf 125907840311491) (lf 125907840311491)) (node (lf 991335) (lf 6051162634893771505672) (lf 991335) (lf 991335))) (node (node (lf 1695883) (lf 3383707) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 112155286732824) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 1026940568519524404) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 909361) (lf 6124985642184786214924) (lf 909361) (lf 909361))) (node (node (lf 84023517546404981246148614) (lf 100059182333963) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65425170161703) (lf 900805692213329948) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040714439) (lf 9150620990736868098106) (lf 16040714439) (lf 16040714439)) (node (lf 2105535) (lf 7674638249566820237332) (lf 2105535) (lf 2105535))) (node (node (lf 1302559) (lf 100064618528822) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 981884780365135912) (lf 12953575611) (lf 12953575611)) (node (lf 761933) (lf 9150612001129799385178) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 8781415875692177211418) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 972878685319921696) (lf 155659)) (node (lf 4362346525) (lf 1026922976333217803) (lf 4362346525) (lf 4362346525)) (node (lf 106115691421857) (lf 1026930672914726952) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772459235) (lf 909804098797781004) (lf 15772459235) (lf 15772459235))) (node (node (lf 109960827576454) (lf 3490139) (lf 109960827576454) (lf 109960827576454)) (node (lf 26940786647049) (lf 1117012563684425818) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 8412697176895033917484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245323) (lf 7674521149379438624776) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10805715085) (lf 109960223064088) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 981890277923356696) (lf 7449600047) (lf 7449600047)) (node (lf 8634058124478159274122) (lf 8043681236124437119030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 10330573015638421454868) (lf 837764092583575563) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 7527172387765978988572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794259) (lf 9150620994035402981440) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 6272631657866327261206) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3408183) (lf 7674737337554715590692) (lf 1335435)) (node (lf 2886000675) (lf 981890277923356683) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 1117012562409111592) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757741859012) (lf 101165808132128) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 95117487743109) (lf 3506539) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 900805692213133336) (lf 129205167055019) (lf 129205167055019)) (node (lf 5973286983) (lf 1053942375476805684) (lf 5973286983) (lf 5973286983)) (node (lf 7315742797) (lf 7674584199774221926408) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570256915) (lf 85770966990876) (lf 5570256915) (lf 5570256915)) (node (lf 4362477585) (lf 1117004865827602456) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 8486484158687564480566) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 100059182432267) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 8634103132980131954716) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104419557713788998) (lf 9150566955237920948296) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 936849888971980842) (lf 4630814725)) (node (lf 55528894308389) (lf 1035937872303685643) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235375299) (lf 7379517379178834346028) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 936842188833816618) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 3449251) (lf 253963) (lf 253963)) (node (lf 11068532859376786292772) (lf 126450682626072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311039013063) (lf 1117002666804314164) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 7674701293364533772296) (lf 7449960551) (lf 7449960551))) (node (node (lf 10182728842672787832836) (lf 1026906486007955484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 900805692213231644) (lf 12282388627) (lf 12282388627)) (node (lf 7449747535) (lf 8486403096093294919738) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 6051252713483388846100) (lf 1007725) (lf 1007725))) (node (node (lf 10478164982626875768844) (lf 128651921014836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564735) (lf 105557411659816) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191374922) (lf 9150621000632472748108) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3408153) (lf 828752501724708890) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1237127) (lf 3195211) (lf 909834889216999492) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 119852807929867) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 9150449846254446313516) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912811049) (lf 7231754255613330292744) (lf 6912811049) (lf 6912811049))) (node (node (lf 1433759) (lf 112159246352395) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 126450682724376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 58829979607107) (lf 1053967664244621364) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315529777) (lf 7010429357724455305228) (lf 7315529777) (lf 7315529777))) (node (node (lf 819742003734659206) (lf 105557411561483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 1035913683047710748) (lf 105015777091763) (lf 105015777091763)) (node (lf 5436448841) (lf 8043681241621995257920) (lf 5436448841) (lf 5436448841)) (node (lf 1958079) (lf 7674755343157132083220) (lf 1958079) (lf 1958079))) (node (node (lf 2080595991) (lf 1035927978913873974) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 900822184887795752) (lf 12953575599) (lf 12953575599)) (node (lf 1794207) (lf 8634112179761805312100) (lf 1794207) (lf 1794207)) (node (lf 3244321) (lf 7674737332057157451802) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3506477) (lf 7674737335355692335136) (lf 548883)) (node (lf 87045020344130017658339344) (lf 1053944574500093963) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 981896874993221672) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 720658412006014998) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3408225) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8634103141776224976940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 6493974564656153624584) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 9060401176) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 918844280247222296) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 9150485880549023481910) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255098540210) (lf 7305604284502109274124) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 50031738724379) (lf 918828891043889196) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886417590) (lf 8486403079600620503068) (lf 12886417590) (lf 12886417590)) (node (lf 14698569875) (lf 8412634141893413404744) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3440955) (lf 855785095410728998) (lf 1597603)) (node (lf 15235063971) (lf 1035933476472012864) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1053968763756265512) (lf 5033730115) (lf 5033730115)) (node (lf 129757741613220) (lf 972865488697360416) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 1053928081825431576) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436416069) (lf 900825483422728244) (lf 5436416069) (lf 5436416069)) (node (lf 892973) (lf 828753600028393480) (lf 892973) (lf 892973))) (node (node (lf 14161191059) (lf 85770967089180) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 136347495612440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306155323589) (lf 8634103147273783115830) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 882806691430170636) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539877081226) (lf 105557411659787) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221098) (lf 94561490010152) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120901719) (lf 8634112164368642523208) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 1071957876451164182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 891813893100847152) (lf 13221568645)) (node (lf 125905692565637) (lf 112155958018059) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953832472922519257092) (lf 8486322023603420708908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365720846502) (lf 114361558278224) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 864785690750451736) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1035940071326974004) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 7674737322161552801800) (lf 16040943847) (lf 16040943847))) (node (node (lf 1237015) (lf 1053928083772227612) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 1026906483658653724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027448523) (lf 9150503897146556252218) (lf 14027448523) (lf 14027448523)) (node (lf 2105581) (lf 7305631310497920057364) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186381) (lf 136347495333899) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 119852807651368) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569931) (lf 1117012562409111638) (lf 14698569931) (lf 14698569931)) (node (lf 3162395) (lf 7453232287984164061210) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 936859785516154954) (lf 40133852209157)) (node (lf 127005875364007) (lf 126450683002891) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 8412616112101741101100) (lf 15369609413) (lf 15369609413)) (node (lf 8120999977) (lf 6051198663690790535176) (lf 8120999977) (lf 8120999977))) (node (node (lf 1187857) (lf 9060024344) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 900819985864507416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813212455107) (lf 7379535399074901999670) (lf 113813212455107) (lf 113813212455107)) (node (lf 958547) (lf 7674512144379207122956) (lf 958547) (lf 958547))) (node (node (lf 819742003734659206) (lf 9060401192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 8043600157037493141532) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858317001) (lf 9150485886046581620800) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 828747003898052630) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829783) (lf 864793392096739386) (lf 10805829783) (lf 10805829783)) (node (lf 12819325111) (lf 1035930175722176552) (lf 12819325111) (lf 12819325111)) (node (lf 5973352481) (lf 630578722877046792) (lf 5973352481) (lf 5973352481)) (node (lf 3309861) (lf 7305649331493499338784) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 828755800930730020) (lf 1138821)) (node (lf 105563922088092) (lf 900825487650652224) (lf 105563922088092) (lf 105563922088092)) (node (lf 106115557105825) (lf 1117004865827602472) (lf 106115557105825) (lf 106115557105825)) (node (lf 8634112179769926238370) (lf 936831193717538838) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 3514795) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1117019160485757030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 9150638997438796218412) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690250) (lf 7674566185375712411656) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 125351036649483) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1035937872303685656) (lf 12819226791) (lf 12819226791)) (node (lf 51132727140365) (lf 8486421108292781178934) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023543) (lf 828750301761896460) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1026915282100977708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 8412634117704157593628) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564237461) (lf 981894675970048072) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3162431) (lf 936849888703545382) (lf 1409359877)) (node (lf 12013887651) (lf 1116998268757737483) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 864785690750517292) (lf 13356277955) (lf 13356277955)) (node (lf 6912794663) (lf 101166076616740) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 100059182333976) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899512329) (lf 1026926274868150324) (lf 4899512329) (lf 4899512329)) (node (lf 15906726117) (lf 828759097586614280) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 837755301658050588) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 1035953265466703896) (lf 105564995960976) (lf 105564995960976)) (node (lf 1062963875027697860) (lf 9150639002936354357302) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775325369) (lf 7674737324360576057356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 112155286732811) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 900814488306286632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973286937) (lf 1026932871938097228) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 7674755344256643710998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 7305766433879904206896) (lf 11074183301)) (node (lf 125355399856260) (lf 1026932871938015243) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713432342723) (lf 8043618180232095678508) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 936857582399258694) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (node (lf 103915460059301) (lf 1026915279751708696) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 125351037157428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911055) (lf 5534689831825006821388) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832447000599) (lf 94560953106443) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387172460461588500) (lf 7379472334386467536924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13893198023) (lf 8634058113476532584506) (lf 13893198023) (lf 13893198023)) (node (lf 2105591) (lf 6272631656766815633428) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228692) (lf 864791193073483830) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732412989545260630046) (lf 136347495333928) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410617757850) (lf 1117019159478976598) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 7231889373497756303386) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 7674737351848366751806) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 1026940570868416602) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412634141899923931268) (lf 8043699245025388494892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 598057) (lf 7305577260705321746440) (lf 598057) (lf 598057))) (node (node (lf 5435957261) (lf 9060122648) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 1116992771199516696) (lf 3288719399) (lf 3288719399)) (node (lf 129206375243971) (lf 7527136373262611120182) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007699) (lf 6051207673089068548108) (lf 1007699) (lf 1007699))) (node (node (lf 18143619768329) (lf 126450682626059) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 7379535384781250838556) (lf 105015642841255) (lf 105015642841255)) (node (lf 941365585509941392) (lf 9150503900445091135552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 6493974572352735019030) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 900822184887795723) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 105558888153128) (lf 12819292319) (lf 12819292319)) (node (lf 193519952724000) (lf 693631316683603980) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260711) (lf 7674593220167616217120) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 7305703374689027883040) (lf 286725)) (node (lf 1318945) (lf 102260353220619) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 918844280247222312) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 792710508485935116) (lf 6913024035) (lf 6913024035))) (node (node (lf 900799099506311300) (lf 3391835) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 1117012562409111559) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 1026915279752052780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 6493929528659879837704) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5436088337) (lf 102258473893899) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1116994970222805016) (lf 7449468971) (lf 7449468971)) (node (lf 8634004080183119200394) (lf 9150449851752004452406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 111830139851395718072385586) (lf 7453160222693544607756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 94561490010123) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 8486367050803601473564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 9150566950839874437184) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 7969714098252183502870) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3506485) (lf 8781442902787499622436) (lf 1335431)) (node (lf 2617548835) (lf 918839882200645643) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545776) (lf 1026940568519524392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497681061) (lf 936833393143447578) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 1117021359777448042) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852103) (lf 981884780365135924) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 828752500516749320) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 136348502523928) (lf 3422724115) (lf 3422724115)) (node (lf 3288703017) (lf 1026932871938015256) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114897932) (lf 1053942375477067830) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798647) (lf 7305649320498383061004) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 1116987273641295883) (lf 120409073885339) (lf 120409073885339)) (node (lf 11585104751532957909018) (lf 8412697168098940895260) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14497120404) (lf 8412697192288196706376) (lf 14497120404) (lf 14497120404)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 8781587019075087368230) (lf 4630618117)) (node (lf 55528894275619) (lf 981894679258415176) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 1053936877918650412) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 101166210834470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 3375481) (lf 253969) (lf 253969)) (node (lf 59926672416781) (lf 5771690008) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 1026930672914726964) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 936849886690279432) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004497941) (lf 918820090991050763) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 774704900767809564) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 900822185827434554) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 7674521155976508391444) (lf 1007723) (lf 1007723))) (node (node (lf 10478164982626875818004) (lf 125351036878859) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559197) (lf 1035922479140667432) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 8634103159368411021388) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3293511) (lf 936853188446388286) (lf 319495)) (node (lf 56628540153895) (lf 1117004865827602443) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369543875) (lf 8043645201829859950636) (lf 15369543875) (lf 15369543875)) (node (lf 843849) (lf 6124949611188743929864) (lf 843849) (lf 843849))) (node (node (lf 1302663) (lf 85771235328007) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 5771788312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1053962166686400564) (lf 1663051) (lf 1663051)) (node (lf 7449747505) (lf 6272559594774731063308) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546408279848181766) (lf 102263641554984) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 918820090991247388) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1958095) (lf 9150639005135377612858) (lf 1958095) (lf 1958095)) (node (lf 2023663) (lf 972878684514615316) (lf 2023663) (lf 2023663))) (node (node (lf 2214846491) (lf 981884780365135883) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372719) (lf 1026920777309929512) (lf 106115691372719) (lf 106115691372719)) (node (lf 761885) (lf 8634112174264247173210) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 7453277323980437848090) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3391789) (lf 7305766425083811184672) (lf 286731)) (node (lf 35736342700049) (lf 1035930177937129530) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 1035937872303685672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 936825696562053132) (lf 15369789635) (lf 15369789635))) (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 3288670245) (lf 1035953265466703883) (lf 3288670245) (lf 3288670245)) (node (lf 127007083520195) (lf 8634058105779951190060) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407546245291) (lf 7969669054559328321544) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 109960491499544) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1026926274868150296) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 8412616117599299239990) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421454856) (lf 864785690750451723) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653869361651826838) (lf 900805693153017884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 9150639008433912496192) (lf 1728707) (lf 1728707)) (node (lf 3514795) (lf 6493992586751244533782) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3424567) (lf 828755801064947750) (lf 1597579)) (node (lf 11208532131) (lf 981890281211904064) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 1035953265466703912) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129757741858980) (lf 101165808181280) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 95118293082253) (lf 3539307) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 981870486713761816) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964745) (lf 1116992771199516724) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 7969732104954111623176) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 85764591550475) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 119852807929880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886871749) (lf 8634058111277509328950) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 6862900449933387776138) (lf 102263641554996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 9150611967044938924060) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104419557713788950) (lf 8486529204579442917448) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 7674737340853250474026) (lf 9463472261)) (node (lf 55528894341157) (lf 1117002667811340360) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 819749695953223724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 101166881873968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 11068532859376786292748) (lf 128649974317080) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912455614601) (lf 112155958018100) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927727) (lf 7305793433487435923464) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312403) (lf 1026906483658555403) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 918820090991149084) (lf 12550824099) (lf 12550824099)) (node (lf 5302214727) (lf 8633977048683239768122) (lf 5302214727) (lf 5302214727)) (node (lf 1007709) (lf 6125039689778361270292) (lf 1007709) (lf 1007709))) (node (node (lf 88521223397525) (lf 128649974415371) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 109955995041832) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696388745191374874) (lf 9150639015030982262860) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3424537) (lf 7453223280784909303834) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1368199) (lf 3244363) (lf 936856486981271620) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 125353386082390) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15369576645) (lf 7527172396562072010796) (lf 15369576645) (lf 15369576645)) (node (lf 991333) (lf 7453115184498247565320) (lf 991333) (lf 991333))) (node (node (lf 1695903) (lf 126452897726475) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 128649974415384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 1117018059967332404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 663601) (lf 7231790286609372577804) (lf 663601) (lf 663601))) (node (node (lf 86871553228934) (lf 109960223064104) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107957927) (lf 1116978477548339228) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448841) (lf 8412616123096857378880) (lf 5436448841) (lf 5436448841)) (node (lf 140753999085758) (lf 7969930269934786052116) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 4228112411) (lf 1053942377423388726) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 102260353220648) (lf 12953575583) (lf 12953575583)) (node (lf 14631420062) (lf 9150621013826612281444) (lf 14631420062) (lf 14631420062)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 6494001601647080685604) (lf 548899)) (node (lf 106113677910173) (lf 1116994971229945914) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 1026932871938015272) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 738672810515529750) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3440993) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 1117018059967332363) (lf 58826892337187) (lf 58826892337187)) (node (lf 1035937878814244998) (lf 9150611975841031946284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411962027) (lf 828750301493461000) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 5771558923) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 109956934729752) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140421) (lf 918834385313693750) (lf 51132727140421) (lf 51132727140421)) (node (lf 991349) (lf 7453178237092054122508) (lf 991349) (lf 991349))) (node (node (lf 85231410240267290920763402) (lf 918828887084204043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136352328261814) (lf 8633977032190565351452) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352197) (lf 8486421118188385828936) (lf 14564352197) (lf 14564352197)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 882806693175001126) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1035933474257109003) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 1117019159478976552) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 747687706351681572) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 1116978477548142616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 918839882200645684) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 7305658325498614562824) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 85765396856843) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 1026940568519524376) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724033677) (lf 9150611981338590085174) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 909828289194442764) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 109960223064116) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 819749693805658152) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401625) (lf 9150620998433449492552) (lf 5973401625) (lf 5973401625)) (node (lf 3178773) (lf 7453367393773962166294) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 936849889374634032) (lf 10000375941)) (node (lf 94569074278532) (lf 981896874993221643) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926681079912863791333380) (lf 8633895976193365557292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 114361558327376) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 3375485) (lf 1187979) (lf 1187979)) (node (lf 103915728511147) (lf 900814488306286616) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502109321) (lf 1053954470104891444) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47830433718291) (lf 1053928081825431563) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387172460461703204) (lf 1035913683047612444) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027448519) (lf 1116994970223034426) (lf 14027448519) (lf 14027448519)) (node (lf 2105533) (lf 7674566191972782178324) (lf 2105533) (lf 2105533))) (node (node (lf 88521223348365) (lf 136348770959412) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 125351036878888) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14698569883) (lf 1035953265466703958) (lf 14698569883) (lf 14698569883)) (node (lf 3195163) (lf 6494019610548032061466) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 972888582535184458) (lf 22541666230281)) (node (lf 819750800901554310) (lf 128649974693899) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931077) (lf 8486403088396713525292) (lf 13758931077) (lf 13758931077)) (node (lf 6778593321) (lf 6124985639985762959368) (lf 6778593321) (lf 6778593321))) (node (node (lf 1140957193) (lf 2684551179) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 100061329932312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 8412553067204515938358) (lf 120410416455883) (lf 120410416455883)) (node (lf 958515) (lf 7969660049559096819724) (lf 958515) (lf 958515))) (node (node (lf 18143619768341) (lf 125353386082344) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 8412535038512355262492) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 8043699256020504772672) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 7674539171474529533974) (lf 3162371) (lf 3162371))) (node (node (lf 12819112095) (lf 864793387331960843) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 1053944574500093992) (lf 12819325103) (lf 12819325103)) (node (lf 193520221225040) (lf 936823497538797576) (lf 193520221225040) (lf 193520221225040)) (node (lf 3162407) (lf 7969732118148251156512) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7305676355290286866468) (lf 1204357)) (node (lf 864779649745649808) (lf 900825483422728203) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115288670369) (lf 119852807929896) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 936831194120192022) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3539297) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1117019159478976523) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 864791188308672564) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690218) (lf 7969714090555602108424) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7674638256168252833928) (lf 126452897726488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 1053952271081603096) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 9150503894947532996662) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 87421711769747) (lf 1026915279751708683) (lf 87421711769747) (lf 87421711769747)) (node (lf 16644571321) (lf 9150503880653881835548) (lf 16644571321) (lf 16644571321)) (node (lf 14497235140) (lf 1026930672914841672) (lf 14497235140) (lf 14497235140)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3244351) (lf 972878685722574886) (lf 2483101701)) (node (lf 15235113123) (lf 1116998270033264704) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 900814488306352172) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 891802894427799588) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7526974222789667537028) (lf 3391859) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 102258474024984) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973352521) (lf 1116998268757737524) (lf 5973352521) (lf 5973352521)) (node (lf 15906726093) (lf 7674638242969750470664) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 837755296490422283) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 1053967664244621336) (lf 105564995944592) (lf 105564995944592)) (node (lf 936861435992506508) (lf 7379562422871689527354) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140754200477912) (lf 8781559983183671934988) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 18143888187405) (lf 9060401204) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 918828887084204072) (lf 12953559227) (lf 12953559227)) (node (lf 8120901657) (lf 1117004865827684428) (lf 8120901657) (lf 8120901657)) (node (lf 3326229) (lf 7969930271034297679894) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 1026915284114751620) (lf 1035940071326973963) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495683) (lf 8412553061706957799468) (lf 13490495683) (lf 13490495683)) (node (lf 843877) (lf 936859781019861066) (lf 843877) (lf 843877))) (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1116987273641295896) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 126450683002932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 9060122664) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 8043555121041219354652) (lf 1499191) (lf 1499191)) (node (lf 1695947) (lf 9150566947541339553850) (lf 1695947) (lf 1695947)) (node (lf 17249001663) (lf 6493992585651732906004) (lf 17249001663) (lf 17249001663))) (node (node (lf 846764701413228684) (lf 900819990092513334) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691405495) (lf 837769590141796392) (lf 106115691405495) (lf 106115691405495)) (node (lf 761947) (lf 1117021358502264918) (lf 761947) (lf 761947)) (node (lf 3375389) (lf 7305676349792728727578) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 7674737355146901635140) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 1026940568519524363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8412634126500250615852) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 9328558104) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 900822184887795736) (lf 4228259887) (lf 4228259887)) (node (lf 129207314784459) (lf 864791189785149494) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007667) (lf 6272568601973985820684) (lf 1007667) (lf 1007667))) (node (node (lf 48930482233367) (lf 136348502523944) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 9150422815860589019164) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912791199888) (lf 1026926274868330560) (lf 114912791199888) (lf 114912791199888)) (node (lf 3252619) (lf 828750302432985110) (lf 3252619) (lf 3252619))) (node (node (lf 1302683) (lf 918836587625283642) (lf 1302683) (lf 1302683)) (node (lf 7084410014100092207262) (lf 981890277923356712) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585317652275527712) (lf 720652914045222924) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3309863) (lf 7305676353091263610912) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p42743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ac009800722ed464e031879b0f92464a8c6d18d04dd21064588840a3ef0aec19a517b803203548bd877a9017224440551f5825e47c20b8c06d02e147ce0788580a3e301b4101816ea3db01b409791ec90b3231442c51ef84620bca8f6c1f502dd21a64228868a3d7103c19e51e9918a216422d51e791221f728c4d18901a9479602c82df23c708c412b47ad8f5a03528bec3a301aa45f40cb51bb807a018c07f81b900fa46ec0a551cba39610228f0c10f0669477e8d88214a30708bc8c151b780ba46da8eec7970f450a761d1829ca3b7177c2c385ce910f01bc4434dc59bc213a46e251d9812a0a728ebc32508114756237862c9067236c41951d380c603fc0f4821502c246443f651d1821e47228e7c1190679124e0388557087a124a3d3c80b11221e9a8e6c3110679468604c810f05c646828e5c8cb109547261718338a38f0c4413b51c58ea6232446d88d8a38711d4319408581b6039c04248b780da04bc0b84887862222da423c8db110d20c641888e5108e0cac20248cb919a232a3d9c7b301a9470638d834506b146fe20287918f2220c28dec34506ad45960869164a3771ee446a8794a373156c07947f782161fda8dbc22f04ad46ae38d83452355201606a917b1009200e4698802a36b08b43218270a36723143fd51b18fda1e5e4628796a347019c14391a2a35f05f410a51ad80ca03548c78168a3570d5c89d83a6a353239441851a7823608828d2c051010d468e01e807a8f4323543d050b18e0e1d4c85888bca343016405e519f91aa20128c6d18d0ff546560339194a33b079c0dd80d5014e46263d588d30f3d1fde04c804f01791e26027805103c11e1643480d50f121ed23bcc7f70ffe1de43c2879310ce4622431c7af01a91dfe06a87ab0f5e1de43bf879310c646268c4807ea337035424387af2333231443151978ffe22444335195845a09b28c9c07b000a0582042c0510109462e8c580d4a32323143e2518f8f8a463646287aea3171ec43e38160903b1e1440e51898012121a8b2c09903ae45923e0c8d30f81461e032803f01fe05f48c2c07b22cf03548b38792a3070c74037837304ed1f6e45887daa2e745cc3fb518183da05828bfc8d30fed1f5e46a87d690bf234c42f517d8fae45ee46a87ac8367026c0d95179825e05b28bbc16100f645d63e0917391a61e4a8b8c8d50f71098604e8260a1d3027c874516f8f0a1ffa453c8db114d45b63ff80d50f0a1eca130c3190569096612c802104c106d604d81b4a2d708b413541b5826e06d28b4c32f01aa20648b3c8d30f55459602b80bca2c701bc18e88b7845e09da045c06b01151e363c688b6892f01c421e8496a2c3008c8afc03504ad432602a90c891af235c3a9515d88de167a8adc5690a79456604d81b4a27744ec4185157847208ec38a5123878e448a8aac5c30e7d0d560a1824306a9454e2f3820b0bf145460588544a29f06540e3514d9192208646d8820a29716348a4c4690b3d451e2c685a0a27b1d4c2fd913d11b14516397877507261d0a3c7c89b0f1e213c2035143a1da00da3c8c791108d45061088406a27f211c415c8e5105544f646d8894904716d4643478b9046101c3c5884aa277239440f513986b243be3a990ef10451cee38b873aa26f05741b448c191821c1a442c88511ca1f7a89ac72b0edd44ce08d842e8fa31e3c3e8513191ca2212897c70711122334460487b91ca21ea896c3b707720d3c159512b8fc644a64668822a24f00c4019861ca24b08fc18d82b2a247086405881dea2431ca42db815d0b5d0cb618c82b0841f0cb41078408a23f0c5c159511d8d8611d429e511b8d7e446627f853c8b0717dc46588cd112d15e62bc80df0b05445e3b88740a22b08cc11883baa2270edc1dd809d04620c6415942dd84620b7415851118ac64382887c3e5076d443603581150109442e0998152a19f11148675109813e1574222850ca20f04bc0a95105a20a197c3378dcca20b37243328dc4897f12fc76d84a91dad12fe25f84ad1da9440e0a9803104b944061e083baa1ff036c87ec0df0bdd20f6469883ca1f71dcc87cc3c50eb543de06f80ef043543d60388492810f01ac08980868003002400280010a96129c2d4848502c643ce43287c791621f1a878c0e501d600da877c8cd11b943b611982350e2943ae038855d092543a62af850ca1cf01ac08d84d9010d43962b380f2a1c71564870c1f90bdd437e08990dd80d6021286dc113044701ac26b8086843b088c06d821ca1b31cac3a150d78ab2160286ac06b022a0222869c11921a3107c19e50cf813e157428250c7813e10fc86350cd8aae01c4263843d0929430e2ab90c2a19701ac2ab84cf09294326035811709aa021a863c5290aaa1412862c557099e124a861c4cf0b0143063a9840511b2236c42450bf8e4616fc39d50bd8d8e42ee1e4875aa1730f1c3ad50b78bc21d2427486ad216b1734859c753110a42c647288d6a15f1a3c856c31b056942ae11b82b0a1530b34853c753102622e446f50a58d8e1d6a851c7490bc213a42e950a18c9e424a84fc135027e077284ec7170e4216e439d509b827e06c284cc7170e461cea84bc58f0b2200da84ac74b068e0f3c1d25093846e0c5c13f50918bbe423e3a485870b99423635985e50a41422e2da85bb1ad542266c085b31ae9421e19486b50599) (q (ReplayFast.packedGroup 6 0x1fc0048484a51b22e40a5528b84da1fe442b8458a513445412b5287840a17ba942c43d09354a0e0138256a50318dc24d527fa1da097a93ec03d0f7146768ce8806a4f718f493cc433090d49de2ab849aa4eb10441ca42f18aca03ca176c2f10eb20bb2939c6b1113949c635f875a8e0f2204383526f8f7201f2936c20102e549ae3e09180a4d3044429b80c0a4a71b04179523d8f4648ce3dd814ca44b1d4c4288406a443110c2208714a4370164175853b0181484603d9175230143663b890d8a41b044c904c05121b9481e46e91fd913617da8ddc521236b21dc46e51ab825e05ba8ced1b32461465e0be9180871f075c9294387870e1c341c7518da32e121a3d7c06f0f5d46260489188a30f019c903510380ce4632846c0f92339422e04b920c8f0b153c3c2477980d21de2844c1e9230d10b6033842c853b025414e48e5812e4842471c09724652386184922491bf01a48da48db824a46ea46cc05d22052356845908891a701c491e48cd83d247f2462c54b24352306048922091731d2c8d548b380ba095a03fc06300fd01ee031807a8103018c040407d80c601f2041c06301051a263a386888d171d1c34546878e8e1a1a342c7470d0917463a485d08b9b1d242e646238e32188a0cbc093032d09ae033826a8153024405440ab812202aa14fc095053d06660498198833b024c0ce448980d21222243c069090d029604880a489e3025c278448580d21212246c0690919122e034848a8337024c0cd427180ce09c2136c06704d909be033826e82d301940b4416380ca058a0b2c06502c9059e032816682c301940b044ef812e13ba053c091014d22c62b8908c86b71c6c1ad43598e360d621aec71b06b90d5e38d83568547025415144f3812e13ca1d2c74b0749174e3a485d28b9f1d242e743a98e960ea21d3c74b074d0a8604a82a091572334460487f919a21fa417c8cd105d1f3e46687ce91432334450489d91b62362439c8db10e5203e46d880e8fc3236c3f0477d918a1df23ddc8c50f7521ae46992088eef234c3bb485391a621aa428c85310a120ee429883a9053214c414481790a6205a3f4c8530fd11f4e42987d29137227444d488d913a2232440c89d110121de44e88768fcf22743f348a5917222aa43ac8b910e9228e45c88a28f0f23943c3488391ca2292422c84511052176422885c9123224445947f591221fd23f7c8b10fdd1dee46a877a90af235442b47f391aa1fca3a9c8e30ea52376470875291b323643a948c391be1d4a45ec8dd0ea51c1e46187068f0f22f438340198f0e00623c1c78300311e063c080188efb1df400c477b8ef600623bbc7770031477e07f806323bd499e1d181ef060a0f5a918c067246146060958065230149760f3925ca38f01bc8e351bd8e3646f28edc74923b545563969154a24b0274892511f813a447a196c09d0659442e02e910a85bb027416e50c580e24312861c1172185499608d90d68a0b027c28240c581320312060c0990181428603790a084ef01bc13b4507813e141a285c09f0a1509fe037827e84f701bc13d427980de09e213ec06f04f90ae604e82b88563027415842b3813a0aca15ac09d056942ae04e90aa856f027415b50af813a42ba24ac071092905d60368174811b01ac04640bf813202fa05ec0990179030e04c80c282df01b40b7408980d6022284dc09b213506c604d81b0835f026c0d7449980e21262875c44521d5435602990d4a1b7015486d509380de424a3dcc79511aa1ee40a652638d861d6a930c60f089d477e8ef807aa4bf07d48bcc06d22f1497604981250372065a92dc619006d496629b857ca4af2094409c8b91025468e08091a2a4ab07d40b9c06d02e5494e086821a82db01b40fa816ca4a30bfc0828403065d493e1e290a4a3cf1b1c29e5193809e042c86e516b83f2086a24dc0710935210e1e083b8907f464c3ffc89110851fee8f387fe885b0c240f783a322d60f743fd88c5107d10962168757084921c64228870a21b014c88647d591a61f52926c09101f60b0c02280a4a4970bd4087833ca493026c0ff923aa48f01bc0fa837702d949161888338a48707d40794805900a0a8a856c09d2159490603580530111172e2e585c921611ec62b1865c81ab1ec406a523f80a6437a91ec11d0aae03ca91dc11d247315640795189a31202a2907c0f3005605ba3e2c31506791ef645887bc8f5f018c06a80630f5e23143e2920f02c148de2018214a46b217c3c9478580c6025c3c29218a46710e4908518da31a0352918c30322d521b646a886ca45f027418780f28a13027c28447ab80c603543d588d30f2601fc0039206a45b046410d518f81aa463c0b1450d813e1432915c06f062203ca912c1ef01264892914c0df01e20ce2913c36322ed489609583632359488e39490b0a44300ec054521f81be0cf290ec797100d4836080854f241948662a480630872486290dc063243312ac243521781aa1ebc3cb807e8f6b1ed406a521581b6484e0768338a4231a0c279520f86be09da906c29309621dfe031877ea417119431951d382fa474a904c7ab01a9481e8b6826c917f236c45f8706a40b13342c0520380ba054a900c063050600fc03d51ff8f2e206a8fec17d01fe0a1c17e9176a3f7018c02084bd00f947e60f280db01da0f6c200833ca2ef018c8c988910ffe) (ReplayFast.packedGroup 6 0x6ba9cec4690b4d4e6e35888d6a7331c3c31653978b1a167a16ec31b05b94e56088857ea7271fa40e553918d8a1d6a9c7c71b11854e3608880c0a7170d0c4148356a713177c2fc53598d564d629c3c58d0b494e16048809526f14e0605d937d834e07829bdc58d26c711d42d24a9f88de169a54dc8c3114a1a2a547c83522524702541c2ab2201297e306869c949b1f9c46e4a37912a17da508c4510b3d272e308803693431abc345497d842217fa477c0970122293441b8875139623bc52f89538ae21acc29148efa70a2a3c4e5897d0ee628dc52688390fce4d244a991a90ee22a7c38b875511de023c04980970122284446b86b50d52268454d80bb26c62a0c27f92a70a863c5c154846508f2069401b5363a70a2a3c4e58a4d1072223441a91290126025c9bd85d30e0a4e1a508c093012e1d243a587471506284454d84ff034e38924e5c97d0ee22a7c2f28a5f139611d43378a8e939725f42ef8a830b1a293441a88cb22521dc454f85a50b3e050c2d889cb26fa0d62526d381119220849c28a8f149a4d8c2f287130682297c9c3c4750b4a050c1ac89caa70b25f43b8866f153d4e0e0a885a4a6c725f43b98a37270223243f0934912a64d8c541875d11de023c52685e514be163423a85a50e2a05440a78a758c22183c01b4a4d92fa1dcc51b938111921f849a48953119e226c4078771153e4d8c5418a750b6a1d5404880950cf217dc52685690ae2297c2358545223602ec54d89a10d524de29a4c5e726914e064be8771153e29d49bfc7210b6a1cea9b1c97d0eba1d843b88a9f0e2e1d540498097012a1d242ef937b0ba2223446e86b50d621aa44d08a8f1536183438a869f06820aac9b1537d8df61cea9bdc97d0bbe1d243b88a9f0e2e1dcc51b87550126025c2c285d3111e223442387e911ba22549a486b30d6a1ac44a98a5f13422a3c05d847514ea15142da85690bed4de619482cea6ef204c41b53758d8e4dc61e0875aa6cf081c0e4534f90f2205c1685347914a230a4bed34714224d9c4a9897d0ea24d3c049809526e2268487d89cb146e0d149a483a926e746a43ef53718d6a25f29a3c97d269e1d6c1e09346a6df0aac34f536d907222342e8536792fa4d3c3ad83c9268f1ad44d0497da69e024c0488095268e179c4a9875b07920f0c4e589a114220d141d4897d106d4d8e1d48a10a68f4d3c9b38a3726c628449a3875aa6d71d4c37c873aa68f024404a934707821f944d089cb12fb204c168824912f94d8e9b1874b012602549b55367812602549b38a110e96272c38d9368a6d7272c9b4c8d7068a46a41d45367a69e4d961df875aa6c71c6c4e5536185560ed29afd1b526b54d7643a888aa6af0d141d4535584620aca9a7d3570d4e4d3c9aa935b14be1afc3618a9b26b22a3a9adc09701224d329aac6a7012e025443a9355151e1af454d87470d161bcc461535590f2205c3538091012a4d6454d86c126aa26829acc097012a4d029a7d3570d4e025c04888ad114a21dc9a786a70d7e1b0c54d8a8f0e8e1c6446153578d4e025c04880950bca297c36386bf0d86268454d8a8f0c061a2c457881726ab0b44125897ca6a7232c4545351a38a1cea9a7ca5f269b15c4291534b8ed60eda9a4c09301224d129a3c3c3268e179c4a95347812602441e18953268b08340e45343a3b62224465873aa683180c345533f90ea1f9299ec06710ce46648b78863001e09b299dc099021a03ca99cc01f04ad4cde3ac853ca66b10f426490f4a667016c05f533187460f72997c05d04b94cb63d08860a65710e42589235890e48d403f523983f2046c91c5329837e0292993c2ff08060f5a992c04102020a4c25e807ea647184c34e532185fe100c3d987ff07ad4c7e07d8515008e02a279fc041094a121c91a807c9e773cfc3218f3aa63b013c05f531b826e05b298cc6c70a854c5e2eb909aa62b0c4c19c531383e20d8c0b0531181fa011c28d80a8a54f1af4953530f8f2601fa986c4c300fd4676181822d07460d8c8ce530b83ea1054110530989b20232983c20102dd4c1608e8338a4b7186c92d53038b8e17ba980c033026604d424d92ff8c8a192c38a52fd8b1a177297dc61d0e294be61b8837b25eb11242238714a2fb45940eb82e725e9201604a830522f91fd604a8305074620123c1c7f50f054bde8b9826ca5eb4bc410e52f38626103c97152efa5de4bc6211841d0eb54bbe19e833f01e202ec2bf519da33a0a8a976c1f502dd4bae113920125d345cc13552e789a20222972d25705994b8e08e833ca5c306ec10a52df851601ea459c8b325bb00c40a952db88321d6a96cc03b096e146c96bc07d25ab477405352d38d7e1a8a968c11524114b3e00f90dca59b183431652cb8bbe22f2964c31506694b1e18a8338a58b0e8c1ec524380da490a961c11d0af94b0620a8313239d4afe1838862a57b171c0ce52bb840a0ffa95cc3a303de065a95bc3e301e54ad6189820524754ace10292aaa56310cc24252af82de00cc87a52ad8ac6126a955c32121c94aa62b18498a54f183435152a5887a4a8e2b190f4a5430d141d2529f8a36029a94ec4d701154a6e1af83fea53311f401a825ca52f155c87a529586ae208442484048f0343b412e42eb82c61f1c3c042e985d60ba43ad441388261d6a949c43d21e94a4601a847ca51f21ac3da879310d2))) (q (ReplayFast.packedGroup 6 0xd0c94a551d90422124a8dc32b08113cfe2198f3eaa3316342f7551786562772a8ac43308a9544e219950eaa2354442db85bd1485544648685b31229543e3ca885708a95436396873eaa171afc370501b8e56406ca84c7710e7d541e764817f1d113d4e7a28f531cf601b4035950582ee3a227a9c06d1e8a01ac74b4f459ea605f40c18f449ea73d4ca7ec1791efd39ce0388f551ce653f2a81ce8d02ee39faa80c0e701b253fe11083c7043553f6258896ea9f708444b554f98036009c36186c704bd4ea61e493a8a9ef069c0ee54f584222772a79c82106b1532ea659120a9df24341088a1c9e8f05f40c18f46a9db12f480954eba252225aa74c2111451406e88b807100da170ca748393203625bca7594ed29b212c47dd54ed80da01aca6c8e8ca9d7170ca64501ba22e170ca7483930e5603ac06c94eb0b02406aa6ec15d1485406e038806f00d6006c013901b04ba534ca6e8ed51d7218f433e8a4aa9bb01bc036807913be292c1338f9f052605f4819841f29b953ae395890d299253baa74c72b01d60364a7494ed29d608442c0890d29df53bca78c07100de12c41459044a9df01c4037806b1daa3ae431e8677123e534c48d54eb81d6036450e890900f21604038806f00d63b54a758eb8a9db039c06c822101d61604a6e54eb8c7a19dc51a94d3146153a607380d9044201c403588f512de25ac10894c91d3a12c480a54e781d2036419e54e585aa0cd2a71c3e529c30efc2154f4f849209344ce4e7380de01ac7a7828b1ce5537e037806d07ea0d241c854dd80de01ac74e828b1ff9406e037806b29ba406c1458eaca9bb01bc035828505223ae288bc72b222d536e038806d00d63eb4762817d2015536647a896392ea05744b154d7850e0a0c81054d58d8a18d2a69c07100de53463058658a99f22fc51b54cd8bee532e43d8892a99303ac06c8580a98f01bc03683eb070d53167dd84b11d19530e89a872b081e445aa60d0dd004209daa5fc6990d36194a993c1eb264d52f617e9186a9771de4136513fa27e101aa5cc2b9056652de1a494b587820edaa59c1fb02dd52c62da8ba2a95f0c2c1365485809e521294ec055253900be0118029005e00d484b85a2a95b216443754ab8aca1252a54c6130d49529e07780df0441529636b86130ca5528e29894a1887e1412a4fc125037a0662a4ec7330edd526e18080fb10c552662eb9158a92f455c13b5495817a524e1e1875a8f4f0bec3d35491889a1c52a47c02102a5523606c80d7087e017c01b548b8bb2433aa44c30304e1521e09d817482d307c40b4548582160222a41c47b00ba18caa40c5610d2a1134283547f91862294342547d914a222aa3dc883103d4eae1df93aa92ef51ec4bb8249138951ee127824b12bd483e036920ea8f301bc13c802d01e5221644281c8a8ef1aec290527789c249dc272547580a2022aa39c5c3229151c60fb93d0a8df1d640ef81dd00ae030216ec60d254e0b7434e546d89fe150aa35c60b0c5951a635d80a30a4f230c43a8526a8cf17948da88b0a8cb1b343028684a8c70f2436380bb05e511ce2308473006d518602d80c4a8bf1c6ca1f545d9d6a40dc2529038a8b740bc81d86832081516636291d58c164752a2bc72d28ab1dd43a05453917a286e894835692d325a450d52f7a5ee01faa28c7270c0a42c2782d4511e12144478254518a2614547dc544fa7aa17e2a26c77324c5512e35a889c9e933d4c7a481bb1dd551261ac94479052234439d5445878a4e424b4c67b12d1510e1a1814706b151061a183589e23026404d81e09e1744a48de4efb9df63c2c1b18f10a7274e4c3a9543fa1de46f2a1ec6bf0ee61d6aa1dc4e90d0950e627485cca86f050c0f05435a866039407085eea26f1ca489b5433813e026c97e54318132026c0ef542f8d8a43eaa16c03b00f550ae4528836a8532294343532b8a9e4caaa13d3470d0d5096461878d0de1508e3a5889ca81b1d2ca06482d906620b2a10c6b311b9507e2c08540a83b0d1489c51dd807601f48ee88c0a8370c8c378541981c6035c19c4f21837a3c82a0bc317046e09e2a0ad1fb282745d40b054118622500aa07c05b01810b2638d8821113a0b241ae540d8d5e0a6446b91a90749502e11e823f0e2950263ab834f280f1c5411f83baa80b211c44a85f8a80708bc13c540181b615fa9ffc11d0afd4ff603382270eed4fee02b93f9821e0b6406053f783fa0ec40d753f582324fce0fb80f2a7e304649f7c1f901e54fb62b28498a7d70c3c16a93e984620ac29f3c6030c454f969e880f301360eea9f1c717238b471484c53e1865243029efcef703023b729eec6a50d7e14123a1c3950e854f6e08d810d1de94f6601d8513014d1e9e15f80a50f4e47623d2c7db0f4a029a9ebc1ed0256065a9eac89b11b94f4e025814ca7a3027418c80f2a79f442486793cd8d7e1a7a9e5d0c71de549be25d926ea793048c0958edea78f14e42bf53c5827a45629e1c77b0f29463e032918ea43b48748ec53c1845a47629dfc061006d4ef630a93bb8e6a1c529dcc2fb04520af414f53b78aa618e424353b583f604dc0ba53b383fa0ec418c83fea7630ec419653af85ce0cfe08780c0866f0cfc06e8336a75b44a442553ab87be0d241da53a98176078a9d3d3a3274b2f743398ceea74719ec3378bd6a7431dd43ad539f8262) (q (ReplayFast.packedGroup 6 0x37b2790c6a90d661ac46e34f1b9e363c847e554c98ce25322a98c6710cce19e46f755178e6a182c32954f5a9ea542e332867b181d53d660986691b6d53c608a833ca9cf53246d9867b1819532633e8679186552be32f86710cde36da9eacdb30cca36ba9e0c13f29314aae035810b25554c76085931ca73f08c412d52df83fe4e7a8a7c5e3229d4a0e38a922124fb185c01b521d886a1444277511f846e447a5b0c04d096a188422b4b5b8d7e186427e869c96932d2490e8b5b049a2d8290ec24904962daa5a4cb4716aa093c5a443858cae194c1c28174a4030aac17751f7862209e28d1c08d0116037c82ec02321e9413e1a190b0a05b15fc26e500f8c8652ba7ffc0eb01d2542a79ec1bf1e793fee0e880be866b53d419a4ff5a7aa17fa7f6c5d903613f1e1af93b29e3706fc0dc8f1a9f07451c2f74f55881217fc76bc89b109d201e0a185a6897f1c2c3898390866b12fc19a42698086024409181e92a8a03e43d1879f23221df4435826902c115f6294857c866b3b5c0388335093a03ac06c84c30b0241c232dd147218d0cd624e865b1dae0cd4a6488069e7b0b0c0524807900e3cf40bc8f55082253527aacf3d00e201bc26194f1208a418483e82fd020254c279ec07100da413a78fc32908113a0625e953e900f107ca7341d983b21d6a19aced70cb601c4740900b1e7a401c19a8ed905ce54f219ac07100da3e0c091806f1ff6050c7aa803d1e3e03dc19a88070f46029415d92831fea1ee49004807866a01c40368f830246050c7aa803d24650cd60388f1f01ee01b47c1812300de3fec0a18f55007a03a407380d9004a06dc7e381af07423fb480781f106120d8c98992270f920a0c3ff8ff507ae100419a82bb05aa201c7ff4fed804a039c0d783a101d20364038840f27ee3ffc8fb880780de01c47fd822d060603dc8ec88070f2e4b7a79ec65b1dae3a04038814300de3fec1438f5511e93a067408f3d205a3fb2827c4c31f753fb676b865b030601c4037806d0ae641147dd90611fda468a816ced709863cf47408ed70cb601c4037806d20e241147dd812329ce1004207951723a53fb6091818324f93cf67408ed70cb6060c07f80e701b201c4037806d004a006c0db81bf0372551c8228fbb1e7a3fb40f480bd035e0aec1d0905d23420b64816904f2402089c181921ca0bb009407381af074201b40388fbb00de4114830905d23460a1c913879320fa200c9fb93c1209d551e2618ed6a0bb01c401282fd06120c0c82e93f720914a0e00d9282aa8b06fc07c80a6a037010c07c901aaa8718b4a77c70f0b493b5e0358071093a5444a778ed69db73b6c76784b51da93b6e2548eda919b0d8c4665541858602a2a9fc4c320fd54f6a7392db88424b6aa9dc299212954e61e181b0aa6f20a41ae55358e421cea8a6d14d06b1463e080828705fa21ac8c78793000a01eaa99c22d230d46561819194a5d70a0c975553183e2489aa97c6d50edd3b6607480d9067139c676c85151ce154b63608506aa57069c1a483b6a9bf1ccca6f5447a88e470225fc4b1093a03ac06c807100d6160425f55298df60d62a90c8c910425102a8bc36320f93a0624e94c88cb71de4740865a9db7128c769465b8ef215cc32d849d01d6036403585810b8a3b6aa7dc60b0c5d4236049908ca9eb1274a77c7790b8953a643687f8a1030c24913465b8cb615cc24e80eb01b201c425884c5097a53a42c09080a9d303ac06c80710b3a160483f465b8962196aa6cc82106b9196e2b9849d01d6036403894d88caf196c3848656a9b316047b554d581ce036411052359f5605f4804501b837e25aa7e3d01b1f8e06f478f501b837e06e478a4f898f8205827aac07100da3e0c0bc8f549ef713fc34e4e818b7616cc53c4e738d8e02ec2a24a4b887213ba524c9a513a6093c54a4a35919220841ab4a1d849a46f24b7c0e701b208847a9496ba47a029a4b1c78b23811de6073896301b25484110950912d6292c3bc817d02f2170c50e89b71ce616744b78a4906ba2084424829308111de6525896b01ce258c06c82212a12406c51a810300e201bc0368f831ef60a2c2a5863d0ef23e04740826c9f03005c00392349d030c2c1848f890eda3e02525c96b01ce258c06c82212a1201b40358a4b146a3a02525c96b2a425424525815d0b86290a525c96b01ce258c06c82212a125354395806b00e23a6c0378e930c7a03a406c806d1496196432d87110eda0cf41c88e952a2e5362525c5c3149553564b589632a1228d62e194ee92d7039c4b180d92a42088480d807100de01b439584c3146a53a4a6a815d29ea25ac32c865b0e221db41c854d580e201b403584a91d1525ae07380d9044225aca6a94fb098628d2a6ac0e701b2088403c8211146b01c403584a91d3525ae4b5866d14692926121824d04922924a6a8992a9ef0f0ca7b496392c65486a84901b0b865482a93c04100fa549622b952390ae1e52a90c57312193d4e036806b1ea54cb699680a6a9bb1ac4a274963aa123e6c2e189629f371cbc1c9945492c7406c7cd84a9098619f4035807100da258c7454f9b93be01b403594dd0eea03a406c806f0036009c4b795211f3a3a1414982911f363e2c20c833927220972a90c9b700da01ac00d802712de099c525872d29a6292412e824d05163a0aa8fc39521b154263959508a52b) (ReplayFast.packedGroup 6 0x576629485550b3e575e2c7858d0a1957562aa8580aba7037c28655d1a3820d641a18cf6a9b3536439d55cf813e425c2cf85a1087e57360a78036ab9714342aa8544ab93082c7fa5569aad22e12ae3c5bf16352ad61068ab4ab87570cae2c5bb0b7e2c7aae1cdb90b66377aae0c66f0ce236e29c1c477270556fe1e293a0942316c450855bd8262054aaddc7170e3233baadcc335149d56d623495b4ab6f1c5c38d89d2ab6b054c2d255458e425512acec0ed01de567276bced7081128de4238a36ab67064c9ab55b183c256be0a18358ab5b15dc07955ab805256aa8e5d1cb0e754d063559340ab5703ac28655a9889a1432ad3c11b03bd56963a5871b2839568e2b0831b2b395686398865cab3f10fc316559d857200d428653538e3e4d4c89a559b88d651aaaccc1fb026e06c2acbc11b0b0156563059590ab2708340e64a4d949a0732ac8c72d0ca55366a6c88c8ab1f5104ac6d3ad0811224e8988892ab17008c12e558983e610aaac3c02701d20ae2ac2c0ed044144ee9ab913b2379560e1188632ab0303a401b557f88d618caabec6a911b955ee2368544aa43548484c557988f255de12a8632aaeb44a41ac557383e603caab8c4790a892a6e3a38a9aaadf1ac43a949b7866a26da9a3d1350e8e4d1aab6c66f17314d1e3549346aad70c3c19e556984162c3aaacc7192ab1559e10681c6aacb08dc18b82b8aac7133432b555f83e6087aaacc7470d5655629b4c74b26d155663018a9aaaa71ac46f855458b6a4d42aa0c6b10d5233b2a7ec20d1fe951a62f49468900b07bc40247f583de1fd279ec1051e7952ce089808c8f4f03ec3d3549b8122526a998c30526614c062b293008f0b040c3c254998e22554a955c099255548063609200a61704649854045808a5502a32c18329f90b763ac82dca78f04449e3529f81fa4a7a9fac31327e94ca60219328a6b71acc9ad538187864e0296cc0fd25b10a76182829ca81b154447248e38a9e238a46fc30711bd236e0c188daa43b152490e53e783fe3fb29c2c0432a894d3e18a90d2a48b1aac9f351b5826e52ca89ac6a928c9449608a9244918303dc460510f877e443a85fc717217d42ae3b9949894bf1af452f4e2783fe4f02712c1ff262d388e34b91249c1b1dc489a4dfd862e42aa52bc5df0bca295a519c6930a660b844b9c9731466030251cc5090a0e163421f85a49467008401182b301e2141a50ac6431f01266e049809526ad25ce06e80df056600d428348998ace0c6c079488b8ac64cd243cc961133628cc43a88790fd255640498097111617445428a3912ae2264aac89730a1e1c6c3538093012215c42fd88c3040e28548da8dfd28de04447134a39aab2024c04881cb028e248a506c5710bed222e4b986a7281a222a4cdc9611c4a1d244cd89611c4a28e43608a0d2ab225cc28787590eaa025c04880950bb246d47258e0d1c46030caaf810d021e0ec4215499b8d7a1b043538091012a266c53f824f269e28ca8dad55912e61a9c0d3955f26b538964b0871b0d4e46d4711c96114671a9c9ad8972941b1a9c4b98a33141a388c3608e24a67f050c2d24e25a6b621e43f4881726924e144994e23941a28ccaac89730d4e4cfc4ab4a0daab225cc38d86a7141a4d7c50ac6c10126024404a87490e962a1450a81a71c460b846fe4a0d946655644b986a7141a268cab19384941b28cc4b9871b0d4e38949c2935f0d7a1a9c3a4874b1472266c0d38a0c9c4b25cc35395629473024c04b80951c4a1a4c7114a33aab225cc3538a390d821af45199563902a21dc9ad555f90f221d440b955e9467024404a898f2aba28ca99fd35b267e4d22aafc6a72ac2557c3608a14aac31c6c3a588c2aabf1c6c35388c30e96285435e8a0d81220254506898d2abb093c168555b82860d72aacc6a712e61c6c3a3935ea81b21d49ad47418e821cfc32a8653063a0dcc2b193350c622a4e1178276938f1c6c9a349738e361d543538097012202544b986bd0d8a1b0c53189970e8e4d1c34494650d161b2c47787030e621dbc4e38a27a14e0b3a4e3c3cd0652289ca0689c692e725cc38d87550d4e024404a8a5d0d8e1afc4cf8a930e8e5564167832914664d1c3a38093012e025434494650d161b2c477870311ae1cc48d4876f07520f9450655598e8e429a4b9d55b2ab21b1c3398972aab71a9c04a8091049e0b444089129102e1c6c1ab86ff0ea55566339895ca0970d241c449c787ca28024b0c961138e0c9caac49cf8b3e1c2c39f49c792c2412c4e786bd138d412e4b0904b2ab355644c3504baab627548259116aab719ec4b0504b92c2412c33d89d4a9870f943b7549987d65272825c2bb0d4e024404a904b072652644578817059d526633f87550d4e024c04b80950d12519434586cb11de180439694c30ede195410283e507da447c13b91571fae00c4a4c504b8eaa1a9c0488095136a0e54167904b1026213420283cd2939412e4b086a7012e024404a86cb2ab2261c167880d11061a244e7868f0d1a0cdc82555598d8a271e33989c6aaaf0c4413e55558062007c12e5553876e0ef41e09124aaa308bc13d554f8a0a4a9a9a9d3530e7555363888658aa97183435e862ea7bb4f7434f554982fa4202aa3c713071954fe2198488a4a30af492854bb8ac20c6c34c86e09f033e04a5d5489845a52227e5c66f0cca)))) (q (q (ReplayFast.packedGroup 6 0xf0cb4685c5167232048a68c4f1b1e35f43a38cfd8bca44e2627c73b0e461c8467f4973878644b41dc80dd12e608840ef4b3987860f341fb80f306b220844248407040e077c9c6810b09bd2bde1e18af70e561de459c96af2d7e16940a8814f01ca157c2b190f12b9a113a59cc4f507862bdc39595ab0e1e560c10283e50bde1d0c06f85990442078c06080590c612bde57b84f52a512cce1dc83b7013a1c34b5d4af789ea56ac1e185850b22560c1e682050eca0f942f781750eb6037c57b8b0b0e36363c6c390b71af92bde640871b1666050c59c8221068651bc0c98af69667320438d83c30b4e16c462794650732088468081e303260304599804f042233f2b63ca5710f1313e640871b0dfe0d0cb628c4f2d9944e638d913896731c6c1ac882910422124203821115f21d4c3a48747167154a6ad58c810b4a050c2cf85b12a52519638d835928ca20a489486f911a222f4b2d90992d8958e61f28428aa531c6c37f870506865b14a9496cca8cb1c6c1ac94492252596cb6788bc99fb519474b4b3399022be45998b3915b61d1c9f04b338e92235c89891db0ba62ccc2748b2295f317942ef8b2495ef5b14b63889d11ae2124898840704222bdc8ed8af8961733f42da85bf161534160c98d0183ba0784086822099fb320438d963919fa1c8cb65935099fb58e46808cfd19fe3414b69c5712d915b4620296d121460ca464850a3a146476c6df56d186523272b67c7490e8e37aab66cd311a3e42dc69e56cb8e921d1c6c256c989d25ab2627c71b2bc643043908329189d5b1e3a487471a5d4dae468936aad8b17942ef8d18ad871b0c31655cbab96150aad5c3c306920fd4399968d076a0684b0682b32b56502ab60c30f05655afe87085ef28625af60ff96968e871dc43a156bb8ee60f9489683b92b030c6c3b75409834e0f0cb4984fb0eba1d94a04958122595ae61a483f50e66592c1c855838e261c2c1da83b703fe17bc07885672b0659e63aa876eac1b03c42f755ab8b221c4c38583c307ea5a341da81ff2cf1457e1da8e230e2913d61e186c32d7216949c184f50a86074cb0644f58d8656ac27a91c322be1432b5cc6c327315ade2b896b58bca481ab59c4752d6310fc28356af869e184438a49cf8b86273ab56ca372121583e2de960eacfb1aa4b3e56ab8ae6364a640c6a919015aa610c842aad4f161438295aead4b0d041ab56a383260edab50c70b0b2e1cfab0cc3df06925862ae6c70f0c22183cae685a4ad3f09241ab560d8c5a583431a569d84e65a6e32c86552d33159487a569781da0814896569584ae18c2acdc6c32b355a4e3619492ac630a54b1855afab5e1692b48d0ed04ad59ee3978349078659eab47c3c31022212c2028409079a081c1da81e3052a028416754378d8611d4a3542d18e3622f4461912910260d6c16880a1286d5a361a483f5076d5a2e1a483f507695a2612495fead0f1c8caf15685913a5a0e4248408ad030834b3081ccacff15c40518522acfb1ad464e567b876e0ed40d081a32cf3447cb0c5283806e0d3c941567785860d72b3ac20b289d59ce410887c91132224b38c87f224159be21f850a99031acc35a8c80acdb21fc444566b8cde19e46d854958d6a1ac464a44f58b4a027c07880df09ea15542a28057292a02f43ab814f03a643c4a04875f2259591e39095e2ab5711d42d286c32b561c44308844d2c86143409880ef0aaa591c0d85575aaea1be437f9448acd31dcc9b2566780ae02f29c5c24f2715599610581c6acc71f8c3f491290ea61bfc1ad56618e361f8c3f491290ea61bfc1ac55678bce559ab2fc5e50bbe3702b2ec15d1f21596e2ef85e51b85596629885a6acaf1cd4b2ac6170e29594e2ef8de4aca3093c1268bc8ac9f177c2f38ba8ac9b42446ed419180f20642b25d11f0769592623b8544ac8f027c9c18037087e1514b22c1d30b49590e1dd83b706320acab20c5df19c955d638b9574ac7f0d0ca24563d8bbe34aab1dc71726a158e62ef85e51aed58de1278bc2ac6b16c40a194d8ac672084aad54f38e761694464814329e558c61e683b8aa531c5c45e91290b3e16942d881432a52578ab17c71107694cfe89488a106b64cfc311562d8b1a167c8a3843f00be11f2abad5e3117a1becaba533f88a24cfab15c5e716dd58a62f385e5173d589e2f285e7173958960a1914696cf17942f38b66ac471634b10c06100ba1692b0fc71b271558761a4872f0e29586e89495feab07560c159561982de0e42858c5df2161585e1a483bcac0b0c8cb025615864a4a525ddc24f049a2eea134c06704d1560e3089582ac271abc46e5611a252556aa29c71b28a557ee45e91292bf5272e31a862f08f2272ab07c2111fe958363889112ac17090c31745db8bb61c52b04c24f146b28d484c560781420732b02c2070811580e02c80c4ac03093caffc34306ad52462259490aa6f54dc3a955fd877e4e82afdc24f06b931fe3558c7eabf3028c29255f7849e028c168538ba7161d4aafac3bf06920f7c1db4c7f8d5e1ab463f55f3a14e0b42af8c059017d57be1a195e8abdb083491255eba8f61a2aaf4c24306ad579e2aa8506abcb028417b55e38e364d42af0c6b7289d577e222855d0a0d42c61a18587216157760f981f70771576e88083b503fa06c251ac343146951fe3a386030d5651fa9b9d3731335) (q (ReplayFast.packedGroup 6 0x78a1d6c34f075a5afab76c5732c1d50a6461860328515baeb64872b034e1634a1985dd270613ec3bc8b2b2dbd5ba68a096e7a75a0d623e6c8210f995b9685991daadc7476c4469612adc3159c70656df8786590c1dd858d28155b367dd96ccadbb177ca2756db8abe17bab6cc56129221432ad6c5752b595b5ea3e868485e301c417852fd834e4bf2b6acd0d2c0231ca8ddc4e923755b4e2748520ada3069c68256cd8b86547ab64c16d07865b22911c3430b0e488ab64c7710d921d6a444c5871112476ab60d2f509355afe706831b05655af618f9496ac271d1cb0956bb8e424d0a3a0c60b0e815ae633d8be0ad5f0684b4bc5670bdd5a5609d8170acdb0ca4b3654cba99617dab3dc11b044203bc2bf566da84a430436583cd1c19586642491d6ab9b59b4848515b89ce456aad5c329064e2ffa51bc5df146e1732a12c329284955c689885cea8df0844a27541f86562f0a9ddccab26a3016c0f051798ae21bc287ec4730c5942161a095e8a03b447c7e0c3730769329659981a719493eee1fa967a96670f945994fa98abe141a7cfc24918593c9618f82769cbf0d0c89c4e1d84625b0266ac60b0c61328e1e18ca286d30d0c1b44ccf8422102265bc7472d0d160e2c1873a99475a340d081a3194532ae0ee81e1021a0302651d3ab223e1cccb0c4c4f8c164eea37dd36b10520d5c37f86fb26a12ce636180b72ae12bde3618023016e11e4ae549cf864e0b323d3d021203a3c94753803b0f4d25ce0a1820703c5235607096968f9f026404f80d701ca507a3a1cb2b07691c1604d802d2c85189608d915089eb177cae6418b82de0e1a0b6c3c309ea062c233847511aa142c23d846f0e0a1dc43958ca50eb61894a8496a12c3a16c42ce96af0e2a2ce41a8816d15ed13d60c5847508de23542bc84670a161c142e284f50a4642143a18cf319b213a46744743989e19e487e45238ae215cc66044f589ea16ec2d98ce289eb33342da8cc2831713d43b896930786273c2bc8c811af21cac38287430b1a50cc0d385eb0bda167c2d296af0bba5aec8bc85b102861de427395df12e60fdc3b680f32b2a03d413f8ca30bca15c42fb8895112e21cc45387cf1162148c05081df040e4fd46558cb703160574670913519bd062e0c58fbb1f823e7c7d482870aa612941808a14996f2bbc89a8aec995732b489a8caa9947333c6608ae5194633542b9815d09023eea3a1c4f51af21dc44e7969307861c142848ca5229a2bdc3a195aa994b0f9470685670bde0384b5e4af795ee54442bc8c81196e15c472f8ca52a223874b5685f709d2225c43f96b88e871c1427a87712d260f0c4e78d790a122bdca88857919021cac389859128de05c43a185991a0a064c65b8571194a5a5472fccdb19c22b9c65c8cc309d2397cb075695ab9a387665d8cc51c3a2ba2ae6ca3723b532966568ca72d92329265bcccf19822b946518cb70ae638760ae8e1d2c1d56ae0b89409829e1692284c55f0a1113d627a858d2866069c2f585a50bba053c0a894090a0e00d43079694ab0715c4b0744f589ea1c14ae18af72b0656ac38294d52b995ae66708aef195a5aae2c39120ab9b2bdca888c812c75570e8788ce30b6e2bc2ac1ccf319d23364b698ce2aa5318143668686aa231d243a38ce6a9ab1c8c3908ca4a8df0f94ac154658b8a167a9a6c5c50b4d45368a68ae30b6e330a8a6c5bd0b662b9a87ecaf71982330cb698cc49cb301ac03880d901d63962878c5bf0b6a2b9a72cc57f09bd34161e18d01076e07dc0ee4cd18cf219ec5e74c4f8cf2332a57bc5e50bbe3342382caf70e0a23562c681a70bd65acc2ee470595ee11ec233847507861c143b8872b0eb61894a8496a10e2a1674b578351167243c487047059a0a2bdc23a846f190217146bc88d5189e050c72c8b172cb61c12851c3b707720274595507795be16dc6454e59828635e472c965b02863204382d6cf0e361c1489c4e59990255d4585c5e50bbe19e46c948d58b8a15e446a8b0b073235f42b890789af7026c04e83b8989f0f943b985a10e161dbc6278d178ace4382682caf708f6119c23a83c3080234143b8872b2a125a842ce96af1e222ce4a6a8d7a9a0b2bdc23d846f08ce11d41e18401216e320438d85c51af2345ca8895c316561d1c58b965b0ea6235c4288829226239649a683c30b42161468296a32145396659d85b71ba9341620083c3079a341258bc5bf0b6a16ec58b4d179af210041cc85c5078642dc285857919021c6c83b90791cb243f43a988d710a220a48988d172b722cac6bd803102e245349a6c14306b21c1638283432d9945367d98d7908020f0c2d085852d9a45348348d05ada20fe4682514d879a0d8c1da911f207d345e68b95e2a1fb17942ef96aa9a2f1c8c3908d271a2e13a469050b781ae038411094309af70f0c59580370346590a6bcc3c32d1a068c1e1968d2d7206840b74c4f8786078c0ee940f034243f259cc3c31e22078c0ee940f0346036401b4b2b869e0d4401b4af787862bdc2c69433034e17ac2f6859f0b4a17742d88143029e054427394090a0e577c01a80292c860d0438696bb12e60f343b68b392b2a32045958359104a209c452889b189e28362f28a0c989f35e489a8d7a96570d64412882110ea22944248407040e08440ef80a1165617949a64b2b965644d45944b398b62) (ReplayFast.packedGroup 6 0x533414b8c59191632443948587117e21f48908ade852f052438c82d106820d243a38603025a1c4ca6682970d560d441a787110e1a093c99f870511791e9e1e183e516665abc3b74705849e177cb2d8a8d1512375469893830e5200dc23185a50b3e050c2e2835b1676207c0ae882b06d6197c13196ed1bd10a5e6578ce30e5233a42c388bf10fa1c12096c1491102180c355874705a20d2438c812d18b2322c39482972162324214bc1491352269438683410e260f0c0d385dd0bd6533c21b8c83028633f2096c1491102180c355874705a20d241a783410e261c640b683c3049e4cfc45e85df0bca04b46ea965b1a624e0c12f8b3b18d60e64b2e412d85a21c4c35581490682180c127933f11520d241a8834f02da0f0c1d081a70bba17ac46a84e702ea4d043428295052e10dc0a8839904be04b43d38dbf0e52347a3d3c3c3034e0ee43b2875b07ee1c4c2ee94330e1a06dc1d094cf0a6659cc03587a6886f16940f08531147104b63558603267e22a49ac87470e3206dc1ab8825103e228c3c39245086e11442d2859f02a217141cc825f093a3f347c8812d00ca4f5c3ec91990efa4edc020902909a23a9a440c6ab0e8e0b441a4870d0e3205244eb89d3110232fc67494cf19b21794ae1946f15e149f60a19138a447185493e4f95834e0eda7c5c4630b4932e6b5191da98af5a1c62b4ca5992a476a570c721221e064c9a14623849e1c8c1a18357104a20a445188d10c46284439d42d18cde0b42450c719049e22f4380c8a122520d741ab81430e062b842d242d19af20b42276c4510b4d0b46276814911021c040c982d08e03177c3a485c72dd61c643808ca5049e322c2c396cc8e035bac38086032daa377a652c5df0e92171cb758719117a586cb6442d1829213b444085df0e925bac38c83c307760a541688603194a093c62c922319150b46b758c9d05a234f2652c8810bbe1d240a486032dd61c6445e88d72252220c3438ca52bfe3162652c7190ea6205c37282cc9103177c0a4871919e631246578ce32c26161c4408705a2422bc2276c4ed02925bdc6f586031baa2a2464896cf2dd60f0c3828ca5049e443c3b983e5194606849da83b51a620a5488f960d068632e415992e5115208c410c8687167603cc365815d0ede3e2c2b187311f2a190c6f4540787ea1ccca034991842205747bf44ed932213b2652c1492dee33a2276c4ed029232940d396f2994b0f0cb4644ed82925bac27681a719d25b3c6488deb1b0e30b46988dd5194a180c1928cb92d1d13b60a483c3076e13b41e68ce91922361c6168d31194a58524c8cd790292264465296f7834e13b2652cca519d126460a4839f02da09644c881cf034e3fc46c38211167526460a1814907860edc1e684ed19d2361c59d89911a6113b61e183b70b1a1dac27656bb8b6a5aeab7ad1310ba15bce3398c2caddb123c32c52e5852a0ec4215832325ca0d5ab75c6b90d563272b73d68719b9591e38b87470d5e471465496471a4542ce85991db1bb55b961e181dcadc7362c3578747079a43041928c32adbf232cb4756d5ad9e1c64b6686032dca37aab66c8bd11ba22ac44691db1a615b2e2da9686ad9334f462c8d292dc634c2b39c33b021e04640ef564b89ce4d02b1bd571103d4d76b5480f28a434d74290560f8ab217baa67c1a70b1a5b7c2ee938307a553361e181a7166552561ac96730b5d51fe0d09404a80f0d24b25904aa80b5b842f7517b816e078a7ddc395222d32e61a187191156161499f4ca5849a58da168c24f06860b42455c3430e5222aa64ac19303b931ae9da817100620d44b214c658bbe16dca029090989715c47fa4ad595aa22ea620c8491e3d2b86228862295ab214478f4a278c061a1a4c8c3432dd113b6a03964289d71aa4a4a43d389f62caa1d6c329144d05261e18ca50291091e1258aba82935b34b64877129263eec0b68ae115aa0eb438d86a70292091c64a8c8d18ea2b743a385df2dd9091e19482470bbe369c59b85730b7a0844204884f113617f2123c329048e15cc1e987492cd90f4e59b8de30e8e583a123cda716361d241089684829305242ef82470ce231ca123c3290ce22c64b6a82112b19052635388790ce2310438d8c7315ae31e462689910e9208441a188bd113a44e48948849028a05241ab84070812083c12383cd05fe0f4c70686cb28fe13ac276917a9883093c19486711881310e3a48747191d310662087490e8e36aa620c71b117a227489488492bfe10241088af4875b1dc4a49872b0786069cb6f871306820eb42ee83b90a660f340ef81e1040e050cb73840695ab2b8438d96cd0ee25b24a4986a71f7605b41e196eb2d962b546b78d83161e340c2b985df0b7a0d0c7fa9139040e060c0bb814303c6077429c9485034605c47464ad595aa177c3388d6c95ab5b2c38d8c4118d6319c6318ad51896180c2b985bd068631943948587299d310638d824f117a44a41ab83430ce233ea570d6cd0ee2524c3538fbb02da5bac5708c41198e311457596410ae60ca42de82111ea931065708c410bbe19c46624c418e325444b798c43187e30ec56985730b7a08442ff889710fe5aac6204c9f8fa6227a570ccb51976327c57085730bbe16f465c872902ba161ca6685aeade70ca444e86711092333c57156f18e921d1c6f156ef8ce219cc5de56bf8226))) (q (ReplayFast.packedGroup 6 0x5c1604c809f0a855c0e04d809f0bb95c06385870d02815bfe08580c0adfb183c233862c9d0f060c0bb8e86adf71c44384838aadf31f5c3ca56f78c9a1c52b76c7350cb134165958d04adcf17944d24d059a0a00dab72c61104a618bab71c13503c1561606e9584adbf07cc8ac56d5869a4562a82c0370346428a7a2ce270b412f462f28bd0859b0a641664e7b9e8a3a5ca828e7aa8f751ec34356cd88ea1512b56c5df2d595b2e233858f0b49354e2ef85e51aa55b2614a92a0ad5f026c04e83baad473e7c674568f8eae078a7c3c09f1f0d59ce10283b69343181414c89a0acbf0c3c18a869eacbb0a641d253438c1a18bc9a1964780c218b294fc047253d590611882b6ac7b07f48ac533980624ce2382cdd50e0a377a7c3c43f006d3a7e09181629d1f3a7c74781831f0d3a7e0bb81791d3d585618c82b8a6d34da4624429f8d060a7ab09c44b0a094c1e1c693070711578e2c694648f171e2c1ab47a78e261c443d355c5863a09e2ae1c19f03ba07d40a0559fa75a46f2ac1c4fb0a7956061d18abeaae316540d295459f521772682c14f03463412a94c73524d21c52a88c6bb05a5535e2f295829d7b3af475394d72031533e12491bca99b0e34a3ec13b0e294da6659829919e54d0e30686a323c618ba934c34b2685471602d92689d7b471475e5343869a00da972c5590af54ade18f8278a31f019c8c74d799af2340293ec1a50bb9471614682811d6942ce84b8037029e1682858c0bb0a81426638d93689d7b40c4a6b8ebca0530d4c9104fcd8e5e386a71ec133026a1c5270dc34d0711335e66b903105163af26bcc1f903b9349e11687f499db02bc0ef4ce7873e062a670c3cf2529335e14482931d69328e1e4860d0d820aac34f8ca3034e1db41dc4ca38c1a1b04155869f0d461584651959f0a0932e62b985711b2532b665f832b17b9328e63f860d0d820aac351809f0d3e0f2405d957928c613f417a831504a60cf406c8119006e068c0ef4c878ed21c5263fc6c121f531ae1f092b698af0c543b74c478ac6138a621c52b0eb52bbe127870110220b32570cd6b19f6057458443d38e264e0c0d383d295b3069c2ee4aa38e16167a544c58f08c6167a540cdcd09d237a253ecb3b0bc22cb24e6cc9b049e33c21e9c71328660f4c2ee499d8a7607823d3c44f16551a1630186848e0b13a46df42d1aae2235a0b6c3c307f206841db414987ee56041da412d825a05240b682d11be222fc3d385df0e0a378a45fc5b51bb11e9e0b6812d05a237640b68149025a0b446f8872119da1c14b7884eb2bc51c160b68149025a0b446f88ced139a5bda168c70505a21c3445f42d18e0a04b4b7b816d133a177c1688ca31a550b46168899d025a05b438296f70e46177c2758dd10b6a1cec46488a7025a05b41e183e50f4e0ed439882952a5237824cec705194605b438284eb2dee0b4409689d10e8e267457096e71a4527462da8924933b1d1c64686af1a565a1c67249258b7e2cc2382c2d1025a05b438284eb124a0d241a08713133a5904b2f963d0bbe4e0c3918a8114fa374459585b508c653ca4cec747133a269446a8d22933b31144ce8cdc924b35e40b684eb124923561a188d52d0d24960b6812d124a1c14168874713a232346298c870bbe5b2a4e8c92505a205b4096870513a258f42ef87230686360c6e885b50652512484c81432dbd2746168816d025a1c5c3a3889d1192269469190bf1661269638b9544933b16d4b23492585a204b40b6867b17ad22862da8cdc8e0b0b443a3812d02da0f0c2c681a72dee50ccb4685dd06821c342f5843702861c141ac882911a2228489c85e5124a533c59390bf1a35249648d90bf13d12286a19812d02da1abc63f899d299d1c161e181a72d1a05241cc96f705a204b40b68c4521e21c14b2385e519a50b460b6812d0292325c677871b0d5e1d1c1e182d11666064c0d38de52ca642ca168c16d025a05246ed88a10e2605b40968149192e33bc357874705a2594c1a09139028616842d8871b11ae44c46f291db289e064c10396e4914304b40a4816d0e8e325c35782d12ca6379467783c3114124860a18e5e91431d1c38d86af11ae44c4b718cb91bb50b460b6812d029233bc54a8a99078616340d396f70bba0d0438685eb086e533c0a18cfd1b9104b61688351069e1c4c0a4812d114216c42d0859f02a22694ae285bf08be24844928b2a934b2a9c5518b45006e16f422f8db8914304b41688349134a22844e689d10bbe34bcb048c8e93a30b4409689a5114227341a4834102da13ac38c936b10520d5c1278c4318ad27361a483410e260f0c0d385dd0abe10dc0a194490e421c8c69348a1934a04b40a48c9d05a25bac38989cd2d9e37ac2ef88a0939b04b40a48c9d049e2a8cb758aa705a20d241a7870d0e2605b41e181a70bba533c59985eb086e373c0a885e50732097c71e88a0934b04b41688c470d7205246798349195a0d443868719134a544467385df2389269667989cd13a232b41e181a7299e2ccc2f68ce119ae05d42f291c515de0e644c2c15d1c3523562d8927d0b4122fea6687a78ee61e9a440c5b50b7e2b62096c66f025921f61a091388e0b0f0c0d38351069217b40ba94330e1a533c07488fd130a26ac4d989bf2ce605741948fa6852f1a14a3e85d0825b180c3a382d106920d0438c8149025a) (q (ReplayFast.packedGroup 6 0x1c4c19a891112ce27ea488d4df127256dc48895b912fe24c49cb49118b6e244249cc8fd124e27b448245338ef2039c07585ef0b62171429988fd1202249ca6f87212a6a241447a88c9068a27a4410835708de093448d45338ef216c43b985331356274ca6f8935a13a26bc46488cf1136454c49a83c70eb61a9c3a595b7113a17944dd86c3274d14ce07380eb0bde1de42c685c50b621dcc014853312ce27644f883e526ca42743b788cf1136454c4c98939025a1a3456c496780de01b4a6f83eb142e0e444b3909d0682232441095af08de19d4505453381ce03ac2f787790b1a17143b989ff21560fac299897f0e9656dc012801b126216940a1815323820f1c894875b0d4e22f42f28a652e5e3ffa498c74b08d211bc5328a950bca093435b943e8a670fac85583450ee6427439095b513d2232423788212e5e46f44bb8533078e1d6cb9a893093ff1de42e285b113e2427439089e9119e11a444d898a93df1c84a2349ed8b6a24463909625288d243648689e90bca11a4488490d8e960cd448689270e4226944f4846908de244435b891a93d316c4a2389e182864e1a4e4c28d08664c3a4d0c61326dd26261af839a92df1acca33495b834e1c4c1db40298e5600a4816802914f21c762db8926805300a438e895b0ef22624399896e93231c340d383c3269525be4f880e701b201b44b749898e3a1de453c496f924e08841cc899092b71cac51d49518bca2272109c8d110a2233c44d82130bfa0424204494d8246162c2d7491f879a339a38ec7370052247c39983990e3a25bc48a471d923e1ccc38e8143137e58fc4f2491f8e66251438e873700521cec467889b118e20ac1cc80d901ce088438680710e62253447e8909123e2404b8483430ece1dac478944902865b4448283cf06ce41ac3219064929b1c7439b873b118e21ec41588c910420cd41cc870d00da01ac012801b29b63d4c0a18153129a47043b3876b12a227644aac1a707860eda4a8c34302ba44841ad8fb506d63a242c482830aa6089c8c6494d80da26cc4c889aa928b039c07585ee927b1a6428349319e9e256a496c8332e6514ce4a6824d125900a64e48a4901d6039c3b9902d0bde1dac29980292e621c34887871d0e621ccc39d88cf1136232445388210e2e1c2c06c801b128a177427384ff21f602f449885e70bf224f444e895113de1abc4c449519df6510249ec74b0e8e284a498c93d12a225544d08930928b1cec467889b01b2006c05f89e90bee17e48d8834328923bec2b8894480531d643b9876b0e3a29244e487310e6640b439d88cf1136039c07585ef0a6627844f485f9040e10ac01486c11db127a62f385e5128900a63ac870d0e1603ac07480e70052009401385070bba06bc1da82b305b610ac10385f90bca283a4f0c7590e3a1c3438580e901ce009401386bf0d8e0acc1da81af0bba139c29789e1068653ca4f0c9ed26a627ba299c71d0e621ccc39d88cf11361dcc1e3875b0a6627b450689e10d86197c4f449938d8e262e50689e08a670f1c3b9875b0ece1c74398873b119e226c46488210e121c3438585330bba2b640c9899313161b1c50689fe93171a9c38b80e9004e0ac44c586a52c12284c50587470d8622744cac5e513fd264e353883310421c5c384870b0e9647049ab889d02860a542f286a5141e264c53082991329264e19a86c31326582414c8a909327264c23485a4941f1cdc36386c5220914ce1e380eb01b200a400d84e70bb2443c50791c102860784299952d0181283e507935314261b0435e898b2c12282ab9bc19523b53bee037806d037206fc77d573581d603a436086e0a05b1cc42da8a73066a290c38580eb01b201c403585b1229240b4330c335148611bc3308a6eae670d141d355b58b7e5c3aa7cc5e50d6e26928d8c57113c127265248731139219ac4af506781fe08548d8807c94931cac5278a48953b03ac06c807100d645242bf84e2949f1ccc1cd4a49866a293c53c870b00da009400d87330ee627c454e95b5078e249c3ad815d29f21b1c3618a491f212a7639989f10e622a7407580d900e201bc0368a650afe15c4838903d1f620d8c32190670ed241eab98c0e7004a4d943ad83c7035d4ff61cd8f52a61f00fc9fe930ea7874f0c03f4367868e0f3c1b3572f80e201bc036972d8e6a5bb43888390a6c30f049b0572b8b865422b94d36f055658ba9b7c6c126dd5c9e32792b69e7b010c79e533183de4cc2b91c1772e4558e63b99638ae4b02ec98c46858d561a12513c6ab144d55e63639578ab471a64ad151c38d86470a955c205255548061e09200808b03ec022546d8d7e51b2994c0f926514d6e2f2935aadcb1b14b7255bb8e3656ea827c71b209d51463a39450a4671d242e5417b82f648ca8fcc30d23f1537638c94dca31701948c5532183d64c82977c11125dd1d063968740a31b190c8c6900eae4707a474f5677896e010403e558d858e59da164d58d23810b1e3a682c705925a0ab3bc89d117a2124894967708110cce199833101e55c862f088bcae3f0f94215833316655c7630a90f4ae37014404457198e621b7c3b751b9823646e2b8bc2a507715c568a79713a2564702b88c3452e1f051ca24570d862a4fc2b85c3ef07da03cab1cc3bf2c715c2610685e70bf13d9e35486b31b9d3b267b38ec902f23ecab83c0550115) (ReplayFast.packedGroup 6 0x14ec362940ea33b1d640ef4027806a00b4013802107861d0a8c6c22f265d290e51d828d148544b63378baaa13b4ad47065095837e010c07c80a50d764e12835c43509e252b422b5069809e5bfa832c05f0b3d40b62c394388bb7176c1dd4fff8d820aac1dc83b50e2204f49f386a29d5f01748858153035a0eda747cfff1d1e3aba814c6c30c693ffe0df8eae9f8b0c241374f9989f6113a50ac55314293d662d497228f8b107c3e24f53808210d428a95251e9f03dc03f4f4b8ace1b827a1c31b05713c3e84a83cf237d3bee01180889db33bdc7a581bb1eb13b267778ee51de2154c113843309424632757cf1d03723c3a747c1bd1f8939666298e591866197c61b4e8798662f741278bc89cf309241258cee98a719ec3378665185d30ee61d8ca90492314a61dc24d049630ea72cc6730cd237ba51dc03f1475339e1498082983700fc03e4bbfaa0e06240be8fb28a672efc0c48532977f3abc0bf8e82970f09f413c837922ad2d8601d80a4956704ac0b14a9d9c7a054a54ad0ed265d2a4632c96bd0ca529e6095819894e70f1c0ef4a6fa8160ac2535c55f294129960f4817d20cd29862e381b094a70afc17d832e9493502c1964a43a3fe0cba51dc28d00f528c63ad8535258528a621c854f090d289601d807c942f1ad43588c7494271554b584a0f8ce22d02505c0a315bd27c600f89f0940b0d1c1d349ff83fe06ba4fdc20302e50cd619a8e871cf127d604a80931e1927c6019847c93db3bb476e8edf1dca467477349e9806a00cc81449e5812a0bec15e916893bf21743d449dd822e4c224ecc05304ba095c4e9c6c50c5927265598211170d27163388b94937f08dc18b827693772a4c02980dd21b926de08a91cc9367044c11049af803e02224d5c55d088a126a4ccd33d090e00460088017230d147628e82d2932b259c2ee8631132710fc7d441578d7a055a4c5c4ff0bb9262618f827c92ff320c33d8bbe92ef018412f49758bce513a4b3c70f0bba11347d4495f8abe14124a2c6bf274124e684b859e92630fa4212492d80c23e1a493c52d2729247ea8485b1289d246e38c9428922b1d2cae449118d521acc60d490d87860ee404e94930d7e1b1c8964909855a0a94096490583e606ba480c063242d23f68ab827a91eb00f409281b901fe0664b7c807c91e314445b048ed888a44249e78613093512162a78439090923ae26392a48ef304940f381988e3b12ec28a92d6847f0ad4158823f0d391a3609b93e68cc300f49374623882e10343ad44378866128422a4335830605f47a141578c1a1a7a075c571227900a649688488037055c48a80e701b201bc0358623003628a411082111d2e3fe414589748037188c0ab89150ef229e42df89bf005203ac07380d900da01ac3b9801b298e3b247a989e52a02086c3ad86a7066a28141f285ef0ede16340d38ad90d1a10da19ac723122a16fc19a8a430e965a1c2ef85e514d6294c23489e88c47055c3bc8a7900521c7400d86230cc21de41cd462387d60e6a00dc77302ae24543bc8a790b7e26fc01480250036050c0a983c70eb6188c1f283eb140a279439194468c471a9c0a180eb01ce1dbc2f7858d0c463ffc52985e52ae9188e3538335148601c4037972f0cb2534c54e89e50c0229bc2ce86231cb21b1c4cc471d8ef20e7a330c06f00da0e44b97871314e619842d2453382fa3e62109c5b12a11055e10995090e3a23ac476815702ba249c38e85330686084c394835f01d6039c06c822107322424806820d0bde51244788939028653da476c1570e3a23ac0ae821300de251449c83e5131240fc1b190688e3b16d438e48eb8426055c1af806d07363eca299c21302ae0d7c03688fd0b6e05747d995090735084e3bc85b102ae1ca42e2821311fa249c1a1953511922084aff85332892050c07580e72a321692299c46f1236093447a421382ae0d7c0ae82130a65162e080807e8a6701bc036806b073614cc4af421382ae084c0ae835f00de01b4035839b12fe14ce744828b1f39084e0ab834302ba17142d8872906be0cd484e88c9118e233c410882b10f61f4444d836b2242162c2c496a70b3a11a4299818f0bf217f408185e5146a23b41094533840e4ff2109c283261d055e19a80eb01ce0364037806d00d617bc3bc8533044224442d88901120a26ac475839913ba27c47a994db0422427439081430b3a3dfc74b8ff90426472ca6c900902ae2722482c90101ce03ac2f787790a66036411089110b1a1714a6f8905136628ec4fa87210e9627a4234846f144a53e4518490581ce01bc0128211120a274c84e88d110a2247c2034905842216c4adb80e700de00944828a170e960d1448685a50286247cb74490d88d211bc5328a950bca5782482d09d11a2214448f91409203039c07585ef0ef214cc06c82211222171447e8901124e537c390890d12092446488890129be24e2488c06d00d616dc74793970b1a2444a6f8931136e274c4d7914908de1d2c4dd94f9138924c62db89311476285cadc8211238245244138a65113624d62f285f8926316dc19a909d13de233c44d89f513f608448a489950bf124461cc89dd04224032299c77901ce03ac2f783350a6624444ef890113e216dc84e88cf113616348a4898a92231dcc3bc94df127216dc488893513a52446a6f8939005201bc03683eb0722))))) (q (q (q (ReplayFast.packedGroup 6 0x6babd7c1eb05fe21aabd6c095060a218abd5c0cb01a2152c2a4854d1de23bcc77c809f135647fc4f68ee8a18b4bd486257a9888a43129dfd221277d5e9e77583771db95e9624393b70c6e18f477c8ee5256e5e8e01090dcaf431b9cbcfc76d1df15e768da8edeaf2f4c0c90e57858dce3ba298dc291007e4caa4dbc237045e0bb477a854b00d20aecbc28ee1020e26dc1e282f50eaa078c98d9795881e3baabafc1751db94c6e11b8ee7012a08e411280311dda0ed4214931b060a06bc3d6975f1dbd44962a68ef8936f08dc11789b705d91fc6016822f1dc65e5c11b8021011208ec26586312e825e649158eef009a133c01a97951dce089489282bb04a21fc4401979d03ee07cc776829d1dbd5e7677a8ef72f3717d47705125845e08dc0108ee32f2e022411d84cb0c625d0489297999dce3b8c77482ed057a5e62bcbc23b046e3b9c12180df022a3ba417682bd2f2e132c31897412f330a3c5e25797806a43d2bcac4d12f2743d406f8088af23107c775578f8dce3be2bc6d7852f171bbc774578985220a3c73197851dd15e1e081807eaf0b3bacbc1831502264342bc1c6e31df15e06089847f0ad216c4bc084db01195e0602a90deaeff12ac253849f1cc63bdc86d8eeea63707ac0f881ef1dc23b7476f837726355df61bb8eeaaef7157caeb577986e63baabbbc439086a3bc4777977589965d52a72c0df06325392a99c0952a655dce77393b31dbd5dc6084830b050e12ac50a576f9dde284e2948a12aed71764884575d8c7645ccbae52f79dea18dc17e9173286a01cc19187ab0a9615347788ef900e227b4770811f25663bb44668edd04065dac87551738006003c97b49ed8c6e07e42b180710c9e3b9417e8289286a1b7c91c80f31dea044c73184c31f8a3bcc4f690ea9f8b025c2a487aa93db3bd40898e630986193c77282890c6e07e43b68eed2ed63b744f683631dde3f148b99324aed7123ca1a82890c8a18dc038976b06be3f148bf879300fe00e40b7813b2a5127b621e864f1dca01c4a1a91ff1dd20a24bb78fa9291619fc34c876d13d95dbe038943523fe3ba4294976d8dde3bd2bb5c175290e04e497f52279dba4f7c9135769a82e3b9abb3c1e502e548d6142910d1dc546bea1a86e30dca3bd4774831311a540361e480af03c53d263a392349d1f3a3c7a44fefa01a3a5c0c08f7e9f1f03fc8d74f0187823fba77ecefd05820af47804efd9dfa0afc7c757658e9644e291ac7490e963572761d2351d853db6bb28f6d0a2a3bd2bb2c51b0a223bcabb1c3a305455d862b297270c9e00d424d416783d216a40b3575fa33e0a728eec0f723b95d76185828b0f555d6e2b2849a9eab179c7aa5759aeb20a2c1428ea6aeb340641488eb49fdf44040fe83b4969727747504ac196962b02749ce931fde0a2c7484e9385220a147495201848648025a5c21104162d2a560cac1041a2aa2babc11b08363ace0fc82209d4b04f40d74ea19d66405c7508eb3202e3a92b8dc1172e352f365e68bbb18013ace1478291050a3aca750c2891d4157de35b95f69daf084476b85f8aeab01540445753822a02328a7c20d229d5d463a389a4989717946254f1b813e027404d83bd0e26177276ccf1b1db15d3e04c809b14e55d360a3957494b317942ef8a58ae970e7c1c556d789d21ab4b6b85cc9ebf0b0415f8f5ead5f0efcb5754a9813e0274a5457498e1a1c4432957478d621aa454c96ff154d4f8635a93e0ae8b0a6478755ed8bce57b2740c4b11d013d3610481471e99405e14582930522405a2e7c5870b9d5a162f3874b041a5a123e7c6c30f9e11acb82574386925aba735c09d01360d248804e699cd25d0c73282bd1cd55d0e15f82c11d4953f62f394fcaa9b1c34aa657419dc618847774ebb813a026c7514843813a026c4214ea3877e0ee2734ce691d460b0c75d53cf8e62184c9e749cb8d86272ab9fc5c327395cf601a803306a5531e30594c6a9df11d4a7791c2acab1cc4b2a558785ea0bdcac3922eae7700cc2c9973993fe1772b24c0b307821b1c17a82f7054e0474b248036a6bb0f249ae573587825cc41538742ae6300dc0d690a2ae47118c27d9318ae1b183401982ab06a24dbc95391010ac206b428256ff813a027c95355778d8a11ecabb56f985560f0490082f5021e02fab68c61104a6470ab39c6c508ea02ecb3996fd2b955a9e1d98714ace711d473980bb07821b140d381df03f243ec8d3563f8e8e1aa4b1d56098bce2272af0c4f90a795726886842eab7315c45964ceb8cde199467555b78bb243820b2c12302c94d76199935cab5f0aac9d555358f2601eaa96c537266554960f88e9eaa33040cb3b55078d621acc6de550195e2093c5a054f98222042c2714437809610daa7bc73507210a5e35684e90bc20a5aa79c34529bf0a641d454db8c261a7a12dc2ab055e096a8afc3b31c4a457aa6cc61329a71b5434f54cd8e964302a63c9bf0cb952b618e9496a8cf38f401b543f87120e3410094cd02dd50e61f28426a8534b7c2ee53538e2a19748ab9352a7fb0a9c88053cf8daa194a9cac6cb21554a460109290a6a70c741be8276a6970c741b99496a65f1b0c23a862ca61f1b148b05309873e4b5e36a90aaa5871b14317526f8226086a3a0c7710e82383290bc4750b3d47fe2b3970ca39b07fcb3951bf8e621b5432a51b183b2) (q (ReplayFast.packedGroup 6 0x794bf4807b001a504abf4c49300c643440f280ff01ce48448c28edf061a07f477655d79cc6575cbf457ed81de036c268905da0ba0222bf5cf6d2f9d530606d80ed298143468688edd01b603b4bf58e6321ba0084bbe8276afd7434476e80ed1dd65d741bb8a92a1a35fb4bf58e6321a25fc60be97ef83f23b82bf6c0db01da09dc010822f21ba5d7473157ebafd609cc0aa8f6d1dd20a3c771805304ba182c4ec90c92ed95fae06d80ed2f4609e2bc6c3391dd1434673180db01da0a441498ee31dd63ba4549837706e63b7406490d11dc15c9e076827901b65c9cbc697e9840608140fc8edd01923b82bc6d0dd253a014c66a974115955c9eb938ef101da09e477b84ad04ee0d7c31b80db040a080c0fc8edd1dc203242d4816721ba1f2c02a88692a7e3bbaac0d5812ec7081477655819cc608bcbae82371dce08e41e697631dc207cc76f83bd2b015d8e1e6820301923b72baec2911dc5575e77b93df031207d4770477f888e1692249c77f1dc207d49ef84931dd51dfe0c48eeb1dee124e9e580ed09263b943bf8edd282b0ddcbc653cb8aa615342a88ef11dea3bcc8fcc4cd21d5124e31d828b061607948fc8edd03ea3b8407f975d093a12c425e84c31de23bbc2498ef4a3f30c2c0f2817d1dc207cc0fb8edf1dda024c1b1826f22061ff4080884123f23ba23bfc17d1dc23bac06d80ed0dca434477440e7840a0d7c07682770042036c86e80c881c30794186855303fe3b7c9e480932315032673180ff03ca03b407380e101923be4bf495d705223b8c775822f152650443bf837906de0d7c31b86471de21c5425881ff1dbe4f248cb94150f961f1c77788690f324efc03e8595001223142438ef50a9e4f2aaebd7e901923be473180ff1dda03bc07697eb06be221c771803f131209dc4df807b0c6e193432782251dce1e4c8ab8ef1060a200c9958ef32bae07fc33f97631dbd5fae73180ff2fd63b8c01f92112fcd5fae0648ef91cc603fc3bf8ef10962020c3c981ff0f82465c76f57e981923be47318eed03ca03b477482ff14860d7c1ed4a439cc60a4c776840305fe03fc5498ee3007e290c15d82bd1dce08dc850909305663bc431b869926563bca064ce6301fe0324bf3c1ff1dbd4226844883f937e025477343db81fe100c149883f07b51dfe076864f280508ee16a8338819303240f28e63012608ec77886390aa612c43bf97e9052208bc771423b8126032407786cb1cc65f9c01a823b045e08dc771849b0522194484491570aa25f7477957e7825603240768e632fd215342a88ef51de65f9c22281e501de03b47318a9306be505477784c721e95fa6095809303ca03b43d740c981de036c07680e71cc60324183830d06023b9c7768ee9046e51c410081fd1dc23b7476f817d2fc65f9e771803f05224844bf2c35f04ed5f8e44383f327d55f86038943501e60c4cbe757df82062402beec5d527ba575abedd0dd1cc55f5e327975a98370c1c77c82fb1dd21fcc60d531ba63618dc4c457d1840205d298dc0c92fa23ba4443931b1dc55f4617d90f2af8308dc4df977d1ed95e9617f830d1dd23be408e855b245543ce4df8ee69edb0454188827921ba1cd476e90df1dc20e04011803900a60154ba08eeb06e63bb48798eef1dea12d486f8ee1020e019408a808d2f821344778854b08665e94430919910ae5eb422b8ee70a1e3db4a5f8fa8af833bd4be084daa1e70154777863721be3b8408a835f13ba3bdc25c817f011a133c77885a902ce43cca9f578d84ee00c40b857898232490abc0c549086a13c2923c31f0aca1b8286fd7892fa23bc4945978d1dee5e0477a90c91dd648fc86f97410042007c9238edd0b525f5c13c92b706225f66be78ef8afaf33546105789a51650d4035923f1dc60a3cbc48ee91dea0c4491c57d1a51601ac08981f9286a158c079831f2fa23be277dc4cf1df6432abeac5572fa71b8c77a57d1a4565f3e3728ee8af9b0d8c918880110d216a4a9f528b9dca044c9458ef90dca3ba4886808d21ba3b8c02a82852f1a3bdc3718ec92f23133c77a528b9dca044cbc88ee925163bc404684cf2ed94a2e144978d1dee5e0477a90c91dde10cc256863d05fa044c86e923f00723b8cba0822725155e364ee978d1de95e4618a81132f220cf2be5c49d097a125421e8eee91e310d447857c986223ba418f97c78dca3be2be2c3111dd20c7cbc757bf874606721c0c1e903d63b741c08eec8fe7037c06d80dd01ae1fcc73181172f6e5e2c77a47f38452090c3278ef10c6e03d406f803f09620a4403f932b0f261e5477988032f7e1fcc77482bd2772094433f97410dde10fc77a85290a0d5efe08e8ef52f7e152c2a68ef10c9e3be2bdfc1191dc203d404a97c5060a5efaa3ec13928f95f16031908910d63b740f381eb1dbe3bb41c093b4af83193cbc14c1b823a3bd4be280f5022a398c08e8ef502323b84be08ee501ba306c77897c704f1306e08c8ee1022a398c0be81e9012a018c08e8ef501ea12ac60d87930f2e21acbd697bf860e5efabe3c03501be126abe2c5490a965f0e77989ab1de15f0604a817d03d20c0c141908921021534bdfd79f1dd95ef60be975eaf77127407a8ef527b6045c2668ee11cc63bdc0c48ce6a3073bac8c18ee2af73045c77a81152f155ede035811501e55ed677397b385aa0cdabd8c3a1036e) (ReplayFast.packedGroup 6 0x324144828b1dd25edc7314365abae1a5cbb44361aec61f6c12d94b9026e3b7c0f783cd23063b9409d8139024200cc018979b06c23bccbd195d721d23b9c2e397be86c300cc12d94b9026e3b7c04987f303de460c7728067027204ecbcd87b310165d8c42087db079a04840188df91a4e575c7738767045a0e8c998829d0e2a1fd40ce836506c2180435792329a4f019c33f87670e2a1a5c69357a380ce19fc34c8d279a4e3b9abced75b1de15e6ebad8ef12f36153c779576384b652e409b8edf03de460c7728067012604ec09c87f301aa5d8c2a585491de23bcc97f89aaaec700cc09c813b04b61e6409b8edf03de024c3f991831dca019ca5c80d500560094064854701e61ff41e680311dea48ec08b8ee91cc60a1cbb18ef10a9e3bccbcd8637232a3b9c34c95d6af371b84bbec6952ed31d9c38a5763a5fe5eeca5554b9804a00ac06480f501c203cc2ad8ef484b7009401580c904b6202607a80e101e60dee2ac8ef484b73be4404972700664ab47788eeb13f6460c772864300ce04dc76f80930fe607bc3d9916f079a04ec09c801f00620d7c1bd948904e2440c38a8ee7044e0a24a5c8ee31dd2183412d93eaae4f154c2a897c290131cc477c81371dbe07bc1e691831dca019c049813b02721fcc090803300621c5430995d71dce08b41d1880905461a0c77996f701aa1f6c0ce85c721d15bde0198025005603242a3854d0aa6141c77a8ef12b5a4a5a404c0930fe60484404919f0fb61eb40ce85530aa2171c77891091de5575e15c94b50565460ebbe91828ca319243288714a79303240b952b19dea4f6c08e81171dc23ba4731817d0962339a3f9d3c91df21fcc36a92b105f255260188278a7934ac417c803104ee0c349e48eecaa7f00ccbeb53c9aef24ac28c1c03104ed1fce95882f9006209dc95887f31df20c34ac047f38ace4ac417c8025005600c406480f327920ae477383051dda09e43f99182a79300ac17c8025256200cc00f803116564f24a60c279282b191cb7b53c9806600ac012801f16564ac409f876d269f52d488f83bca5633b941848eed06165e7a945c5671df149ee0b78edc87b715342a985511dea3bc4779809f11a5055677081e906be035c77480c900e605f408f8eeb06e63bb4bd283da802b07c43cb806501c25eb4773879310be0554006801510d60c2417f8ee51dd249ec73194170c6e193c4628ef0a4f708dc7b689bea0bb07c403280e102fa432c93d87930f2e217c3e08161001a005482e8ef92ec23bc42a588c52f5a18dcbb4527b81c24346261807ca19707c403280e100060024002803f02c23b8c3e59191282221a431b88c51de2193c77c905d8a9a0c3443149999dda23860f88edd03de5e723e2c0c902dd162e143858a892715940648315286a5eda244c0ff031201f214fc307053d059e06482f906025edc77440c9a982398c064849d09123bc407780db20b903260b38ef501c2032477284930f8a398a249c1671dea124c2a48ef309123bc44708ef709a243aa470c1671dea07e4bcd4493aec6059c77a80e111c2530473184931dc2575c0648ee500ce059c77a80e113320794184886323661224778836304e2004cbf6918b177305fc77b499981265f9a249c1671dea038447080c91dca079494581f503e607dc7318edd1dbe4f24776809306120d8c3d5918b050e3bac2498ee9269e3be2070c103020e0382470c63709123bc40b38ef5282a398c86f8ee111c213442fa8ef691c3122477880ef0931200624f92b08913575c0b38ef50a960324772806703ca122477b81f91dc2041c10281ff1dda3b7c9e4830906c6024c431918b233205f47319549093a135c93d8eee8913059c77a854b01923b942d484891dc24a2c0f981f71cc63b7c776810311c112260b385f51de9059e0648ee52982398c2448ee9246a530473190df1dc2434477b89990f96200476e81671de2133cb93416782fe03247728167040a2ee2400c4891dd25304731880101923b9406d8201221a3bb477190dd0612089c01190cb04d943462448ee92982398c26c9752900320044ccc8692e4e530473180c91dca127426c84cf09aa3bdc7788eef0c7a54fc2d495d68913530473190df1dc2032477281e505120bf40829727093a136426784d51dee3bc4777863d08662664868880110d2080c24485a91db9432e31b863d21963bc2b93d4c12a92398aaebc2031db9552606d808ca983505407f97eea82b032477287c585161f1295ed40b05711f160648ee503ca080c10281f91dba1f1477650d181a60324772863d04de080c1028edd17730d8c77647f1857214341d092bc8f8b552477040e7820a0404070cee121be398a064c0c901da505477540c9819253040738ef117721f1407040e7a982039c77c90d101de1fc4bf540e1a9820d7c86f8ee101ce3be476e8bb91eda3ba408280e12b035de47764bb981b65e8a064cedd2fde0324aeb40e79dba434407680e704ee5c9c3e297f11cc51f1676e90df1eda3b84774817f1dee2774bb640e781b6008486e80e71cc63b740be958081cf08bc11b8ee70472434406d8ee103e607dc76f83bd1dda3bac1d187c51dce3b8c77482ed057a2ee2064ce6302fa039c77c876d0191039e731817d01fe07949e580e72fd2000c002803f23163b8c180830701923ba4bf18ee6afd305f486880e701fe))) (q (ReplayFast.packedGroup 6 0x46e491d827f01e6045c0aa8e62853b00c414e831d07af5de413b419780ce3b7404981ed02421fcc03287b30ffe1eb43eb932107ae065c7708401036e08721b0c0671dba024c0f681210fe601943d987ff0f5a1f5c95c83a324ce06dc9908401043a3b8214eceed0326031c77880671dba009401580c906c20c7ca5c829d0a8e152c0798ef527b64ac408e81171dc21e4c7748e630f82465c0be835f14850a7603380c703260d8418f94b90c6e3b740f680931de201943f98025005603243d987b510d61ffc4348793053a159c07992b10952121c21c8ef326620f7477383a10d3255921b0d7012e92194c387814084b7155c77a4159827a04fc32840c79f06398c5dc863704b60d7c0338edd0fe600cc012802b224a3b941b18eed1dd60d8406381e903da05647708edf0ac610449d993f51dce3ba4116828704da45fc3c987f086c344947728f831cc60a2c019802b00ce3b7412d83631dda1fcc5dc863706c23e0c731918306be032477591bf1dd2103c4698ef501c254cc77393b31dbe024c8c387ab044e127477194e521e946fe7c18e6306c22ee431b87f30066039c14397c70aca43d424e91730f55460e18983191dd23b9c07382872a6544965dc825b06be00c432791c72fb13e0e12d835f00ce3b7401891251dda0d8c7728f8304ee133cbe28ef4a24b3e0c5dc80250056032424897b901e60c8418997d89f0700cc00f979286c3096c0338edd1f063bd42a68ef906c23b94807c3632ec53e0e019854721ea03242668f829017019c76e8025005603244054bb980664ab2405d2b5023a3bb491583631dc9096e12d85571dea1f762b2978284b700cc87a8067093a1f743e387991772398c4058ee504b63ba480793df099243469928eeea01f039c6734d27899a131c9ef91fb1ddd0d862a6953f1df1096e01880c904b60c441b0480b9772398c3ee87c70f321f248b7849d0fe62c144058ee90196096a5dcc4cf1dea1bbc774825b09264492405c49d0fe60a2c405807e960b0a1c2c5880b800e09aa3eec0671dba00cc064880b1dda1f7406881e903da3b8476f813d027e126c58292ff27b65f8477c4b0584b63ba4019849b25fe5e3a3eec80b1dda019c76e8121004a00ac0b087dd1cc64f7c0be84cd1dc23bd49fa978a9017019c76e8121004a07c40b087dd1cc64f7c0be84cd1dc23bd4bd5825b2f151fee145917322051f7686f84d117723b8212dc0671dba01943f9812100661f7418a831106260c3c77c8ee51dda3b9c0f8809504b6218c0708ef521ea133431d948922de133c3e48e6327be4c4a3eec0671dba1fcc09080250056032407988d32f6e03d408c8ef51cc63b840be81e902c2462c3e380030f3243421b0c3db1df2193c13c429d80625f9212dd1b32502522209dc35f04f501de3ee87ff10161f648d9822d06c60a74135832524cd019e01980771df204ecbce825b00ee3be418f8ee500ce0c6c773801f01ba0c5477482a324620d7c9e442a3850e5f6a033c25b00ee3be418f8ee500ce04dc76f83211dda0c6c77383a3045a0c5477480e706c203c404987f3024200cc3fc91b3233e1f5c43182a3033a153c33f91828277096c03b8ef9063e3b9418d8ee7045a0c5477480e706423bb407881371dbe04ec09c87f30c6e4bfc77882891a4e1fec136407784b61b94774830f06223b9c77291bf0ff201dc31b9195246a0a2c7314077a37e1fe412d86e51dd20c447728067026e3b7c1898eed061e3b9c1d1822d02720ef41b080930fe65c9c3d692331de2190c80792351cc601dc582523384b603c4019849aa37f04dc76f825b0dca3ba41898eed061e3b9c1d183111dca08b41b080f10fe60484019919f0fae0a8c0ce867f0d06460e2e3850d1de51fc6041849d21e90d8612d80f101ba04dc76f87f3004a00ac06381e703de3b8477692b321be4fd418e8ef91cc63ba4772828706c23bc450a9771093a160477a436181925f8212dc02b004a03241b080f304b63b849ed97671df25e24bc2425baf2a3bccbb38ef92306096cb9396f70fb7184c8df425b826e3b7c0f3825b2f2a3bccbb38ef9246600ac01280c906c203cc07a91831dca019c04987f3024200cc01880d50f661f6c44895330da63b9c33f87f084b7096c778979524db3bcc31b89aa84b75d9c77c923300560094064836101e603d412d8eed23063b9409b8edf0fe6190c2a9926caf2b5d9c77c923300560094064836101e603d412d8eed23063b9409b8edf0fe61544bca8ef10c8649b6bcd8ee103ce49b2bcdc0f521be4f6cbbf8a151cc55e56bb38ef90192096c8d7d1af1dd949b6049910306be49b2bb3c25b2ec71db4776523380560d848c187f51dc90d869198360a5e7157c779523381c20dea1b2d2f31dd50d8612d8eed06c23bac1ba976686c3151c06f825b1dda460c7728067026e3b7c04987f3003e1ecc431916f2332159c77c83650aba15547788ef50c860d8400b900f05123ba4bca833c86c3151c06f8487118a0d821b2c1371dbe024c3f9854723063b9403385671df2218c8cc80df003e3bcc2b185591de23bd432184392432121c1b0ce63093a022212dc25b0ace5d8c3ed825b297204dc76f83cd23063b9409d8139005600c41b0863725fe3bc43fa8d2706ca3b9a693c1ef0fe60484019822d074654cc8ca819d0a9e1fe42e38ef3233e143433f82a28feb) (q (ReplayFast.packedGroup 6 0x48d47724167a86a03240b38ee50dca3ba408a922a82cf437c77080c902ce07ac8d74167af9e50d40b3806b0192045491797b71dce0c4c776842d06c6122a216d1950ffa21043fc886d022a005c064842d07ba3b7c1d091590b8e176477985512eee239219ec33d035d1e162a5849f24f11b4e373928a8917055476e42a38fba0a8c064947887af03242b183d706220a8ca3c43d78ac63ba424d8035256e5e3a1b2c0c9054648aa19ec3a1264d0b960be97a68547555c08c8ee1023a3bd414eceeb06be0ddc1b98edd20ba3bb2138c28705fa039c00b80c90f2e46cc0418b0527be0d7c0ba426f8ad20a1c17e80e70c6e3f1497b8ef284cb3b740f89226833b18343194169827e398a0aac0170f8904fe07f8ee101ce3ba40708ef501923bac09dc41f234d032e18883d6818f1b0417b4067a86a032446997ce804b3b84731817d004a019c774819d0196034c0378ee51dd603a406c836325d63b8c19c82e52a790096a1a80c9004a01de18a923a80cf01bc0338ee4804b3b847318ee9004a151c06480f300ce3b943b681551cc600940be8a4280cf2334bb14025863e0c8477288cd1dd9005e01980c71de201dc76f813d027e005c2a385530a9e3be477985d92efa143200bc1691dca031c77880c9002e0384073829d1dea3ba4078880b062a0c3c2f78ef91dce190ca4494e90679005e0638ef100ce3b740b48ee500ee3b7c012802b002e07a40f88ee11dda437c3b68e631df204ec91c8ef52ee23ba49f88415294d04ee06e80f121c20fb40d2955e802f05a477280c71de209bc776801706260c641908ee91dce3be404a822d0c860a24a5e4017802e04ec1518ef8802f019c76e81691dca005c775835f04de3bb40638ef100ee3b7c03287f301921eb48cf827106ca09941448ee9081e4ecc1ff8ee70742476415d833686cb05a477280771dbe019c76e80650fe600c4a9991871dce089c1d893b127663b8c9f582bb080245a477442718c865e7a00bc26f1dda005cbcf426f818e3bc40338edd02d23b941b1826f002e3be409d85670c7a1fcc0b48ee500561fd4881401784de05a477280771dbe031c77880671dba01943f980250c860a8c4319103233246cc14482711dd2005c1139249090e3b8c77a84ab221a398a151c0c71de205a477286430d9601dc76f8033012a025c4778ee71de6157c2ec850d0d365682137c1691dca01dc76f80c71de200cc078826f012a025c7738ef3063617642868ef90d36190cad088ee84df0d9477480dd02d23b940338edd00ca1fcc00f8863236609bc77c831b1dce0a8c918426f818e3bc43f98643051209ba1b2c1691dca031c77880671dba01943f98315061e3be47738643012a45b4a444169af9205a219ec0771dbe031c77885c70bb2238c779416980ee3b7c09f813d00ce3b743f9812100620a7419e81691df2505409d827f06be46b41b0c1f12ec505a619e8361018e3bc40338edd024200c43698e630956552431b848b10ca1f1c13b835f02d2560219ec36100ee3b7c0638ef100ce3b743f9803106ca056c3d58ef90da6398c0be8ee109e63bcc19e87848f5701dc76f813f027a00c4a60436586c20a7403b8edf027e04f40338edd0fe6048401883651cc6437c77081e90da63be4a0a813b04fe0d7c8c546d380ce00c413b8f6d2f090d960338edd053a1fcc090803106ca1ebc0f88eed00620f5a279c55f2b6d0d9603b8edf0192025c779855f0bb217ba1b0c29d00ee3b7c0338edd0fe60484012802b0062032477a92390ab23b8407981e9022e398c0be85ef0bb23bcc04b87ae867b18dc13c4317af9209da0cec3651dd904ee03b8edf006600c404a80971dce04ec77941978d323d0a008c6430512004209dc5610d320ae40d6850c80234cf4008848c80ef01dc18b8ef902763b940338edd03da024c0638ef10fe60484012802b01920c54a5c819701e65edc08c811d1cc63b8477a817d0a96403c8c54197862e4a2a03bc0671dba04ec772807706c6065a03bcee900ee065e77683172f3d01de03b80e7062e3be409d8ee500ce3b740f68093018e3bc403287f3006203240ce87ad06c2065c4368ee70742159c15c867f0d323bcc21c930309e506760638ef100ce3b74012802b0192151c2a580f31dea045c9ed8e63119a3b8203bc0e7062e3be409d8ee500ce3b740f680c71de21fcc090803301e20c8418d8eed1dce0d8c1d1807706c206742a785c71de61b6c2864317af9e0c5c07880c71de204ec77280671dba07b409080c9061e0c4c7738eed07460d8c46f87f90fae4c0c0ce4317853a5f3c0338edd02763b943d58eeb06c63bb40638ef10aa607b43f9809300ca1ed443487b311221eb43eb83170c86048401980c9081e0ffc1d086d3033a19fc2e394f11cc60cf497180df1dea143490c8ef28f57031c778855300ce3b740f687f3012601943da88690f6645bc09d8ee50c8604848c5910304e20a2400b82271dd2121c771849d00f243547314317818e3bc42a9813b1dca190c0338edd03da024c03287f3004a00ac064835f053a1ecc3da910322de21a414482711dd2005c91d848709523bd214ec02500560324404413b80620a7409d80e723ee3ba209dc29d0f5600c43f88317063a0c447738eed1dd204ec1b047f1853a55223d5c0c71de2019c76e8025005600c406485470aa6152c77c8ef5063e) (ReplayFast.packedGroup 6 0x3bd403680111de201fc0378ee505fa059c731828701ce018c04a953310c618dc3cb825b1dde10f413294ab2f1d09960b38e6300fe01bc772828704763bd43cb825b1dde0044778849d099209c212dc041096e5e1a11dc06d00223bc4038807f00de3b9417e81671cc60a1c07380630192155c11d943501e60c6c773809504b6218ca9987970c6e4c948668eee84b708ec0088ef100e2155c064943501e60c844cc416983d23b82036c0111de201c403f806f1dca0bf40b38e63050e039c064854702aa01b413293df1dda4f44773826f1dea05a412d8ef9219a3bbc020807b0f2645fc31d919484df01fc0378ee505fa039c0b38e63050e055403682651dda004477880710a9a152477c8ef3013e4aca12dc0c900223bc403881691df21544779854700fe01bc77282fd01ce059c731828702aa01b41328eed27a23b9c31b919521d645fc3c98d2682d301fc0378ee505fa039c0b38e63050e055403682651dda00447788071286a4aca036d3cb1df2055476e80d100223bc403f80e702ce222c777806d1dea133401289ed27d901b60b38e6301a20044778807f00de3b942a484b71de609bc4d54011802e032403680d1002101b60b38e6300fe039c0378ee505fa0a1c31e848a802305bc0368ef500fe01bc77282fd02ce398c14380e71dba3bac008863702d23be4245908b1de600940368ef509e65d5c0f0916a82d3059c731807f00de3b940368ef505fa0a1c0738a15093a435a008cedd00fe01bc77282fd02ce398c14380e700c605a477c86430aa600444779187220621ac003815d2a6905a60368ef500fe01bc77282fd02ce398c14380e70ab618f4258908b1de652ec773919522fe1e4c041932527be3bbc269857c80db01fc0378ee505fa059c731828701ce0324bb886d30956152c77c81691dce027418d80f300da3b741b088e9045b018c435886312024a3c3c991b3000e020c0ae826a82d301bc77281671cc601fcbb88ef92ec601bc772822d012a152c0b38e6300fe0bf414380e700c6005c06488e110c646cc0b4826a80df01bc18f823b9df21b9403f406f84763bd403780c90ab250d4079423b80fe0c8cbc5407f80fe3ba20b4c35f06c65d7a09fc29d1dc104ee255978681d35ef4770407f82ce398ca1a807f0c6e03a4772836502763bc431c928a82770c440b38e630546096a074c07f286a032431d863d1df23bc4070c31505e101fe0b38e6300fe01bc772828b12f63bac03f80e101d247aa070c1671cc601bc772828b00e23bc4036813f1dba005c0648eed2e5e0c240f8848b2102152cbde8eeb1dea04ec770407fa86a059c7318017019201fc14582911dca3b8c775922b0622221c11783790a8e0dbc09f93bf1dde158c7788f3f05ca434c770407f84763be4a1a81671cc6032403f80e11dca195c18587ab245e03cc773816906264654776917f0f260e1404181551dba4f7c0f8836327961fea1c2c1671cc612f42628eef06f7222c77b40e180fe08ec77c9435019248ac1c28ef12e920dec0b38e63096250d400b80e1092a3b8c443822f0e6a4efc7778785008221a43ce9786870b0c44a1a80c9092501fea1a81671cc6032403f8ee506ca0c44a088ee3070a125477888d305463bd23d7d15704f112560b38e63007e4cac979407f84763be40b38e6301920c2c3d5922f1dce05a48ca917f0f2601fc7788553091501fe0b38e632f96059c731808300fe01040aa8eef27be10f426484948f570c2ca1a81671cc603240788547070a122c778849391a65f4a245c4b11f010e160b38168847750d42454167af72059c2498ee882cf5ee41c2863704763bc40b38ef9286a01ac00b80c90dde3bd42ad90c901e63bbc18f831b0642128c7728ee71dda277414487aa870b5ee411d8ef1070a3b9431e81671df250d403580170192124c77486ef05123bd42ad90c901e63bbc18d832109463b9c77689dd0f573bdcbe6927a8927059c77c943500d6122e064831521c910b602a90dc870b08ec77881671df250d403580c9063e4adcbdc80f30ab63bd44db86ef2f1908ee0b38ef909263ba411d81172ed90e0602991e28477059c77c84931dd21594a1a90df1dc201ac06480f305f20c7c18d83211dca3b9c7768289045a08ec31b826d2366206c9288ee30dde5e44920423b82ce3be42498ee904765db20b3c1670c6e18e477897d30477045c77d416782ce1b8c77a90c913ba3bdc1c08ee504763b8c1428ec884771b8c77a81671de2154c8648eef094610cc243886722de0e0477281170dca3ba411d8ee7246a465211dc30f04750e061c288ef02ce3bc42a986e31dea432477784a30866121c434811700d2437c77094171dce0c1c24583810f6a039c7748311282209e421696e50671122ea0b8ee72aae554477482ed1dc60a3c15e8bc6870b059c77885530dc63bd48648eef094610cc243919900d21b2ca1a90df1dc201ac00b80c90cae122c029822f006e185432983850e6a3b7444389bf22c607a47748ee71dda039cbd6448b8d96059c32b86e31dea432466a842d2f825f3a224c30110c510b63718ef521925d0477181671de2154c77784a30866121c430919f022e50d40648ee72f3208a491583110aaa3bcc19c82bb053d059ebea943500d6005c0b3842d1dd20a241478ee51dc6014c1178037087a11244ec442d82ce50d406481152456)))) (q (q (ReplayFast.packedGroup 6 0x5f4001801101ea005c0028ee905f60bfc0038ee71dda3bc411b84b119ce00943c9926b1dbd00160078ee50006055476e8011002a3bb40028ee718363b8c11780ca800b0054776800f1dca00140aa8edd02ce398c0068ee102fa004407a8017046e009476f9211007200fc77182d504ad0056008811d1dea003c772800502aa3b740b38e63001a3b840be800301a6033c07a830d21963be403d8793002a3e22012d3f7201a4ec2007ceeb02aa3b740b38e63001a3b840be801101ea003c771803f00060c2477682fd1dd2103c1818ee7000a005c19b82d7072a0d7c9088edf03c64fda007c00306123bb417e8ee9081e0c0cbda40058006059c73180051dca0bf4184830305063ba47768ee71dc63bac20797b2800b003477080030022035c0b38e630192001477682ff2f4a3ba477a829d00e90036001801102323ba417f8eed06025e7a003c00305fe3bb417d8ee706023be417e8ee52ef24282001c01101b2000c00397ab27b5001e0018167001e004408f800d1de2055476e80dd00ce001a007c00301a2055476e801101ea037c06e80d702ce398c064811d02320f6c77a8ee11df2003c0be8ee50eda3bb43fa9080801f003477881671cc6153477c864f07ad00360aa8edd0022059c2a585531dea4f6c003c0251df1000e00780071dca000c002d77902ce398c8b1975c8007001c772800f02aa3b740b38e63000605f47758ee106e649d2001c1551dba00140b4800f000e3b94001806d1dd20044bd093da800b003c0038ee50006055476e801101ea059c7318063230a001401f918b1dc60d7c116400382aa3b7400880f501ba059c73180170192025404980cd000600347738edf00f608dc1d893f70f264ec4ab287c10d82058480686232535001e00881551dba059c731800702fa3b849ed81192f15001e038800f02aa3b7400880f502ce398c0318df91bf601bc774807f0802001c3c987990f3603a43f7881d1dc20cbc0f48f8f0d6a21ac2f380932725001e038801101ea059c731807b01ce000c00340e988223baa03fc06f1dd201c4007807f000e00440aa8edd03d23b849ed97a1001d039e00881551dba07a477093db01ea059c731967701063bbcbbf84c106f63bc2003c06f1dd201c40aa8edd002203d406f81671cc6018c4358863230a463c3c991b3000e020c136849d090218dc24c8ef080ff055476e801101ea059c7318095012603347738edf1f8e45da037c071001e055476e801101ea059c73181191dc207a48bb8eeb06be103c036809501265dca036c1551dba004408c8ee103d2047477a80f501be059c731806310d646143c98041010601b40378eee80e3004406f80dd01ae1fd2037c4ab1dee4cd4778400f82aa3b7400880f502ce398c77681f1001e3ba408c8ee102fa01bc0388ee480df055476e81671cc600440078ee902323b8403788871dc6422403ac1671cc6221cbae400f80de059c731800f051a0a1c0748ee3045e3b92007c01101ea059c731806302aa3b7477681f1001e218c8d9919110d61fac3c9806f01be01fc77780e71dca0d8c8409103160a04fc31b807502764a1477840e780de059c73180e7007e3b8c116c22f062d039e03781551dba3bb40f881671cc6018c00880f5001e21ac3c980dd002e03248c297bd1dc24f6c54982651dc501fe0b38e630082039a007c06f1dda055476e801101ba036400b8095012e000c0078ee71de601fc7718231125a3bbc07480e70f2645fc1168a931dc908b61b1826a81d3004406e81671cc60a1c13b8ee481cf004407a81671cc6005c064825b00f64f6c074407f80de055476e8eed02ce398c146807f1dca0d8c4b2407f907e01be0aa8edd1dda07c400880f501b2059c731801706be01bc77280e7012a025c0068ee71de608dc1168eef125a3b8c03f8ef527b604747708ee902fa08ea03fc0971de600440498edf02ce15a403f84f3023d09960b38e63051a004407a930c847705848ba8a3a845b039c006800306be055476e81f1002203d40b38e63045a3ba408e81191dea3b8425b817d282601f2116c0e701263b7c006835f02aa3b740f8801102ce398c00b80c90dde4f6c770817d080605848e987c9036e1ffc19e40e786be055476e81f1002203d40b38e6300c621ac43187930fd6464409f807f01ce4344774413f82aa3b740f8801101ea059c7318063002e032477a93db023a3b84774919708064c8476f97b11f1d039e0aa8edd03e2059c731801101ea036406b801700fe3ba4775836f06f2039c771803f051a130c48040e7845e4efa03fc01102ce398c08c813e80df055476e8eed03e2004407a81671cc601bc038c28b210101be1af81551dba3bb40f8801101ea037c0b38e6327be05f477093db02323ba4143806f1dde4cd477884ab045a000c00792e90b1501be020825b096e24043c9800f22fe09aa036c4c10312020a008c06d04763bd40088ef100e201fc0aa8edd03e207b47768edf01364accbc7406d84763bd403680111de201fc0378ee505fa059c731828701ce09947778041096e24048b9809724d909961378ee7013a01b40088ef100e201fc0378ee505fa059c731828701ce018c064843d04ca218c04b8ef30aba03cc18d8ef904e218dc8b982a3893a43aa138c06f1dca18ec477426580223bc413290f504763bd40088ef100fe1594bc7426f8476) (q (ReplayFast.packedGroup 6 0x458e90b870f238543568b7916922c60f141e48b8b16de0f045bf834516b24354a8d82c91092050c41095e929dd45be8b183c507922e2c5b783c116fe2ebc5ac8a1d1042212486a8408a2db064c014516987922e7cb14916316de0f045bf874b0e3603ae35980eaa2c70f241e28b8b04222ada8adc8212249450e0a39142a29f07fc0d95143ae26453a3e6c20b028e47043e681918b7a0642893d65f25c543ce36a93228c0318048795125912a08442fc51038c1603a2014c029080d3f1617680a11f8943f63068714a1e7114407450ef8ae653f2872c451048603a286fc5610a0943561958b58a1a71aa467950d18056054a866c24329f5432e0ca9637238142c607b942ca14f050491150a18bce2dfa849c20d12e9422e388834d21f942263588c16a1031ac43548b3ea0bb0c24182902ea05b0f24abb8a9ca01f2ab41088b80a01b04e4be8437d8e221c3432a837d0edd3ffe36a93dc84b715b412d4a4d8c262932771c9011dc523360f388cc89f713ecb9d4a5381f6294a7fdc3c11ffd3fbe1e396a8859b1abc16648ed8aba23b27e3c0ed2c193f162f393449497153c5254fb78a225e025dfc11d177d1f7603587dc9003152c4004fa18c9e491a7c7c11d25913e360fa91a6944b03dc5124f4f80763d3a493c555124d1de60dc87788a43075c2904f8989b25c6a4fac6bd259907ee04889f4836b07ec0da4f83822254b20bdc12302f53e061e195048df71c6c37d4f7b8e2e4daa7b6c5e72cfd3d5635a94249dfb1cb432a426982ee09a2455c71b11553bee35c955c92a717944a94b33877e2cca77cc34b2cad1dfe21e877e9def04349994ef58e2e1c6c6744ef3821a3fea143c5d9050d3bc602e91429ddf054c02f9396956707b45594b61857e2d82776c05b087e14c423e4eeb86361a649aa4ee98e16551a5c4c151029e488a588c46b0a790c7618e827c956b2ad4105821117112ad655a8b109dcf17dc8ad85cc9a4f08347aa4cf397b6349c6794bdbae562f6a772c3cf1bf53b8e0968ee18d8e524a76fc7130bae443a76ec773077e5c7a768c219085d3b26396959529a253ec18f8a9289c7139494284e29cc7064c2ee4e018b86452a120c273048137ee1a3913685a3178c0ca82d0992b050c64a4ccb8c16470a5edcbdb199537e635a88bc97b719f45ed4d278cf62f6a673c58d2c4649fa4e7c6b5139d306e5a686691729303e36184fb08ca150a5dfc55b0b012ee627f8b058eaa1d843504aef814617a485382d2949b1b5499186a50d8237f2521c733260d28ee1e181a719552856309861705711ff63fe8efd1dfd266608c82208f5f1ebc5de418d82ba06323d7c9991f7619cc63a87af0eea1cb439f859d19a927b61f286d51c19277e1a2835a936f179cb3a499993321cbc3b891171f361cfc5de9475066e3a841b785990e292666388870f177a19cc63a8c4f0f5f19a463b438d87160e3418e87ae92f73fe47ce817d1d69259618e827e925b051c72f491ba2ae4ada480c6bf292523d61f2883e833b1af40ce48e98ee60efca1c48e5808e11544ef80a691c7033c387898a91c3019c32a48df83c6076c1e193c091a705f40f491de830b06149e948cd830623d230ec2e50c3a449ca4748918bbe21a62d9920685bf163427f94290b49033630680cf0d860674a36823100b20b7c066486788d640a241fc7730852109c40dd1ff0edd202e76985131da120267828fb68ffb028477e8f8d05863e823fdc0fd00764cb490c47f5a5ea43d23f9c31d25751fc608680c287030b541c047dd822651c23e2c2111a7d1ed614886210102548c22c47b38aaa1412330c1250cc11eae07794008f4b077c02b81dc8da7017402c81e08c9b0f04155970d1946576a1d2c68728560e92312c6c12b7d162e31692cd0c1e572a2bec1310361148608684c180ae02fa0c6c147031a1f34a2044998d722bba24ac6bb0d6e3232249c6a305ea1584a51448b8916197c3338c0c8917303c3388c2e801f54c400744498d7e3dea1edc03505620adc18d8b5a87af011c07c81bb0f4a06621c2c3b11c4d022e029808a86f729d431843798d820aac1e082f486cb1aac48d43618e36430219ec3e52dc10c5e23b85a4861708240a382c886070f240ee42fd828e44e2178d53907690b96019802302a50b5e2b88c82853b027c2af93ee851b1acc3588dc083e707cc937428783fe5b6a141c3492da909c695b869e84df1cbc135d1b5071509966ff8e011499096e2f086ad09d21484816423b823a435a116cbbf1fdd05a61a286ab049e53cc14c955d037a0d6a0b3c3432e1d055635d80a30bd257ca09fc2cb0277495c1ab40e98d8a18ca073d0ef2d1103662d084d30b49034e36082ab0d45034601b861b055e033e27f92d2819b02f406e811122360aca065c0d90c4a046c496854081931afc363812c80ff14f403ac54300e3044405e406f816e11dc2a1406d8d8e42c2033c7110e120e2201cc32127e500960828448802f0f1c215401580a24b9a008c52d271a008caf3400fa95e4f52006c05b1f0d001e27c80058d7e4c8a001c00506be003c77281551dba000c0088007110e3b8c60d90f2800f00141af800f1dca055476e81671cc60034770817d0006034c00880f51dd2047c18082fb000e3be47738ef121264c6c31b864d1de63cfca5f976e800b003c77281551dba059c731800d1dc2) (ReplayFast.packedGroup 6 0xb743a787470dfe35cc58f820f19e527f61a8815293f3006c4f688410b6217e43958771028650cc2c680d50e8e1bf437c83c3034e4bf40a781511dc65a344fc87151656140c58f8da319e64b3468949f9a86626844b34841803617e42c680d50b3e017c4fc83c3034e4bf4ae7843f069e21024fcc5f90b1a167c02f80d513da1cac16e89f913fa17740d68eee93fb006c2c6859f286610fc27f8b2b21fa58b24fcc21d0e8e2c7c6d18ab50b6e38d24f6c01b13da17e4a19858d01aa17142cf805f087e2cac4fc83c3034e2104ae749f9803617e4a19858d0b8a167c02f80d513da10fc595848305ba1d1c10e8e35201e2ad427f962d0c1a1c5439988b71c42083457049ed8bf2163406a8ad90bba06b42e28eee9343006c92d48418036428c1dd876b28151f1636a89a08bf31d242fc8dad0cf6302a2fcc74905ba35b42fc884118e60ca43a78e0d2a120f342d887c5080a1b8c8fe884e90831d243a38dab01aa26848cb8da90cbe369a3e2c5f90e920b746b682bb06520cdc72945f98e921d1c6d586d50bf1160e1fb86db0edd0f761048e1485bb1d241ee87c51b5a1d1c6d580d50e9e1be416e870d0e121d9c8878d9d050e16d434e85830d7e32e216ec74907ba1f146d687471b5603541f287730ede1b5416e47c58e921d1c6d580d513da17e66d486691815120e8d7919487bb03541f283dd0e8e1dcc398876f0daa368cb8c8edf0dfa1be4608867b0ce636e46d895091f362f6c30594970b62344c58f92cd0cb25a6c0a1877e87bb035476f874707ba1cac7cd88fd13f6120c6d18db51822344c58f826702ba3862241c3bf0ee61d6c35e848b0cd219cc6d743dd81aa0efc3b9874707ba36e4964800e87bb03541df87730e8e003c96486651b690b763328da881ab0b743a580d51a7e1d1c6a783dd090625141e38b7d04162bfa241c74b0e8e353c1ee86bf0e92352427f8d5109061db49918a5f001d120e3a580d51a7e1dcc3a38d4f0e923524241876f0e121122241c74b0e8e120c6a743dd8e9649ac1ee85f90e961d1c6a78e0d0daa35343348bec87bb1d2c6a383dd0b6e2bfa1eec74b01aa34fc1f58cf51a8e351437e83dd141917e63a58d470e9e1be46a885b50b05120e36a86651a990f7644b967115fd0b763a58d4701aa34fc16e8d510e9e1bf457f85b70bf2225c43f91211f3633d216ec74b05ba19bc6a542dd8e961d1c6a786bd01aa34fc3b9875b0cca552c6a682dd21d64f3a06ac74b01aa32c2107d15b06b1056e360875a81ab1d2c57f80d50e961d3c89285b71a8d03563a4874b1a921bfc4108aff06b2050c8a385b10e9610043e28d470e964c1c6a887471a9e27e44fe874f0dfa1be42fc8ed7112e227c43f88510b5a16bc890914102b60f3417f8e0d07ba1b544208d4d041e120c06a53078e921d2c6a486ff0df21cdc57f85bf2892050c97bc5c5228d1e3e3c785fe88830a9c05d92f70882112c98c52f780360f0c7c0803707625b8a979d6df03c542d63a490b4a5d70464ab54e6da8fa05ba405c80b1cd94ba6237819ca5cf1ab4a1d52df873658e2588c6c316214b360ae834329294b2635e875aa5770f0ca9552b18d8a42ea2fec2110bf94a6e36090baa51f1d24b90528b879202ec36382f699db08646765285855e0eea940c05f26a149ee36082ab15060ee4388875b0ec64dba93cc715076629ba47ac3bf07ca35ec47a5275ae1620fa937c7110e1a1c4c32c96bd2e9149b634e86a3063629ba935c5730ae23512933c26306d5494e36a8740a4a31b0c23a9542a48f48cc13d52358c1e45842338632a4671844117862ea46359acae08df0a457026cab95227a44e19bca735227a992539c3398c12a433192404551f782620a0e2ec82829e2f024404b8f16a33717542af961285070a0c178c2f122b1429e1e083b4a0b31a0c7db5055812a024404b8f2e9f6b425c2d24fb1a0aa41622d1c70f0b453e9e034855323353c167d88f051f4d3c1e025845893b316544ec4f058dce3ed24ecc593006d26ee38790a690133c1440492271e0d192602990dd01ba500c8fb822f0c92191c4ec46498c9226ec02990dd01ba500c1179218a44f146c7de5219aa2e0972324c05321ba0374a0191f7045e19244ec5055a0aa16a47d350578dca415a908cbc9065230128fbc053045e11bc12e51ebaa1216c450651df81a615849b751d980b209728e9c6c10c360aa434f51c787820aac92942f185e20ef249ec5611279226604e88989ebf036c0778580989b0f944d9c3bf07691f768f8839080d701ac02894668d2331c456b8c4d187e06345ae45018c32140c35240e581ca044c8b541f78e1e1a442ee40e583261f7428080e50d22188c0fb89b28f133d7c00140e5832601ac08987dd0a02039404f803911c61e2434f45018bba1c3c3b686a481cb039428085dd25661c3c35247dd822601ac04e87dd0a021774959870f08921a743c4c7590d821e249068caaa37f1174ac1407b807a03fc0c1807a85f7025417d8862a36704742c051af962e16dc59051ad8ee60f9400b519f8e36598c0e651978556055a8cacb17166a16f46d2518f9c4e4b7c2d0518b81761b1cae55187a30e372435d8c96a30f1ae435b8c82a3075bac64b86af1be145fe1728a38a2ef45a45d751758ac252828b9c6b311ad3ffe387858d0b1e3ffc286516f8b22054a8b4c67316b1))) (q (q (ReplayFast.packedGroup 6 0x3e5e1e1834907ea05b47ca940485d316746b7872b0ee22b8445b8fb90cbe18846b88f9717124634174865921d62022680cb090b6e49ec6808d6d032613d295ad3ad1e3d49a624c92270ee23b8ca4986a7256a49a4a845307ac5a4bf2934c5b10ee23b8c9344d018786078468081dd05c2577295ac0551b2a1794663871b1b394ace38d80550b6251bc58d52838ce6301a93dc1a725fa17ac3488a38a4eb13fc97e495b92b635ba935d5ff2882090c63ac143247527b61a483f52d1a46d4ba54499a44e1cac63a8499196a27b4631824f1a7e1ac4510805528be46f42ef85e5104a35b46b48813114a16349c1927b1ae6180c14c82cd0dca1a1a4f6cc7509321ac45848719244e1dc402a90bd1ad235ac2f285710b6e481a24cd2270426489c63a89ed24ea49ac35887190e564a0c95992b50bbe126410893068933243c56b8b190652163424c9383053249ec58f530798ea49ac93a89ed0d624ad42ef93070b1a4b34b7753078ce6302a966c6b124914ad638c805528be51bc1278ad6a5672c546378211049e567c78f528380aa17946258571042259b456b527b931613fc35f81a5134249b293acc750ce62f3a935d2270426489c63a8771217a49a63398c070d621c6402a8c4b0ce60844561525b8b42167c0a8924b93d211f2924c24f1e3e1c044254c75a44e1dc49248b1b1ade331c108871b1a9601546cf85b71896365485e8c751e3e212441094cf1819492635390bb142d44fe39492cc9bf70f3c108913f1bf517f644d85fc93f313fc4fc523ba75258149454da98bbe36a291cc6d5215925de1e48976a45f492c177522b8b6a3682911d73d0fe947fe9e081dca3fb0f943b996970edd3ed61e683608037006c7da4899803622628f0c01b245546e600d927493b3006c4ec49bb803626ea47ac01b11e93bc600d8ef09037006c40d508b8036422a5c4c01b171120fe00d883e86f7006c1bd429d80360a728d7c01b2445003600d800c80ef006c03b4039803600e28cfc01b26b9465600d9734a2b7006ca94512180365cc253ac01b14e943f600d9648a13b006c84e4939803624e23a1c01b0e850cce00d8332a167006cb8550a3803646e284bc01b23fd3e0600d8f808f4f006c3d34d05803634127c3c01b1f0d31ae00d8c6a9e9b006c8594ed1803649a21e9c01b07a5394e00d95ac9657006c5954e438036428a720c01b2505272e00d89ca88e7006c2394e3f803651c271bc01b245d38d600d93f09c53006c9e84e2180364f9270cc01b2675385e00d92389c2b006c9594e1380364ad2708c01b2491380e00d923a81e7006c0794037803600da6d7c01b212d36ae106951a9b4f08242044d9d91ba35e644d91ea9a9f26849b749638412051c4b14bdb8d8e43ea5cbc405052a0c8ca314b058d8e56fa15cc2b91e860c643b74ab5878e25124fec6bf29a527e635f90f293db19cc5f649778d8e02ec17a495b8cde35d21f7c01b107e0fbc93a83331da121069e787db219e29323c7c6130daa1a923a6c7310daa59e48794691878249ea2fcc2ab2c5e034a2c1c01b0786069c97e85032145140623d94830b490316062946105bb015c2d24269818a518402c819c84cb0f0c4ad8ad884bf597c8f0420f841e0ec44c5420f8d7e13fc3b686a081ab383434783b881a308342b8878e80ab17e406a858d01a2007c13282690ee21cac2f6858302de01541a483f52c3a0e44b7d8613170d015600d80d50bf209a43b885ed0b1a097c2d280d104ca1cac2c1943300b6110c2f580f305ba087402a84770af2083c191811e841f0b742fc825f01aa16342d280d100b6110c10e847b08ee588c8a385b104ca0de4348874d0e9e14041078ed71969083e16e825f01aa17e4068858d0b4a11ec23b962300b6110c10e91470b6209941bc86910e9a007c2f6816f028e38441078ae08e9b2c245568ae313da2c6a280c74f1dae2e02221c3c326f909a62fc825f25ed034606882658e8e2c7c2fc825f228e16c416e80d519e62ad40a38b970786069c6bc40d1803617e42c6825f228e50cc06a80d10c1a5b2c59587150e561712068c0d50bf21634a19825f0b4a14048a385b105ba1d3c3a6884101a200d42188463087e1dfc2218a3b28c217748da8193043a17143b8872b2c3a160c13f857912ee0994134869113f227f4582824f028e35bcb309566960b197c66349fd95c6093c58d49f996ca093c5c9469198c62b5c348820916b909a67098e031c8238fc71b8e431c52385c2a7851304d127b61278f4d1c06028c58a426585ba08742fc858d04be1694a3091470b6235c458e8c77172a33240a3826481a3006c23e898b035a0342280c01b0e62184c36a8715069e0d445958f870a020ecc2ee48418d820aac9b88b05177210fc23e43dd841a24d212fc5f913da050c16e80d50e9e1d3442085b10b3a27e410e825f00ba015c55a819d28da0de43d783dd04ca32d45c08d6f1ad2028c10589fc84cb1d3c3a6820f16ca3304051820904c9083e3a786ff041d27f6127919e87bb1d3c3a68bda84bf0b742fc89ed13f2087442085b101aa1cac0a1858d0e9e1d344fe871502a600c40d6812f0bba2ad4541860d0d36262c12f83bd0f5e0f341fa83dd17b72c245568b1b162a2b8c051824f041a467a1eec6fd0df20f7467d8cb5259a35aa1eecbdb1942330c5b2815d07b92f6e37f96e8956b) (ReplayFast.packedGroup 6 0x3a4436088849d23589c2f385df08d20b7c5d34e6f9da21c52731c7db279e1b543098a4d1bfa123c2ae97dd0ca1221639994350e6e4e9c6298db121e64f3c309848f110a163427f871522b60d0423893970b4a16c40a194492aea1c84a8348858cf62fcc6108885184d36ce33d86a9186136c633d8b549b2b0f04b944b8d83860b4a48fc91f171a2e426b7c5e51b31352e281869c9a1f0f24663c0bb03bd32862f28d44981b1b5ca52855d26452e4e8bf8fa897032b0c0c68c08856f502c15b4b71ab320e4258dc9f10035289e2738e6291ab015461f8c730b1a23524adc45128c924b602a89a5198522160ca96ba90fb22142e940d58532289a043c0d50bce021a0c6c20b0b6e063206ac0d500aa256c043887d0e3224b457183430ea620a41ab824d158524b606a895b010e21f438c805504161d4ca6e88292886453243ec055163624b46634087810e2e4c3398b4c81ab0354913808710fa3e6c6ca487d81aa489c043895b17021c645b88f9b00aa2bd4650820b028e1d4c3f481c70326303467a887d221d30360a3805528392dc67cd8b709703256c06a9227010e01545c98b1b1a1e331c10591450e3616c44ba4b5d8e6254ba50bcf4b0edd256e06a86a721f6285a06ac0d52a12256c06a9509010e2e045ae85e7090636c25c0d56d16bb36ccae38c0c923f178c2f48d9281ab021c2d880d51ade2e04584820b0bce39ba06ac0d50b62247c02a8d4a923f1714043877101aa247c2d8900f1cde34242ef937517222d742c692cd16c939be02a94dc9b631ac438c80550cde2374590889b22a52e362f08b8c85d31cc48d7871481ab247c0438b9305d21dc46d880d526ea285a6d8c5e72566331a174c91f1b66021c5c985b100aa003c6cf82e90f8a285a6cfc5e7041a1c5c7bd94fd10a21bbc2044d4b841a179ca6e4c0d80aa36cc5c98d9f041a179c39089a50dd6472a48fc087244e30346a5871900aa1ac43398ac10bce247a6a5cb7d1702403c5b28b4d2a3a2872606cd4b1ade2e4c58d8cc7181a0c2e195830a9b2b179c5b84a4f8daa293a6c8c299268105060a08317006d34262f385e51719293e5ad90f5279d0ba635886a91b61035635986b11b29021e06a950905d2021c3b98ee305d2021c06a8d09235a58e41e387730eb64c1c6c88151275e29cc0d08a4f23f936462d381e31a2f016c9d74d098ee629bc771930694df0f943b98219042e29bc0e7910f1d461c3444c876e94df168438591fc81ab0ba404383e5078e1dcc3ad85c5067a383477187af235a22e418a86c90672035406d81a7280922e68d683e51d760b9c539880b83420cca3d7c219042e438444c81a71d450b9e1f282e705c246b40e88ea2810f489c04395088a671dcc10c821708225b84b8c80f287df451c2d085911a010e3e299838f1fee06047bc438f8a663a42043d22705d20fbc582872b078e1dcc04381510b3a166493f87af071e202c5398193050e14fc11d8017085e0f349a58b4b181a2f3c5f6824f1171202e1749227078e0e3c1f78b050ee602c4405842f10374c54214480b85d2489ca4283ef01620e3c0438b0502a21cac2cc927f078e1dcc4058d171c19202e3958f970eda4d2c2b18657081e12621c7c087244e0ba41f78b0502a21cac2cc927f0b3a0f1c3b98219042e0e3c8d29265286a14fc404855f053a46e48599719072623f424c408787de0ba41e387730eb6021c0f181dd0a76389c2d2408785d2489c10b80870b1a49a2043c2e9244e1cac1e38f11010e20263b984151035021e1749227078e08641f787730eb6169429d81e12706021c3958b0524fe445c3b984111c1a5b848f09719063e1266750848a87df489ca8482e9244e12641e38d09286205440a7872b0ee61d6c2cc8d9114e6202421483ed2c7a0a1c3b685eb07de1b2453789a10d49202617492270e561dcc6848d9114e646d42bc84990b3216742d883c72862053c3ad86a700aa0e4ca3a8a95050e07fc8ac85eb1cde38342158315292e3cd4404880b1e723a4c0be8f3716353ce602a8c0d1e6f1c64b5b4f35a5063652737c40f023e42ca6c8c4990b32489c684815102860ba439583c70ee61d6c3538055290a4ebc00b83ed07d6525c54a8ea1179e2fb4603834519f93426913872b05d2085c684914521b2496c208858d280934261748579244e1cac3b984990a42085c10c820702860f1c3ad86a70b6216742cc94351f7e39bc41f91b907d6157c2f58f351b22364c6848cc10b0e44fa79acf391ce339c428985111e6939c6836851b1e6d39be290872b0822107c54a8e0d2dc2226407982ed0db61b22405c80b1ce2144428d8e6e9e733ce483a851520dd126691382e9078e126493d92c79c4e077293dc2e9244e12642c6821724d350148c6c411222d3efe02a8b1b162a1c6462544998e560f1c3b9875b0b4a12640f1805b08fa4ebc9108fbf002d12662d289f125220f1c78882190932078439587732dbe17ac8f090b323725c6470683930db627a64f4835325f5126610b872b1dda016c0e885dd08fa1264a024fbf87d65cf27cbd4352165345e963842a9a034bcc0f04ae19a2e1dba24cc3eb13d10ba624c92270ee23b8c2bc92691ade35a42b882e918c63e5c67d87711dc635a42f2871929261a9c02a938b19690ba63b88ee31f2e35a46b583c3216e524c5848d0115c216dc45b82e91f7d)) (q (ReplayFast.packedGroup 6 0x55d4ba68143270e2c3cb7894fc8cd719bc37586a91b122eb46ec85b51a4d0a269c381432a4109ee39b862704e64cc468196e528b209ec601936b0732087433592e31ff238bc8018289267619946b08b569a0719ec3378db107bb19bc790827307ba1be468143dd8cde589c790963b0e761d1c4678d89175a371c44d83dc9a071c8c6818d9f16ed1c8639087231a4546964d591a4a43311a42a24aa38cae558c32a88eb154546de0a9803708be006a38fc7230e3e34ca0d4c3c10066007c3a18e43054a06a4079444f899a113a5fbc74b0e8e2fda845c71f16153e56387940914e93ba62f28b26965316fc2f28b289db7577c50984e09d030f0c5958f9496e7179c2f28b729b2f12442f74cd183264d9a60ccb570bd23062585c7210e463492313c627265924b61e481a31f02078488081dd015e105ca538e3e8c9317946cb463588ea4d12313c6790c4e0df430592c30486334431a8a350cf64bca313c6790e6e19240439437286a189c585858d28ca11ec2339571006e1cc48ab89c891ab0e6c47a46279d021c8c33c862700aa19ec979963a8c9319e404394371a123a0431380550e2e23743a98877105224b446a8c6f187e31e427495ff0c9222c2496c7230cf2021ca1b8d090c4e0154b1d87170ea620a476d824312593b6e04394371a12015438b8cd508a23b6c291931a9db7015438b875310525a249794e818cf218d2555d27b228d24b6aff892c94e73a0476d4a43822257c2324c2430c9126560c980a114e519262288cd48c6b09ccb5c46278d521ad463c437d8e6e489a139c37d0e6609cc35e89f508de4f42139c37d0e6e50d49e5846f04e61b14b7291d50c6a18b484582550e1e29d431383eb27a9189e38785a500ce04bc1cf84138ee64df2139c37d279611bc39b899504e6189c1f583fb07fa500c399933922c20e7c0b78ee90825189e4ca846f0e664ce48b086490eaa189c9c58713082519264ca933908de4c52139c73706fa4f2c4ca824308de1ccc305959b23aa32043ac93390c924c3c1f583fd07ea1c4c2c6839f1cda4f045218273243246dc12b8a9f00b21b4c2d8821d1d1e39ec5578aab0bbe1bea324d1d52b3626542378733286a4ce49c9930f2c461c4c324499588de33544ca863107d61c3c9eac39f00ce16929e5c73306fa4f2c36293d1a64a4cb29e5c37d0e664cb499293cb0c56182c8b0969b236e169c39b85c4a64b182ca1a96fd264a18b29e5d3cb06f94c3636296e5264618b2314c62926194f2e865932ca7931194b6153bf82ae4a9c36c8504a7171ccc9c54ded9bda5342324c60b0e661d54315876f0dba17bc06d82030afe53dcbb08648a733090c37d47dd8e661f729c9c7330d8a4ce48b082571da209cc3ee538d80b201740f1538b942e4df40768e6c932b219caa587330c6218d438787110eaa285c9be80ed01e246d44ca85ee9393182ca68843d2d3519ae560866b13910e3633d838ca6fb1ccc50b876f063e0e42601c67b18054dae3328dca86f7053c0a8837aa647119c991530f8c163354316930f08254d76121933ca6a31b0c4339251251e4d2e1219634a68b1b0c9289029029e4c5264cc6a90d6a32626e5c6a90d66372a999c03526654cf6318870f0b3d0e363328bd884035b0c92880678e121c44387838d025e05bc076820100cd4cee3328acc9807199460153338066008c8b086c526254cc606e80f10afd4cb633c950aa64f19ec56346498c9218c2865c60b0e6a50d466a847b08ce5a748ec4413a86a432a205c40b08254c96b4d82732647182c23d91d8a64311d42bc5133a7fe44cc2bf52cd803e11ec98a92cca63730fc660946916c94c56b7e94350c5a1c3c38490ca84e3505c1385313a86a11cc53a862c80cf184413c8066939308344e4530d8b2e1c52979c5b518114b36a1a86350c5e4ace23d8a74a51f11d49cc92169bdb48642704dc59b8a37b2941c45f1e99254635b8950a4ff093c7f849df8e96277a54ec55f24f5187630e8a9c847f08fc350527b8b1a50a2907cdaf0e2905ae39a8389071609d40b5920ea227444c0969316a4d3163438a525b891e47666d7915aa35b11c427280510b4d192632484de87e70fec07943f187e20fcc079446d8a1611b405c95caa34b464c26f519f887a5a628bfc349209609ac9a7513f8cae19542b1971ca1b30bbc8ec82f2a0cb41942d050cb9de21692837c5570fe941b610280f286fb19bc1be500f8ace42aa7fbc567062a03ca577c6bb15dd3efe2f190ca91c31cd4189831511c13e5e359928e9ef746d41c84f7987ea4aea79cc2732dd936ce2b3919e96ab1b7c36e80f286fb19ec39b8b5506fa489c6298bf3274e2b2c61085bf0e9619ec9bf89ef119e050c44d90ab0daa36cc50689a5182e177c2349387184d3cde9c18e91829e00da1becb550cf60df439b8bf3274e300456585bf042230843a5867b0e424dfc8e588c906461bac19488212dce2f148de8e91182d3cd60a7801a9d23090c9454c4b8d66312a5aac37d0cf62d526d8c5b518412d561e183f52d1a4aec0c98c272d7630821bec67b16aa0df433d8737274e36c4629867b0d6a36cc3e28bc49b63179c56585bf2e990df61be8db10bce19ec6d98bf30e96398e4d28c209ac316fc6cf49df8e8e3582442c14313bd0fa61f480f286fb1cdc9138e910e6e3cd472c86d51cc622143aa837c9e6b) (ReplayFast.packedGroup 6 0x324e06e95d6990326ac26e4b6d8e8e2db262ac6a9113930f62c69544983301749cf4c038d6230c25f1c243028653ba5e8d3a925164bac4bb4bbb88de17125d6c08d290a51d4b5f4b9b82a2053c53a4b859ce63e1c0364b7997762f341258c3c96e702bc0794b6d8d5e58225b3c17102e604e4ae14b618bbe2e6a335c66b041a55a238ec0f70e3906a601581a896af3c6c74048e1862223825a8c3c519d92d3e07b8b608897157c22549cb961e272a2fcc3c10bf12cfe3a38cf29653046c7594b0f8c1e4f22585c0931e2d0dfe1bf900c95f3163c7c54ab18bbe3b9a54ec3b122bd296e38d958c85a31d2c16849df8e8e509a249c4930d3d09be1c9826e91231d2444849a580c64612065c0b1019525ce06b90fc922b179c48a47b580c64f0a01fc03f0f691c76023871c82f700f40bd458b8d86162a1b2c74706c9059e39181668ff7144c3fd4661830e1982492c1052f5d112e22597dc92231784b6b48239e3644823fcc6c12df11e1e08691b08e9f1d2ca2f47438d7a4d0a37dc6bb1ed91bae42191948dd335ec3a1466b970a0844558462795f6051c5bb405f804602e402f95ca8a0f49ec54e85068c133d0c32b45898e6216222d7c4690b8916268d7920e871b177c2f38ba686d70fe41fb8e20851350d423796fd259a3cd401b427ba266137c91f95c884db0f9450b414584da0514332827304f618d4144836b1a3a34e458585e52c7d0dae144826d04f618d4313846f0cca19ec488814504e633541218bcb17c60c262f286fa851309b4313846f0cca19ec488814504e616c4878933d272e090c5f285df0cd509b60a2867b0cde089e1398be6828b19bc0a28747071a1bf43918b3f0b7e42fc6ec88c702ba21ec2d74145871a19ec332866f0c4e09b44e8814508d2089c57585df2a42278459b42278c4e19bc332867b071a09b40a284690e46274439d88c710f61cdc2ef82270512050ca9093a68513057439185a50b0a16ba113ccdd051237420a2c9d11dd21c8c39d88c70e2e17946de8dc719a6297452d8343146a54840248145044d09b61c6827b0e4609b439d963b119e1ba479084eb2a82226c2ff83c9017625cca90426d871a189c878826d0dd616fc840426d871a19bc79089a51249089e415815d226e0dac113830904da1fe43bd86090b121e1a1eec615091e11742c98f98871b19ec332862712220e342378cd504860f743a3874f0cd633ca1eec627071a11bcacd86650cf624441ee85b121e24e5c69a85bf15f10f7631386650cf624441c6846f19aa090cacd8a3517a24f8a1c6c6270cca19ec488827304f60e34237863507ba2ca441149118d5230d4acd891088b31cc422c48bf8eaa1d5c1774823aa4228d40a182430b4a1c3c318433f85c60cfa39cc6652259116636f865484f7116467986a90e8e189c13d873913be2d9c33d89a517a51ce69d184598cf6199413d862704e6208c22c89df1832372c39c482388b2189c237860b0c62090cacd9459190219ec45f866b8df616d42df932688b309cc313866f161e19ac4118b4f296211625a7cd03169e1bac2d8914b2de119ae33584ea969f5d346818cb7167d19ae3748bdb0cd52c3e13986270cde208c33d8f2118621d1c73149df88de566c361911d234a151213dc27b0c4e09cc332867b0cde208c4ef8b672b36179c5b649df84e622fc8459351183122fe23782732b3633545b98243146a16c49cb8b4e90472d5cb13473988de0f765f48c350e8e34d213dc3dd071a0f7413d862704e6208c2d887390cca22fc2379351272e277c3a487471bcd277e64c87171a6a23745bc8d1d18aa34e4696887713bd22fe3328c990cde189c13987370e2e3f2c6998bab19261d1c3758e5f11ba44140a188771eda451c6e248a18d864a3a411c3dd04f6189c13986650cf63264411846f114234d45f448a18e921d1c69c82891bcd208e337866504e63f2c65b8d3287bb189c1ee959b104622fc33788a0917f208c679874704e6189c1ee94d504f6566c275963a904709ec31383dd2b3613ac13988230b62452c3378d032de21baa411c27b0c4e0f74acd84eb04e619bc22c974d10461d1c59f48238c4e0f74acd827b0cde13ac13996871a050f761ee90f107ba09cc58743dd84f6189c13983dd0cf619bc41185b516a1208e2d88c810e621c5c411846f23aa33548ae93970eb2090c6f687130b4e12440a1857f06ba036c41491131e921d4a411cbe710461d1c45f48238b62320438b88dd1cbe21dc0a19147104622fc2da8dbd1ba2277e2748f6c88b32eb465b8b7687bb09ec6408627180619bc13d8c8104e61c5ca1a83dd08b2277cb4396b71a35300e237939919a911661df8c028033006442e8458969f35845a785e116a535862f485e3182934d638b87532d0e0d0c41485b126ba0d5a5abcb570bce2daa5abcd3508d22d5c9ce81432a42179ca584b578b622d5a69ac5e716ed1baeb4385b10dd6397a13dc27b285e19bc33d8db11a6a2f6c13d4d358cde589c790827b078a09cc69a93e31a0534d633794351806277a681cd352ea2348a601c77326620f9470b855927fe10aa375c143273909ee313827304f61b1c375959b10ce4944947838d21164d2a375c27b0cde189c13985690cd6274423486eb16af177c2f38ba716d60a245bb46eb8dd62e8cba88bac8dd71bac587ccf329aa58fa375c4690e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c8544cd38d7e0f041558379017202cc30c809916561ba48ca836b27a213e43504b9d855e1ba2329c6d50c26194a593c6d52349289e88d946d0aee599a2fcca272681083e27f80d30bf21c3c107466b806606c20b3c27327ea19bc3358b9d19a6346c6de8167164d19ae139866a96631accb73466b96624fd4a55866f0d661cdcb738399043a19ac7174b31a7ea19bc3908ba31a4633741a195b5166152be309915aa51f09cc94741678b72059a826c58d20992d862f28b60a01b328cb3942418c2e09024fec61313f9112e387844a8c331864806420188ea08020b5c34d02d54c968ea9324a95b1accb5b47af8ace1eba0a0caf902812e4e2af8b9288db008c236487d8bc621f2163c751058d509e1f587dca197509c8654441813a11028fbc1ff23ed00fe25e803e87af079c1eb54aba7ea4f6aa52c6c12839528e364941ca7b71dcc39b8273028a39649ed87310daa26fc3b793ef29593d2e855873307d60f14ad793ab069257d41528e251e965286a0a8f7a91ab1cc446a549586860d145ef4a9da1561ccc1df93ab153a57d29eac32715dd24462c389109d2b09343a747f985561fe4a088e95003e008c9c3948f0e224f54541548f81a6477c28254898142254a405c2ab0bf23a8c6ca8561101551f619382d2a8f30c842155471ae7a5242a34c3c32d15519e87f88989ef70d247bd83b68d3b466c34e51ffa3fe16925cdc70f17361692a2fc5a120ca56f2a24c01f02a23402283c507270d09061a5824086f718c4387837b0b49386e70d91f1070d50ee1f58733107d24b65958f4d006e16744965439834e259c69c80e8a85b0abc682542b8e6e0e6aa13c46f19a9509635e941d8ee642e2283c2e50a0d124e1e082ab0925504e27f8449019e0aa401b89d90bba04f4bb454118ff2016c1bc54098bda03ca292c5e90a4950062f495f896e32dc4a5a4fc1a82e3f029fad54b02894fce05795a6a73329cc26f8086a4234e649084c038d52300a9f8cd5509d2357a83bcfc7056922064409076a7df466c3c753eb8daa055a1f9c3fd07e54f9699892e2a7c72cec2748b2c8b7f16fc56885b718494f7e5ac8c1d01462f229ccc32b27314f766e48de509d237c29edc7db18a54f5678081b0a5f743b497d53d18db61b6407953cb868e537a9e4d6e718414f0e3398c1ca50f19cc61c433f80b20cfa6cbc7310daa1dbc80192868ca71cc43b78653040a365a15cd40b05714e8e3b983ed2e314e661938c6ca1131acc8445393852a4e2e27392a6a6f72fe43398d6293771c444dd50038daa184c248855f149a5682247c48f20054dae3018605185d4d9e4c5870f0ec21122393c7271a521c9469d47278e4e1ca46ee4d61a6f635829aecc8b014636fa923c6bd248d16fe2df85b5158d4d465d7820d1b154d2e4fa8144a68b1ad43598c82a00b340480293baa6871b94166533d8bce2eca966d2cd0fb515f6155857ca6771aa4aa9532d8bce2d8a993c6a90d9a277a98dd4910a854c562f38baea61f0c8caf24d9f8b7a367a623c0210179138e62384e2a5e72ec42f48dcca26744cc6f84f478d461a7436d93e89a071ccc8f8838a92cb3d1ca81427f84fe259468151538b6e454a7bec74b0e8e359a130d0ad04c21dba158cfc705613d4623893869d2b1fe402b8378866b0cd47a88e9502f23df27a1c5731e854baeae5805700e202f429e80df2b513d060be8f409ebb1e247ae52d38ece257c34e4f219e420eda890c9a1224200da6a5cf05013a26846a580369903320429e52cd8c261b543988dfd0d3e1fccb3c528f8cca34ca62fc6b10d6a317a922c57129f9401602d9004a34b1cc48d24b8b84222e2a91fc4951b8115f61dd91950af92e2e589820b1715484e2f38ab6a41f03b41599194a36336e46cd84e91b591826ab28608a34b184c9e68dfd0ca946561da81fd07751ff63fe81791cd146169f08b12a2bf1ad43588c96a17f42fc55b433bacbe0cea8aec6b50d622b72899cd630532325a803d5d50a8540168998d00894b3a5480384a5200944ce06080db22b144b60d385930a061772890c3db2019444e92292309edb15cc7b65105974a05745bd50fd8d7e1512878c6b30d62372285fc20d1625283e33c8a0ea1030834584504d8066413283ac7490e96357a839c7490e963562826c5032e71403627e92d2a007124430993dc9f970bb417b86c125793e66592807918293e5627e92a686230c44a4b4f8b81465442033c60b00cd3e1e2ab85809edb15c46cd4ded95a237b45f54f4982ba1ff27a1c57116293c868da83869cc743ac9f68a5e962f3c8475a448389062c5c7314181a07e06047ce4f359e6a18ec31e90729e6b40e431c90409e4340e4255903c9e2f0c6c1584f058d3e1a8404f89a09dd30374076821a9c3b0b5470e4ee7a426086a740c03d0076000a731c5bd0b662cd2710d07b20ea1a0c8264ded82ba30926f3cb3504162e926ecc11b0afd372e18a86e09b8f05747824c9f993e06426e2d0f72b2d367e2b989149b1311ec0a893869af71f3c23a8f949ac353bc3e784750d865b2cae5805900365b4405e80df0222143488e4b8d8ea2475c1928249171934e62c68c3d087e177269ac34909f63b4268ed28b12ee0c3c95e45afa28e16bc9c34d03863e1dba676c9ab0a7932de22885268b4711bc2d18632993353bc23a96d104aa006a52cd43314b1) (q (ReplayFast.packedGroup 6 0x44ae6d18d6519e20d1489592f31b9a2ec43a586b32b1b0bf45a155899bde19cc61b512b99e256246f78bb11b46359435885e722561d3aac4d5891762368c6b28cf10bce377423a8bb1033a03341218de9237a06542c3881f227644c49c5c2952716174a4e7c249139d56265d88cf11be61aa438d8da31aca1d2c5a18147238244a42f388bcab03092461b4da38e664eac1ef94171b45224e2db8892aa7f1c6ca1155298a5215e2641cc1d19b20924641495f8bb2257a836c55920d9539e575865f15d93d76a738cee8ffb082c2f385fe80071ff40018f5ca5bb008496e52bf812a4afaa3dd47b096212a474e547ba02a130c74d544d94ea5b0a825cf210259368e6d1904aa87b0964a558e87877e50f273cce791d0d3c861df93ab055e0d2496b953f07be3c843998da29e430f7c1df83491e4150460a88daea69f59449054e79a41639e4b288c48a61b4854ac4520b986639e464b4493878e513223cc3c307ea5a34b458f79034611e42498af7855e0a9c096447988f2067457b44938d8629d49058f80819f1b143068ca30556067424980cf28212a4e305872d2d362a4c078831f21ea565288fc6bd02593f061c995289b4b1dc49584da3877e330a6d0c14704165c526b5cca31ff5351e357829928f64702685c3252a8d3026121954a906320c49504a45948a36843348c0899870d247e08f7a98e3187c0434b8da962523a522c08719862e3439a860b2b021b7436a8a4518e20d241fa87f5189e196488f934f28d23892638cc712b021b546d18d4718122e3e1939546948b2e343058a4526192e36acf8c71181256346d28b8d1ad6330c1248d0b2d12209440989cf052a1cb43ba873f064e182cac086dd0daa368caa38d47189a49bcb4c933522c218c25c6cc7118120c9c35a8d0b2b020154661871b04925a246708825105220846a388130ea6212436a812d171a2e3aacfcc090d8a182cac0862d2dca19ec6d2872d1e4a2722ac6c67b18115606ac08c08ab1703c499a5581810e1d0433d8da4aaff1c541539538aa8f09241669257299d3a062558e8098d3551c600832718d155ee12a8253006d3a06740807caae703fc0414b87863e2e1ca0a836f24dd55c603480970a9e218a65ec21118012f363c2865f08ad2de61088b79179a32f41248c68a32f1dd400b5005a28e16842d385912009426e09682b49d333a6425184bd1d35202e1f2880b1ff538ae34186f08fe338ac3f88e049e6f582c8434f018d8655fa607c0bb181e163464c96d11e6d321e1e0820f0c1a465c15595790c321ba45958a831e02426c643424b84962faaab6c2430e9d488e91190f4aa6f1c6ca9b54f3849e0d143018193278253cc99f88349af735ec8e1556b95be0a64583532b81ba036c1ff52f584864fd2956c03d26553ff6020807d2a3203fc7fe5011a5ea4ab274cd01109623a6290fc0f1243d55a626184a91d95558e4cc80ed239d52464df955705d91416a488504aabf529cacb520fa41e06c4b21555d862638327c2c31d131238327abcf571d3a05e47c255538e660fac70d507b8dde41eaa80d50115bd50fe385943eaa9316642cd84dc8f63159c3d8554786560ca45e2407580ea15e2120c2a7048155162378b9b0c59550e2e19144aa83571495b8e0caa7f505cae283b49ec73d8c214553dadca00dc12a89ca8c231b1430882530c6554e638795771b5d54d63069579282554ce3a4913caa631dc485e40bd817a007c02c89caaa5f1d24a56552d8e92424a239d33908e554ae3658f548bab17542f75529878e50ea824c58d209124c687092151261548623a9028a093588cb4842c185824122224c60d08914ace9598b9a84e308bc138504d8b1a1af43069269209a1404768426b869209ac1db551d8e362f5aa6fc46508f23b42916c3c12d1944ae1268c3692a31c644a85007a2560732449d1db11264e227b1d22d084d2b4e2348e732e4a15a4a6f4939878a50ea1a6c71306960d3483285a11272054a3c4d0070af1000e001878905863d8a123c24715720934569477f85ca1dfa681c0310696340aa8bcb63028e2b7a4cac825103e204c8d482d3132a5ccaa88c1952e6509be1a483df04de57d2a85c2e515f1541e3aa8759085d541680785eea503054494085a483173f340c555038bca37327a8c1511ea150fe3878713287d53de27e9724a9d32a247a6847702a2169aa73c65f19e153961a4936082930d24a6e83c102920fd450b54df89ce5ab22bec3c10af953761a483f526c106a61f881a8a4571d64ae54247849e091a8bfc34b00621ccc8ab942696c3179c5b04f058e660fd48bf4b798c3e2de201ccf050d46158401c4545822e15122ddc5bb2455009e1538026981b30345275449816a5122941c71320c9412e1ef904a92734a0c49c516fa29245bc9ce445d8d7e13f422e853ca9ab02dcabd54d3855225da9b3c59d03c5352e0d183ba977313f401b48e581ee2392037c4ff0d7e42ec037936717721d840d282a91a95532635f858d24ea13fc9c1898b034a2684224876724d953062bb9150a97b1afca0e54b982a245ea8e3c53b2c8936ce3b983c707ca05b40a48db30edd234e02088d29017202c8e353cd96b64f341578036a96300d4ac54c95a3823254b994b9d973a3e022c1c1a70b0605449409386a34b0964a55519589fe2aaa6ded4d9137e1f6a68dc7190d72) (ReplayFast.packedGroup 6 0x540c6e680291aca112409694251be61aa43a383c3076a0ee467887110692069ca1087531a7637a443b88292bfe13a487288b0889317e40148d650786363465186bd0c1a326c35a832909f21124953815709ce1b2c2c18dcd0ae21bc445a88bb104221cc42888b1080a11441e68633076a090cb528cf08b0713e422481570d9600a46b28ca319360f0c2fc8d8d24ea5a4c30c8de919e21d2438d87631eaa1ba42b48b3889f300a46b295030bbe49d46f44449852a33c438d85f91b1a00a46b28ca319360ca435a860d0d7a0f0c224884d118610143a483cd0b0637a2224c8131e6d070e1958c3680df0e7ca1f40298bf2363467881c300de00a469d83cf0a4e540c6e683c90e361d2c3599173244a1d4c8d48207225501be5d885f91b1a00a469d83cf089233c2014c06f1762179c0378bb1005237cc67883450e9613e46e686ad2b1913e603780291be633c41a2874b0d5244e40a18d612b1101be0148df3038633c41a2871b0bf236343a5806f0d5213e43a787532272090c4288c7489f3070c03783a1017600a43998aa10bbe37a460797230b1a4e0c68e8ed125f501bea8185f91b1a00a46f98dcd0d5a070c1e48cf10e361d2c3a98829107601bc9e5922480df00a46f98dcd0d5a33c43a585f91b1a1c6ca1188b50ea6214439985710a4a01bc27c4525879a1dbc365913d08061bc227cc6ad19e20d143a591390286558443a81c30eaa5a3c18180a10326254c84c8683052a401a037c2072a3630da014c52509f200a41e68cf10e361d2c037874f0ea6090c41d96c92285149e29381432382207c41091a910922e5c950452781760f249d481e1040e45b2292c4f900520fec1e68cf10bf236347ca8295106230da27ccbb100520f3467885f91b1a11264b18b42805333c438d85f91b1a1d2c01484491762149414a81571bde1ac4af683a3139911262fc8d8d038633c41a2871b0e960e8403784490e9e1d4c89c824310a2050c91d8dcd0ae252b489e85b1040e3d141814449805252743ab87330386474c55086b10d6637bc6e6860d2af2297c5ad84f908923b4401b871521c2427a014c73303862a8436c86db005214941e4806f0a4e1ac43598f951bde3734a5d8697055255e4036972508ca11aca6f80372b2e427c38a452783860f2436585f91b1a1b0467883450e361d2c3a78753284644e41218851116a050c91d8dcd0ae2401c378869706464b0c17b8def01421884293452599e20d143a58bb10d42238c9ab8193032a37a48269561227221d40a181bd0b1a4e1c2ee898b08a2139c2928dcca09b070c1d08aa10d621acc6f78dcd09f654d2471ccf10e361d2c41a883b235244a43a99173238246f43588dcd0286090c9bb40298db617e46c68cf10e361d2c14a904d22f22ec4af6820d0d6600a46e68193032a238c6f4517999e23e548a1824300de1d3a8a1c1c307921b04678871b0bf236343a5897705de0c8ca8190c0a09b0a5436d86cb03861b041d186a1139a401c7cac1c307921ccc2fc8aa10d621acc6f78dcd0c1a3e544bb94632af23b44abd8715239e427a803c1c3079233c438d874f2846090c45a897705de37347e2c32322f1273635085f91b1a1ccc0e18cf10e361d2c1d08aa1176227346f4904d1bde1ac43a788dd2d0a090c3f383231f89273667885f91b1a450c5a146a1a88a01be0e1950300de401a0e1ccf10bf2363464d947d1bde1ae44e691bd104a2084409878d10920ca48438f1f0e9e0b341698ce1080a0a5410381c31be6028469d83cd17621a8436585f30de11a86a4e87550eae5a3c35091f703bd51f6a3e8c9b19e21ad4ac0547daa0618d4a22c5e717614f2e1038c94a6ef53bc6f7512b905232525c2c6c71ca653545c245f98ee617e4a229588a00f177c6f448ab8b0e22aa743c29927964ddc77d4da38bce051ca21820b200d17e62fc8bb11936368c69d8e871b9a028c6788c37200b1ad48954e878bf22ec46d18d3b200a37bca3e874b0e8e35947438df2a8fb33c438c8c9b0d6a179c45e912928862d0a802cc9b0d6a17e45d885e71b4634ec361877319e24d9438d90051ac9509638d8cf0a2575a241248825102651f274ac71b117917e664d8cf10e3617e46e68da31a763a548958d65284a37bcb0083c722523e5c6f483e50b055096a128e94a257326c678871b0bf2373435d95031b4634ec802c74b117a44a4b448c369d2b326c678871b0bf2373435d9503078e368c69d8df3025a1d1c6b282992132064c72f8143200a07742d88207189517e664d85f91d2a1ad46d18d3b19e21c6c2498def139a58043a788291aca1d4c93a87491bd13a562fc8c9b1be633c438d8da31a761abc3a388bd2252124cb008dee8bf32a842ef8de92992177c6f487511b4634ec6f9812d1aca17e42498dee8bf3326c14c8cf10686163430189cd267e20d445485f9279526561a282492d3e0c9c35a89949b473a546d18d65225633c48e091290e361d2cad08c372b52540c45e55a9892619cc6f755a78d8a5072ad0d12b2b3f1a9ca0e4e95968644ac1e38da31aca1d2c0a18cf10e363a546f48ddd0b6e3294acf95a11b9a4d3456986b5193532962ef88dd289e22341038ca4ab43567c6e684750d6237baacfcda31aca1d2ca564e95ab3e540c6e68143270e451c6d18d6519e2171461b846f1bde1adc74a559f828616baac0d5810e9d))) (q (ReplayFast.packedGroup 6 0x45e03d903d01be045c25a9335206d045e24e807b207a2c5c81c849f2e0e40da054c7f90f5901ee08e8111022e40c47948eb5015201ec14990b080f7045c75a811b1ff20444794856900f6131481f87a91ec2154c47584e08aa71674a2e44e1897a40da03dc07b2082046c7fc871d0f321fbc3ca87a10f261f5405481171d6a046c7fc81111e52047481880f501ba13847b081bf1e7a4ca410a8b4f20320aec201902f27d208c481a83a1276249747e944e18d1a1e543d080a900f6410408b8eb502223ca408d8ff9023a40c42a9879b103a143c270883091c706dc0dd8fd302623fb2270c7950f423ad42708edb218e1a648178b4f037617647e94831823a045c66b80a9158520768ee804505760afc80c8eeb205d1e6e87584450f3620743ca87a100f6410408b8eb502363fe40888f29023a40c42bb8cd7127a40bc5a78a53036e100456045538f2a1e8408b8eb502223ca408e90312076154c81c8831098e335c81b8515263e3d4c02282bb057e187c80c8c19205d20c681d8553106240e22a9c79300f6410408b8eb500c60444794809102363fe408e90310a9e154a418c68d022e3ad408e9031052620c2438c8eb206d20c681f807b20824fb4522864b0e8a16d4609468d80f6410408b811b1ff20444794811d0ad2035c2d8871d0f523d8434684cd106240ec44590372d324c0428a8cd70046021ca268c069063046c7fc807b20821c748fc868c8f531e543d08e451c8e4e1484a96b48e3b07ac0c4468da0721e643f780a900f6410408b8eb500c6046c7fc81111e52047481880f50d1a153c81d876d050e40d47e9840325c11a363c980910aa724940c4c76d206902a608b8eb502363fe406d868c80f7045c75a81111e5200ec08d8ff901ea01ec0c4945d015201f42a8c97b030647d47b040a9831240e42a9811d20620c0408b8eb500c60444794809102363fe407a8793015221ac0f38fd28313062481f807b206e04748188301022e3ad403181111e5200ec08d8ff901be036c266871d21ea583c87584310b8e40ec2a88515211a13bc7e9887101521ea48588327263d1c7608b811b01be036c957897a8d272894346c97b0306238a0c4c0f5023a045c0888f2902363fe403d90371d6a00ec25d848910621e543d08189206203740548fd303761c745a780a50cc240ec81782bb1ec24d5402e869b0d2618b49cf40a98f2a1e843c9807b206e04748188301022e3ad403181111e5200ec048811b1ff203d44b1892510d640d40f48f9d026e02a428a903b0bb21a340da81b7169e0ec481740a98152029c15f81b727ee40ba4b1c5512076176487f48318f2a1e8481890191e7a01149268f610a2a06dc0dd903b1fa604c49f3407b91d640e42a9811d20620c0408b8eb500c60444794803b0122046c7fc80f501b620c4a4d87970526269403d897b11c746ac7b048bb8b3a3d82418c11b1ff21fe60f381e90e073f4c8da8f9c8d4348cc79246978e324e6a345c7711dc50b361668f0b102101b614e8e1700d91a0e0f082952b6518068e0881f23520d141e4897725160a5419183a90592064c1038cc68a4f0f3c29345f993b249f401b4583a4ea04b22b7c6a913bd119630293268387070c9d483c9198e04c404d89cb03864ea41e48cc70262026c587957a8387070c2b7814f08ca1834abc96ff2af6534c01b446588ca53da2b7c1c32dfe326223cc5732d5911260a28d8f1a7a0f3c6b341c397b602ec1e487cf294e070c9318b0f0a1a5b94a9e81a50bda07843b28999044204cc6499462838701b408d806d2e4a11ac2c040d1841a21443f48409261e564a014c0d11bd21d24678871b0892070c5d880291aca17e46c68aa108f216c427c8dcd0b0617e46c681c3176233c438d80d11bd211e42d8952c88f311240e180291aca2a8423c8dcd0ade160e35486b11be6321c6f7456f8bf2070c5d880d11bd2178c3a48cf10e3611246c680291aca235caf69131079a15bc0c991db1bb915be54483c1296a4a0c72144798bf236340e18bb1041a03446f485e319e21c6c35985712a65034667884490bf236340e18bb10052359423c8dcd25e61acc06885b1228e4e5c0a196612ace064c3488d3881a311e46e6844900523594678871b03862ec42fc8d8d01a2588c3fc8df30e8e13e6359924481a3070c23c92f31b9a2ec42fc8d8d09f20f3406844f9889200a46b284791b9a1acc678871b03862ec42fc8d8d15421bac01a8033236e36dc2b78579041a53f410e8e3288f317e46c6844900523594678871b03862ec41078df30e8e1aa4af683cd08f216c484944798b1a2a2483286ea8893070c5d885e7186e326c0e18bb10bf2363419284491b4e2d0a224cc9b19e21c6c42488212d3e1bfca254361834e1a420e1ce5908f237342b884f906c200a46b28449025a070c14a94251be61aa42c194391bd1160e3a388dd10ee13a4b698601153511e627c836100523594224812d284a37cc35487470bf236345508cf1113a1d4c23c8849105249ac69d44f980523594224812d201a540a1b0c5f91b1a00a46b28449025a30dc1958cf10486070c14a94251be61aa43a38361113a1d4c46b83cd109220a444184092bfe0d741ab82071a76050c38192bb27522a0434541c380523594224812d201a17e42248cf1038637cc35487471b1a540c7da84f8838717e40e18d8c89f3) (q (ReplayFast.packedGroup 6 0x88409c811702e650fc2d2413daaa627ea09cc0731ff200340fa822103de40d41f589fa822f100475a81030126045c31192f1206a40c417f8cd72fbd045e02d800d243614ec80c940f275e0b848188ebd13ca40ba085c561009b1b3c8204045a32600aa012c02b232600ac0398ff9004a3d840eb800d22d5009675a80731ff205e47ce92ed00660094bad8052804b01cc7fc8eb502f23e740fa8173004a50fc97f8052805701340158f9d008a40dc0af8eb4809b011481b800d085900ae3cd80731ff247b47b0804d1d6a061c015903f0b8a07d409c817280a71b8c820404d80e63fe40fa816f003e0132015c49d022e40e40398ff923da3d8479491b51fa606f43cd81f502de00ac0b9800d04e6014c81d810b1e6a195c0148139a616062a029c5130ff619a4029411780e63fe48f68f61008a40dc95284c9099640fc0c38eb482170c542b0924281c740fc0c0818723da3d82029c03b2f0e1e543d080fd014e06dc10d4045801a011424e84b7011a3ad2022cf290a3611442b480731ff2014c022811701c64b0408591ce822f01cc7fc8eb500c64b0408b956300e63fe420e842305764c443cf903501ae04e482e82db0eb504e681a80fd012221ac0f881ef0e05045e0398ff9258240d406b8eb500c603f4048800d022e06dc94f879f10a60ce490a82f9061e0c54435902f208207c40f790591f3a3f4c81d813705064ed208bc0731ff20034773410ba06a026c04e809f1d763f4c817853f0746280a022c0531d6a40c4794810b0a361e8c43788c1008a1b9c15d82bf2032410481782311dd60c6c159903b0cfe5e02085d03112c63ad2029cf29009a014c02890191ec2188428d804723d201cc7fc87a3253e06dc0de81f31fa5035e2a69097208101ce00680731d6a035c7ce817724123d82026c00d21b9006688693f9203240bc02686210452006206bc0731d6a003496791f080f7464c794407380e6081c1c4402582724bb2006c0d7022e01ec81e89cb1ff2047c0069037127a3ad44188ffd00821e4c3ca87d50f4204f47e98025253e419c1bf8f28804b009479489cb1ff204f47e981b91ec2015c06b81330216054a09ec00d206e045c03d89cb127a20c475a8ffd0f26214c08580d7207a036c09e81b127ce2072012c00d206e045c03d89cb127a20c475a8ffd0f26214c0858ff901ae40f406d81bb004a3f4c81d813d0362171c90e410b801a40dc4e58ff9022e01ec81e82fb1fa6138408a810b20623ca48ce80470a36454437390410eda40d4212840305fe288c6b4908d0bea152c81f84d12071138617d8fd3036e003481b80d713963fe408f811700f640f475a88311ffa010496c879320ce3ca43ea837f821e40c420190ff206a171c1bf83d7833204ac7ce42fb836e003481b80d713963fe408f87110e1a1c4c08b807b207a03d406e84e11d6a20c40318ffd25b21e5c794810f07ae02bc058903124f2522c817903b0a920bea270c00d206e035c4e58ff9023e1c44386807b207a03d406d8115021640c479480470a361fb437390410eda40d417f856b1cda154c8c4400d81ae272c7fc811f022e01ec81e80f5001a3ad408a810b20623ca404884e1207e222c26b903900d2152c34687a911763d840ed80430fda02943cf855110d640d4180897a9177135ca3a47a993963fe40068eb502163ca4270903f0d1a135c44580d70e221c3408b865918351a360df88ba89c3272c3d48ff8823f07ac0f4903506fe3e72006c9cb1ff201ec81e800d0bea40fa012c1bf0d1900364e58ff911c63e740f480731062018c06b807b207a03d444590390a96047c087903109c21e5c17d902f047a009404b809320763f4c09e800c804b01cc4e58ff9111640e408f810f2062018c4718f9d03d201ec81e854b106213843cb88e9206a00944bdc76d2081138603984e091d301cc4e58ff9111640e408f810f206201ec81e854b1062018c492879309c1238e06b813923e120c64e580d70e221c3406d8e6d12f5057e0af8180903b171c40e47ed81ae1c44386871301ba0aec15f87ec903b487481d47eda4f240ba270ceb5022e2894ab98f29021e335a0afc1791175035e06b80df01ba13840af903f0f5301ec349c5f520791a364718f6082bf24f40af451f98e2115a0afc83102be40e406f80dd01ae047c270cff91c6a20720cdc8e927d1047e7948eb5007601ec08b82070d26047c1c487a30fb21fb44378323144a1e4c048807b207a152c03480f51c8a17cc87f85c709c2144c28f903b0bb23f4c0dd81e7042a066c43583d12999138607a80db270a029c52584e08aa30f342018925084a287a1ebc10d1ff2043c818810b1d6a01ec81e90390a9601a408b80f501be03740208f3f00fa18dc3c9879710a61b9c820876d0dc240d433f81eb2f5a3edc817869920750e267fc85511d69057e03d903d0f52037c445807b207a1a3481881191ff21b8c820815f0ece5b020afd03700f640f428d80a101b64bfc32589cd0a7e43fc88b86d50eda171c2eb814507123f4c6df94871a3e0f5c0af8f9c939b466c87e977a9397046440e49638f2e1fe249ec11510391a4e0398207022e036c3cb86929063043c40ec68d20611fe61498f4e8f533ca4087879b8dde40c2346c07b0dde40f208bc07b207a037c24e8117207e12cc2539037252640e22a9c0651f3913867b088e32075) (ReplayFast.packedGroup 6 0x64255810300fa1e548b8814d02425b9401b41f380b60034111817b802a05ec7949659233600542d041bba7a2353a0bdc17b050e3f4a0bdc2a31ff200547b081bf01ca40fc0bd820303e61eec0dd4389801a5dd2151c0150546196c2d342a3802a3d8407281bd01fb13cc7e940e5802a3d841c4903d002a3d84021801907ae40fc1ff82a301ca3ad43dc8a2481cb0f441ff80151ec2010c00c80fd0a1e05343db87d5087e00547b0895f14d63ea47e985c70ef2527c7fc81ef01ca40d207ed03d01fa00547b08043003225aa151c4a7054640e21ffd03d01fa00547b08043003240ec289896a87af40f407e80151ec2010c00c83d71d6a0ffc81d923d27b10ffe1eb8eb507a240f407e80151ec2010c050801906fe40e43dc8e8087af4a741e8d03d002a3d840218019206e4a7c3d187bb0747053400a8f610713048c092870286ff1324875430f8a520b6a17dc0151ec23f4c0de8eb50032003481b92d9207a15542bf42db8aaa00342bf41bb802a3d840dc812500324f4c0dd4283a70a3ca20f9c0151ec204940f387d90332171c2aa85ee82f7079c00a8f61024a3e740f98eb501fe05ec33087d9206e06642e390c683e700547ce8f61024a0064864903727a61edc3e08f592f5240e20e7c105246d06ee32d903681c350d400686ef0dc640c4070904083171344046418791c209cc66b8ad0830326ac3ed976a808301042444179a1923ad20b1c1ed00321f043ea886b23024f5c17c83d506be0e841ff903482bf132c952413da19240da07bca2501ee4b5209ac559008240e4a1a80650032003407f81e914ca47ec79f87931e6a1f54435876d05f240d407983d103fe4f5c7e941019d6a00640408a2519ae5d648d08f288107159c07940738ac60a1c0ff97972075002623f8eb5003246643cb8a2500fa020c794800919ae5d644628f35062a4742012d081155900560809039002a10f403992a2802b009481e8015207e040481c93970269040600a903f004a40f4253807302be2912039d435002a40fc012903d001a01cc09e81010996138c24885f51ff207e411094ff0e6246e2080c015207e009481e8019207204040afc5a923ea3e7209ed03f207a4e5c26d81358bea44447fc4073802a40fc012903d0032452423488a1235a1c2c81b84e50e8a01147398073203244343cd40738c422744a804015804a40f4006859d0b3240dc039850f002a482475a412b8cbe19945a04015802a006402095190f2a215ca8a845508b640e421884352076027c4d586e30c42410480c93010c963bc200ac00d093e12dc81c80151d6901ce0398025207a0064080c571164501ce2ce9037004a40f400c8073093a040481c8433025604d475a80412a1e546209ac00d241104ae2ce9037020240e400685170a36144428c8f290a42015c2608ff9036e074c7e9812b21ba3ad2095c1e700323914a8c87930faa47d47ce85ab216a29e2080c5c3093a167481b8599003200342688eb500825464a1a87930f2a1f5442b81010a361444794903b0a42015c26090cf088a577c4d58ff9036e074c0a785c7295e3f4c0b881e707ad040600c8b2d0cde116a071d5190a2210d4a874073804a40f400c8f42804b009401dc00d005715642bf4025804a00ec81c88eb206e167c9cb870b0e2641bc8628eb50082127438587130e1e40fc28790e31ff2122401587950a56215c81d843508a900ee0128a89207e143c00c8073206e4e5c2508433007615d42f781e503fe080c7e98f9d025616a40b187c30f96215c42284530cde1702039c47508d2009481f84ad010d009628780191f12167475a903700820094039903928ba545442e879d144a01f4794810122fa40c2039c4cd0aae565a012d0371f123ad400680251ff100ee94b9039094229142d48f9d0406583a015c575093a40fc287804109121e5442b951508aa40e421a96c120762a8caec869929b1009607f802500563e1ca2e402b81fe0094020801900fa1e5442b951508aa40e42189296804b010400c849d099a01f4a899038803301cc7fc802b1d6a038c0398ff9001a45ac0398ff9004a40f400c8f2900563ad401d80f7001a06dc09a955f0b0215e407885470aae15542ad850f207240ec05384390f3e214c278867f28b62f6c84d413991d640e209ac025207a134c81b84cd207210cc24e81b700e63fe400c8f2900563ad409c87f92062558c09a8fd3039e3d840bc813d1f3904e600c8f2900563ad401d80f7004a40f400687930f2a217c3d093b7014e4104287855b0afd04d6a1a903900323ca40158eb501ee0244012903d00e63fe4ab192c1042e40d403b81ef20823cd41868fa68057009481e89dd00e63fe4015920d1ec101160a981350b3d00ae012903d2192201a00cc025207a01cc7fc802b03ae006405b80451d6a5214873939c808b009481e80731ff200ac0eb8f6102f201147ce401980e63fe401581d71ec2006475a81791f3a009481e8045827a3e3200cc0731ff200ac0e88fd30126075c7b08125004a40f40069485009e432424e84cf206e40e40348433003240c42bf855b0dca4102015c0731ff2003410d807303f23fe2012c02b232601cc7fc800d004a086c0fa8f9d043a00ac75a81791ec214845ed9164804b009481c854b00d200ac2b480731ff200340eb81d11ec23f4c0228eb5162e05e401e8f9d03ea)))) (q (q (ReplayFast.packedGroup 6 0x6e4acc8fd280a7002400a84ec808301ec81d8435002a3d840258f0708aa1884287833f2031004e004903f00f640ec00a8f61001a081402985591c5240bc0099037009610d40398eb500c612ec07f80410f261e543cb885310ae115428a8f290132385482092bf281a079c0f485c71fa63e740da813707e205c2039c0151ec2004c81b807b20760064006807320824aac70a8f290136145480d80a5824a3f4a039c0151ec2004c81b804b040a003402985591c5240bc103807b20760c1c0398e13013602647e981db1d1e3ca44738515211901ce37290308027014c0bc8053001240fc00984af0271004e07f80151ec200f4102800d00a61564714902f001240fc24487950f42004c79481bf014a2d3c15d903106264c12009c79522e21e4c401879701fe00547b0803d00c6081400685591c5240bc1e6807b2076006404c91c51f0638548368e13057606dc820945b05f240c414f92bf05424ee400981e72519014e81e800d01ee3ca404c8e1500a5013681f849d0966129c81b92a5207100260398009009a03f407b810b162d03f600480a9801a435a026c009002a3d8400c800d015203f475a803d01fe01f43ca87a1009a15642bd850f0a6e0a0a026c019002a3d8407e8eb5007a03fc03e87930faa1f0403d903b00e640e42a78069012e03dc794811f1f3a048c0f4816110d601340ff82051fa640d41ea925c823f02a407b8f2900b602640048a4500e640e403d903b0a9e10e400c80151ec203f475a803d01fe01f43c9885f090e1c9403485b1012e00347228e47040601340f3811f03d63f4c81a8137276a38541c19041244218fc01b82250eee049c09487071299013604c807b2076153c21c885f090e01a404b800d10d60be40798567009903f60548009001a5d5207bc0151ec206fc07240a9801a02a42ac80090b0102a603d903b00e640e42a78439001240dc07b80fd090e01a404b903d020e14440548637002a3d84025807b20760be436790410ace1b8433f80870c3e41aa085d4851e5103f6004807b207601cc81c843910c203de42b80151ec2012c03d903b001a03dc81e85590af6143c28f40f790ae144428f400981ee127403d903b00e640e421c854f00d2025c00a8f610032003426984d7207a3ad4083803d00fa50d400487930fb2217c3e084871e6a385481a81eb124a5eb4817889903fe080c7e98f9d024a06e492e8a651e1e058207bc49d00f640ec03990390a9e01a404b80151ec20064006903701ee156426c8eb501fe3cfc8fd94351e6a1e4c38e886b05f203cc0ff82031fa63e740dc813481ef01cc81b903d093a40e407b8fd303fe50d400686ef0dc640c47fb904081ef50d403d903b207a144408380151ec2012c21c854f00d2025c00681250372039479486ef0dc603dc818904120320c5470a88f10c4240d442a906b100a1ddc33f902f044a0b6415940f7801a1bbc371903120820c548e4407380f640ec04b80151ec20064006888b206e012c21a80f7207a041c2a4851101fa12742688eb52a32549c3c986210faa214c80c84f100e61bbc33f8fd30ce640c470e812503ce49744d287b5053640ba07ec56321ea111c00a888b0b4903de2b1920480f700547b0817b00f63fe40858f29037e03948fc810b1e5201ec7fc80151ec206fc07280fd206e012c0bd801905b6143c4ee8eb528ba03da085c10b207201ec7fc817b002a3d848758181093a13444d58fd31d6a23342e387db2211042e03d8ff9021614b481e850f002a3d8407e9037050e3f4c04981e7030e06642af809f001a0be40798205206a0c3482e82ff208240c434c82d9188e0aca0ccc0151ec201ec7fc82871fa6079c049855f021614b481e850f01fa40dc04f800d1ce607741e1818705f203cc1029035061a417482086992159061e24f854b086601a4083804b10d6218c42a91991799042e16d903d00f63fe40bd80151ec2042c0c39039219e43aca4585c709a23f4c4668eb4830f061c75a9069263a01ec00a82870605061e16d903d0a9603f481b843300d2042c03d8ff9020e00547b0804b09ce00647228e472a323cfc3c9885f0faa200439285f3050e3f4c049812503ce06e446d819924ba1ddc8478587068a181c897410b81fa40dc24e849f21d640e203dc00d037a3ca403d85550a5a15fa03dc00d00f60a7206bc5c70a1901ee0068019013e40f403d810b207215744d581871f3a03f481b8eb52a321e5c076903d1d6a040c031800d03de40d40f881f301ae38dcbd6902e83e71e6c81e41efa07a0c84029418783ea05cc921818728ae3aca085c01901fa40dc03d8eb52a321e4c42f87970206018c006878503e63e7411181f502e63f4c049810b03de40d41fd829c8217152c04f800d10c60be408580f283e7152c00c80fd206e01ec75a95190f2e040c031800d050e0a747e982f9012607b4431407b80f606f607e817b002a3d842798fd3037a03944ee81f3093a43aca2e41f3802a05ec07e8f6109e63f4c0de80e513ba3ad481b804b003203dc28782fa81fb00547b081f31e520c3c07281bf037a03f47fc4223826e4bb20f9c17b002a3d8400c800d0a62016c05f81b703e63ad401e8223093a134c81e810300fa1e548b883a2844700342988223207a15542bd4223801a14c4a07805b017e10fc77680151ec207cc75a803d036e05ec1bf9039013e) (q (ReplayFast.packedGroup 6 0x5f47f84015801a0f1c10c8773085e005c1f58ea1175a51cc1cd400d8ee65c0c2f685eb0d7e0f1c85980f32e3200ac00c8e0d0e561b2c18f8dcb002a0034904919303c254242ec8b4b0a7d00662f585ed2e0642cc3b980f32e320062015c5eb0bda5c0c079877321665c6400c85eb0bda5c0c079877321665c6435f86c7092638343458fc10d9600ac6188bf3178a30bc5eb936b1a8e199c0a1973f010d00ae015865f17b100ae36394950056197c5e3402b8d7e093c1ab8825114a00ac06a865f186900ae32f8bf48033124c72c401589260f1c3b990a504b1004e3b994c2801b3a8448d800d05260a3c758400d9d820a44813400b8eb21d5440d95068013411c31e9082800300247fc800b206e000400984c7207a07e4070400b8026127400a8f6100163ad401e800100123fe403d903b0032038c81e8557001a1e54512808102023ca466b93c725dd003600a8f610032002c75a807b207610d4009803d093a00fc80c80091ff2003442b917108aa143c28a8f292be206dc0e880a527a5004e00980a92079004e03d903b002640dc21a800b1d6a006408184b70a2231c4a934013a54a0002005c0010712002c00a85a680170004006818a800300247fc800103ea05cc0048ff9001a554c1104001a07200247fc800d1f3a002c00085a9207e45ac0db91931e5227740724001a07201ec81d8f9d0002004c3e1886d1496171c3e487ff0f421f5c0048ff9001a07e40158899205e00bc01d876d206a01047e981b1229e007c01983bf0dd10106182840103da4b12017c1b7008200bc7e94041836e00247fc80151ec2026c0e890971e5240c402180fb014d00be0048ff903f2003444c902f002a3d8409192b9031100ae81c807b207610e42a78f9d000200ac24680130f8621b4278860514961f243ff8485093a002c00a8f61024601a404b800d1c8a391c820945b0da219043409241203201243bd822b005e172c7e9403b80123fe40fc800d043d00be034807b2076025c00a8f61024610e4024877b044a00247fc81f90a9e21b4278867f1496171c24e800d005e40d40f8803b043e00547b0804922e21e840048ff9003206dc0e8814b1e520914055403b88020f641d089af2dbd00be1d89614802701ec81d90391f3a00040158485093a10e42a7800b002a3d84091806900123fe404b8019001a3a7c0b28ab32a4a07941af8fd3206a490480c8049002613c4437877d044a08a48178385276638fc18c83b12762105420684170bd61dac0d98fcb05c20762009c00d013638540048ff900f619fc009402b802a3d8403d903b0872153c0048ff900320034430886510da1f1c27881651566549433f835f1fa640d404d8e150027516c1c293b30762105c3b582b88017004c75a800100123fe4005849d24ca2c5a005c0091ff207e400a8f61007a01ec81d90390872153c00c802b207a040c03e879310be214c5148a4b001613c2015d03900123fe403d903b0032438c01d85c70a6e292c794886f0f2e2892009c0151ec23ad401e800100f640ec81c843900123fe400c903728ba004c81e90e30b8e292c43791990f2e216451480810cc6115a009c0091ff207e403d903b0a9e0064a8c81030f263cfc4298fb7243a002e36685c72d2e4102000cf9d001a143c000802b2079000628780151ec2048c03d903b207210e403480091ff2025c00c800d0a261444794903700b63bdca078ef3036e3f4c0f6800b0206042475a903121b60b64171903f205e40642d4800104520baa005c1ed207200247fc807b2076002c8c8957105f207e470c856720820c04183903105b240ba005c1ed0ad200547b0807b207640e42a7806900123fe404b80191d3e16a481f81f921b63ad458b803d00fa045c0b18792801301ec81d80090a9e152481c903d00a621c2004c0090016004c026903c8027002481f800b098a3ad409e8009207e12e4005c0732082004c81a81eb001240fc03d903b012e00547b0800d00163ad401e80ff0912018c3ca879905fe41743d087ef2062226407b81ff1e5217d47e982d9207a06e433091c5206d002e0399041002640d4004903f00f640ec00a8f61001a013c005804105fe41748188899070207fc80c8fd3024a06e401790c9206e188421a81851e0e21743df402f80121a4c81f400b801201ec81d8065001601a47ce9039005e40f40af90370a22012a017c0692072005447584cf005e4a5a027c5670012005408380f9020a40f47949031290a4e749ff404180e64104009903503d6002481f807b2076025c00a8f61001a218c3d6886b10b21e843f580f71e52013c02081b7017e143c2fa8089207a430c26a9039086e40da020c1eb00f640ec04b87ad0f4221ac3f580f71e52218c42c8019039e17d4818903d177e1354020903681ef07ac00a8f61003206fc07b9329039e085415d903108023e3a039c013206a07ac004903f00f640ec04b80151ec20c34029903700e63ca402180f901ee042c0bc806380c603f2085c0731e5203dc0299037001240fc47584ad207101ce029903700120034039849d009a40f42ac925880e7004c81a830d03d6002481f807b2076025c00a8f6100e63ad4031803d01fe03f68b3848880e7014c81b8009207e00342fa903d0ab214dc26a857a809701ec81d8435002a3d84025801908aa215442d88530f7a13bc0a685c7036e) (ReplayFast.packedGroup 6 0x508c4288d5f01ee361c2048ff506461bfcb67920106ad03de1e087731fea056cb6740638e660f044f640178b62005c3a496dc802f1d242e181270b62005c105821116de32fca568cd909264e9200bc2070e92049c2e185b10416084400b90d500c603dc6c08ad3295a35f207bc773283a2f6c0ad816502f203dc6ab41798bbe1d241a29561227221d40a18ca503c61c14a448dbe81ef03dc2b88d5482cb059407788b881ef5ab427a819303be0b9c07b4063841643543a48b8b0ee64294a568b9e802f049c10885df0416081c2e185b1002e379c2c3952f173e018c8bb40178b8616c400b83c302f205ec0c0d04b25bd05ee2ef87491b0222f4b088ca482f304b42e1824325d239e200bc5df0e92170c2d888bd2252005c0bc8243269e11bc0bd943106f505ee3ac83c70c6628fc5cd41798bbe1d2445e91292bfe05e41e38d0682f3177c3a488bd225257fc6948cf9110a329200bc5c3002e31b46a194cf1809005e3b9950507d6485400b4165ac7254141cd40a5838606840528e5312ee0fdc12e823305e1058e3b1869e82c3296c0e640a7814e31620afc3c502b50536ae696aa829722946c8413d8cfe1c6c59d80ff0273161c85a4135849a2b42093c5b10b86045c0938b2d141a22542f286b32b720334045871b2a7e2c1c09c952f167604d47a8859d147504d608b85c3024e2cb42d8808b0e360334adc81392a5e2cec3598a0d112a1794a9f8b07104204d4a8089e106b904e63598a0d112a1794a9f8b070e3604e45a283612a5e2cea09cc6b30bca1c6c09bc747240d04d606681350c221b14144413593ea04b2093c0cd022e170c09386351681049e2e180cd08d2022c08b8b350b62187c38c86b1024e2cec3a485870bbe2b4ca809207216a1d4c2b484e710524cdc1ae81431949049e358810b168a17b409a812d024d04d62f681b721aa5c947398bdb017617648d381de824f022c58383450c06163430f8adf2ad65404a79933f0bba22a4b2540cd824e163408b85c3019a2d0438c9213156e2cd449585b1026a2b7c09b8b4502722cb4adc80e3018a2834a568e0f112a225c37c86fd0bda17ac99884d909a621cc43f85ad01e637d470586fb0a9e03d432f8f3e8273170c2348a270b5d04de56f8b410d621c643a38df9240e44a4adc85af0286022ca80835c826b045c2e180cd16821c642d88135168a1d1c09b94ad165904de08b85c30b622adc0668b41026a2d1435887190e8e424c5ed8b12826b049c08b85c3019a2d043588719242616c43608135160e1d2c90385692b7211a488c41359682197c3e28028824f045c2e18b3b022e170c55b8b350b0e03345a086b10e320b4458385b12a5a2c4c3a4921311ae42d4903913109ce15a4adc91db08d2064c29e91e70d7e2cca066c1170b86484c55b8b35125616c423780cd16761d242c3808b0e3652b4596950b024e050c03186a90d6a2d1456f819d2af6442c0988fbf15062c1a031c749216a018c9034127822e170c2d88749295a494459640cd88de045c2e19213270e050c066889511362084045871b06ba090c0ce8b450e8e55f2066c46f270e163408b85c3242616c409396230116054c38d8131141a177459684e72b3600a406693471689049e23793870b1a045c2e192130b6233540ce8029168a1aa40938b072852139c89a88a52ac2022a093c19d168a1aa43a393870286484c0938afd1cbe022a093d213156e022c1a486050d9a1c6c2b782952e12313458941258d660c2208bc67b0cde041c565410988de27d2081c60d24c640b464c408b81162bac08b8af10ee2539c33881088117040c578972b01162b8c3338aec81175cac04541238ee6538a045cae3286e182c2bc874102461144a3586310d8a022c53991612d31048e573943715ca17948a68ae30ada1d0436e9253167e33cc2bc86b30e5a23fc12d8ae90bda047c72d9206823f182c934847b08ce2724b598d39165608e42fc8ea4822f19d455d410ba8da16349c3805b131504268aa8ae28207040c083c46f2695041602e8044820719e4571410182ee3a2a07fd3e3168903f6b23862e81f70a1473340f986922dc207bd3f11acd039e307863281cb45848f1954e81c72cb45058ab681c30f8ca7040bfa0c2418c7b292ad1d7d02ae61d8bcb176e093c5f3403b848e00ea054cc6b1365029e1258d36814b2bdc044c2a51709020645b96950b4901f645b969516cd01ee35e936480e755a483e84b11d99013e9d1804e80d31834069825304aa5c34281803680cb0efc15283e10771018e2b484e72239016e02b813103a6054a029c2670001013e30586bd27d64fa4317404d80c2170c23e4015a4520052025c3c901761a0c4bb404399d63d72020c3f51ef500fe38d80e6807b3b94416953a80772b745758249159500be01782730cf619bc6008be718d21c8c5658c210b7232f48e5402f866e09649088e79073e4082006c00d283900563b983392166315a006c58d09261b1c35f87731dc6003489183c7043202c4b8180dd005e096400a803b056a17b41e381e30286064c3b985d9276a14fc7018017079a00f45e98abb17963d245da403da92a0d6440f882b23520e9c5ef8abf226e2fba01dd123016203743b983eb1fde1764708853e805f00ac855943b2ec22e1a015c27d0e62525a00ac00d224602c400a811d0bb214fa00ccf911d4e))) (q (ReplayFast.packedGroup 6 0x2bca183c66f160d0c1609385c4808b01142d341e5823e009433d8b20824b08cca7d4025804a2c7c04392530612047a012c125004a3eec08f8087004a2bd40f2830715ae0c9c35481250eea0c1404582492a8e5a2457f882526ca204c3c686c30de2147458a41e583ca021a012c125023e0c1c56b8f9b1612022c38d8d0b004a2bfa0f2c1250d961b340f24307860e0c36a17808685bf08cc16f4307823e0c1c184c66916390c1e043890f0d8a5b94a35830726460e52183d1170249009608f8b0915ae19fc0968aad004a2db4b0c43058d5e047c09280551f36022c01f8af483cb1d0458e41378c160792092c67f028a2c8208fc11f0ee2045c565865f159a455433881e6823f045c565866f15a1045e56381170ee21cac182972b03ce15cc092808b0e36369447c8891159217b4824813724a6332c2f5811f19a904de08b972b060e079a092c1170ee21cac5548ac7060a5cac0f38573024a022c38d8309158a15e409b8acf24a6398c56684811cba52b209bc1172e56079c2b9808b0e36179c09281368613045cb9581e70d8611d4a3583078cce2b32182c8f90d661aa435a8ac5159e040c55c4125822e5cac0f385b3158d045e2df8ad101164fd41218117024a2b1208bcad101160c144648821022d0c1639d872304e62af208bd55b08ea169c08b85c48603183499742fd87864bf40d382fd087e3ea434893ba85fb4e042c14007800e293a034d6ff00d102a6b5780a885f75544a4842f98792512214dc5e105350bc61e493f285d71aeca0042e7a66652c208dc11b25c90b8e30b8f3885bf182c96142db8f9e3262168c9fd27dd0b168458726800f1b5c00342b5813a50b2151c61f22250806a1b820085431c24969429f8e6a4c9214dc6ad2da50a2635a937885071794a1042558bce0b0c16296808497051c2f3966483cf01ec1418bfb0eea2b0c12a8bed148a092c4b8872b010e36947e0941d09262ef42bc8be113f61af4603857102ba304413081e685072f3c561825517da2914125807b00aa37ec5f0872f010e36945de82831816362482482890bca35ec603428980f609545f68a45158637ec5f0872f179e021c1258da500aa2ef41418c0b209216dc38d91251042508c8e086bb028653bc60342838b6e1c6c2ef912528de3b5c41082c52379096e35e949284ab092c03d8771010e369488f949284972d3403d824b179e09548a2825a84ab092c03d872b169a16c412a88f517da2b0c5e783450e36179c02a820b028e312c89c8c070d6a2f6c5de425584962f3c5a6807b0726096a125cb4d010e092c5fd821d2a4208342f3807b0ee21cac02a8c070af215c43598e312bda227445a852484972d341218bcf0496095412dcb8117c1095638d807b00aa0e4c5618bfb028e08241ae88271052208444d88490812179c2fd86ed0ea5092e88b807a848b055c14a908680f701ec0a28c1280f7304c03d824302ff4fd4043407b979e304c1398be12bfe28d440f8821105621249138c1304e601ec5f693f50c1a1af407e94f50f8a478c9f5407b98262f84391807b17f60f3c1b4840702fe2b0a03dc08700f653d463f804e80f72f3c60982452956090c03d8bed180e304435685e50e9d01ee60981450ee601ec043424788ea4d2a122cc13010e1b0ca7a81450e62303211cc635010d08ce54991610d8a5bf2115cd75065231ea112c6b50d6631ec0e18d9a84470f0c1da4215869e43620f9c60525cd07be1f28d6a83db0e4c49c41eb87e253920f4c1c3190d05263b8872b0291079e14c8fa483cb1cb44e48630809f1b543988013009d073e230946a837b0f1c3b98fef085607e45aa41b58b1a4e1ca3682df03a6262a0cec4fb2825066635a88dc831740747bd41899c4a5a9a034c069019d061ea42808d2e0e15120c2d1c303030e7c033417b8cce27145d54165a6ba2e9207bcd991a8a31bc5c78cc081ab355c583815d19f102960a280288067084462540178b86049c00b8033041608445d48d870ee60f1ca0e81652cb61b1c07b84931dc649c464888251bca357c6f580a51026229406a41658b86005c093803304162ea41088d87040e0594a178179ade637920b2c5c319d23244052874f0302357a052c5c32d4500ce2e1801719d216c40198c91014a370c49a8c4b112a1bfcb67882106ae090c12792e91bc902962e1801719d200cc6488f9f1baa049c2d880a501ee20944108813114a212478f8d870ee6124c1e38ee31bca49c46af8deb01ab4d0c06a40f78b8633a46488f9f08d22a348de83572bfe0d746af83411a62050c1e1812d019205b4a34904b15f2530411094b928590296674964f1752051c0c68d31289e1bfcb67907506b23c8441091251b0d00ce2e1801719d2375409385b101ee11a43638bdb02ca05e40bd80332c9e2ea4a858753028e572c3f4960680670f04363850f1baa2a3424e81b71ce602ecb92918b09b211b40198431014a331c91692551a620e640ae8f031f562394744417b8b8633a43638469024e357c1a28185038639ccb9294c1231615d4a5880bb07921b1c4bb959d2b0d05e66748bdb1b0e05e46af817b048606746f2824d18590616b2782fd175105ee8de88211092546c616417999d253743e28d310052063432f8ba9194637920b2cbdb1baa5b3c83a94dd1a620e64040898481ef33a4b2d8dc30ae224d444a889f1042) (q (ReplayFast.packedGroup 6 0x414213cc7710e56025c04880951e5e2c2c13082791c1a389c8578e2324d909e63958091012e02547978b0b070a29220adc36102b613140498091012a09e40ff820516163c34ad18e0c84f3056c1b084c52db61cac5859159278a389c01887150bde024404b80951e5e03c42b38563142a09e447743618d16056c26283610e56157c284850505560de41d781fa86f30de46518d9529022e321b0c4c50122056c04b80951e5e2c2c1d8947e84f33cec13c8f2a82b713141e480930122056c0d383611616077c34595df1e2a529cb3d96b11e323c4c9cb849f0b863694043415b898a0f242c6872b0ee2056c15c81fb050e4152262c3c90126025c04a80bb098a1dc426784d50eb6056c170887912c23f84493855f1a723f8c51c8fdd0286145c1a38a0089ab1dc426280bb0792024c04b80952176056c17085091fc1133e04784c50ee2133c05783c90bda524c268c2e10bd60ee41fb80f2899f023c1e480b5015e132c3b880bb0126025c04a85091fc20b8485d44cb95060aac1a883b907f206ea264c9f7133626d2262c77103a2074c05d83c925364ac43ad82e1098a132477685a5270e163c28544c98af2025c04a900120a217cc43c44c58b860b8426285a7228e59ba262c097012a400482985f110f11306409828885f30be42e944799336275217cc58714f506660cc82f91516025c23c909114f511e60cc82f90ee62a2c2ef887913aa223c41d899b26ca28621d4d68913010be604982f90bbe21e41d48479122e476c447883b133657f448344798752177c43c85df012e024c2e88093111e1fa441d824b13361dd423c8a072926252223cc775012e053423c89db292624ea23cc77504de42e449f43a9aa1216c404b85c3138211e44dc42f985f229b21a3ca8f13350be648c89c30eea024c04a82f91412266c89d8835106e20e41219129114a1f9c8e0824b0286252c1e38347128a53bc542935914fd0d1e52b887921710be64e189190eea09bc4f3818d129642e477196c685d7179c2f289468333024c048819913aa0be450c899b106e20e440988750fce0d1c4ac85e7039621e40a1938705d643ec4d342eb88a2025c04880951df62a5c175847514cd0d1e4ea82f91432266c41b88751026024404a8347152e3bec4d38bdb26b6299a1a3c3c70ee6124c3ad8a670bca21e217cc773077e0f9476f82f912b2069c56c89910bda0ee43b788990f5e1a6476e42f98bce0be20ccc08f098206644c381ed160a26b44de8347098a26c21a3c093012e024404a8347075220dc43a895283331dcc4b090b9126e179c0498091012a022c10581c90fbe1f9c8d484c513620ea437b8198898b1dcc4b093648983130426284c90bce21e426584cf0ee64d947cd89da899f130426284c90996024c4cd88390fce092c7cd8902899713242f388790122368cb348907133620d4894968911ed132604884c9127e09bc49d9005125d13264cd8345106a44a4b4f892e898b130439595090ee6023c0498091078e3f043ad88790bca16342e189fb098a124c3458945057213242658321123a240c74389228997024c04a84cb13b627ac127913a8997024c048815d14e2281c7438a768993024c04880951ee6471c77f44c5812e024404a89e31226295452085790ae605747de8f0914663e92260d5090ee6023c04984c110f217942f385c3098a3f044fd84c9115e20ec4cd84cb25622c1404389e31402244c52a8579034e15cc0ae8f768997265c345898c89931d643b984c9132e124c4a2899f26b2268a264d2b1160a1b0452e935914c513164a38b05126513063b990b9098243e449944c1812656fcafe88fb131a4dcc12542f990f21d6a154c70f0b2216342c782a9291e0be401b44bb8f8a396215ac3c3216e3d4489681a7056a2cac1dd43e9a5022caa17ec2fd270d007600e90d087cf0f9c1f444b98d6a311225bc08b23820c82259cb9f041a35f2257c0bb0f1239ca255c9651ead129e374866b0771017e363805e890f47bc17b42a9806a1b0430d82a8813b027424342a98552121a250c03716564ff2248d62104b9123671a81de8913027c5dc44878d3e437c3514485971642fa240ca0f03c911f63a9913910520d141ae8bf904923182013c027025911b699d8f67038659f2230c39b107d116ea8b8c48810707e404143318662285a01dc03b04162d2222bc5a700a2011222ace2528bd03ee07d8e6505163c8a07dc29101f5114e73b82851ce9111e4df955705dd10fe3959010887303748f94437a326483404293c103bd10d61e3877524c510ceb958a44886316f42b987fc885f11a45449276885b18ac12c4425a42a0382211c5350af1107635a803e882f0c9c7c544158b0e0dea18ec31d2aae109a1ffc3c50eae1d6485d821c87e31dfc87a43e18cbe00a21ebc7192a390f5639983c12d1a0fd4b4581ff28ce1dba1e8d13d240e081c2d881e30b4e0e9e0508cb687471d2c625412b82562cf41ccc66f00510e26812828520650e0e18a955c86d70dac85341998e9606621c0c05109bd09b60a182da84370f9413681230ede03743d7821a86f716dca6541638346186448089a10d7e058c37443698bca45ca19fc71924e5041623a8d61020a458a190c3072e56047c33e81e4863f4bd4aff430fa7ea0c2689495ee860f2c04583937f119220841838b0327ea090c139808b2bfe) (ReplayFast.packedGroup 6 0x72e0a994371681054e3398ad08267054c09981f71681054e045871b165a17940e58b450e8e1ab43a98829165a2d1435681530115072e0e5830702662d040348adf0d7a1834495858d0a020ca40fe8b2b24d20c14b1281fa83fb5b2c89682e483f7072c183840101161ccc4c88afd090a563a0e5c1331682022c0e5814303ee2cb42f286b32b4907de2c68305242d072e1829146826707dc59686b70bca1004045861f0396163409983050b42050cad28307056a4c1a099c305156e07dc59686b70bca022c30f81cb228e11540a18eef2cc2564c09980e31506569419041f7860a187c8a5848083b3092456841d5ac1231020e8c1272739072e5a08719168a1aac59685e50e8e1d4c4148153965a17945a28b35060a04f42c69147272e34e483281430262054c0d384b6839333645b780a3189107167748e1683834ac48b041998eb214ec9b3413f8e661c52086c0cf04860d741ab814306820b6c060c0690c99025e1a494691c4a0ef204ac60b04ea1162049c74718a90046008866f0cf625e433c810703cd024635e8144811f54e4627401183320044047890b0122051c4da40918022024c04885e703961f944098199011e25b40e8898f0122025435a8327059d023e0e8808f130e023c00881d10126024447d8209028e07143f3884f2a362572047c011011e025c10488f6812f0ca400896830126024404a87e1101e07243a882ce811f00440498091012a0c940478097059e1d440e487e7109e475a047c08f04920754008408f864a004404880950596025c104808f0115025e409884d23ad023e38d8329012202541448813109a10244089129027e0d7437f81c10219004600889370e360664008894103a224cc060808f129616343b881d910f21d6c1e5809701220254144810d102a1d1c43b895712a6251c27f898b0756392a0ecc0c10022023c4a582eb1c02250c3388667129e50dc477408f833200444a081d11266177c04741d18182004404b81d10ee207644a589371292177c8488879111e20ec4cd9371127d0766060877103a2066404881d903ee28b49a487df2352266c50483d513ce368c48c41f7833203043b880970bc621e40fb8a2b2122223c41d9371099107de2f18093012e4d24b7a87de83b3024c04b8091138626d44e0820d0b0e21f20eac20901150746060877103aa07440cc85e710f24dc450389f726921f8419085b7224907560e880c1002224fc3b883c10eb64294175887883a300440e881d5126e0d1c0a1899b106a44a441991470b6223cc89282eb05b6253c50e892e83ab07449a487df2352266c9a487e9113e2704b8485b7011507460088199012625044da899b10721f9c125890a82b71c64ab740c1802225642f38199147a00444ac80930122025406089a7051220543f3815a8183074455280c1012e02440ea87e50fbe21d48d484791432083c4a98a6683ab066451e801112b2024c048815a83a3066451e801112b21d1c35481d111ba1f9c9a441d18e362752047c091012a0a240479131101903060088959033228f404980911516178c060815b8392082449440c1802225642f18093012e1f7c89882f8811f1d240498097021a1bd42e94011802227540ad8a8b03a2223c41d808f13362862047c011011e27cc4ea815b1516177c3a4871b0182269c0e8888d11ba537423641d18126476c53d415b8022023c4f9815b1ef228620adc199002228f44ea871b0182269c04980950e96266c1a3913b106646a40a18243109248ec1b48a66818300444ea801101822a2c2ef8749033228f438d810d8122025408640c18022024c04a89d50182286489d824913010306008808f1ef227ca047c01113aa004404780c1134e056c50c81d10bca177c5338a8b01764e04b9181a702a2053c25041d180221c6c04b809503a22a943a39559152e070c53386ad26bd0746008815b1432328c54b87c50cbe23ba0adc011033228f438d80930e96149c1e78a0514ce46a41b440c18022066451e8091012a0ea426088248023066400880c10ee21a2c52b88792925043635a83ac818300440d3815b025a44b41e1808f0e561dc43ad81f70b1a0fa4934401183aa07440ad8093012a07640fd801101823f0c08695850539030604a80931fb6024c04a83371fae100c4c7832712d90046049809503aa056c0e881d903f603040088fe30eda3f94102855f0e56023c2f781fd12ce02c407983130dce3f5a0fec44b0126025438a81fd06da3f620fec09501263f943f98fd11dfa23bc4d586431fbd03060e8815b03aa07643b6844b012a024c7f2820503f6157c395808f0bde262c28181fd0d3e1c543ac928101823b4499541fd81260254309861b11de26ac7ef86432b8a3f420ecc55f0ee21cac13086991c1a08142ea8a4883ab0a1c0e8c7710e56056c04b809504f2076411881d503a607440fe875b10f24f042d28a49238a0d84800423183b2056c13c87710e56024c04b80951fc209841968a4906320084118823f0d7e03042c690fe8463025c04980951fc2056c0ec832d047a37f47ea923911de1cac0498097202218f47f541d982b609e43b8872b0126025c04a8e0d06f23f847f48dfd04c23c5c8578e231faa08c40ec825f1f9e3f247f38281080625b21bcce0d02b609e43b88097012a07540e981d11c4e1d6c43c90af200216948e283618be6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc852802503da36b409496cf1bd61aa4b2d8dc30ae20d143a79139048605fc0bc86c5048d05fe1a281292d9e37ac354913902863bd41d083c5002e169c1d383ee825304a40bc413387ca04cc7fd4129a5d207bc6af817f0ee6090c92781ca802300946d6809100221b0461686731bca4754140404b80961e4491d4011804a36b404881ed002205e2024c01708d22a24ae54011802237ac35496cf150e0aec77a861f28b200a40bf875311ae1194414829503ee220c6af913507825a2c69883432bfe19a472f9451009208a4128812908761e0a0fbcef528b200a46f5817f08ca0a5435496cf0d9a1b141a2874f2a7e44e412188b5048e070c0fb8dc2848f050c5d48147019a168a0fbc3c91f8a0bba0bfd64f0386596a048c0251dea02440bf81f71b5a361c123810904f104ee09d908681a3333c0684279ad9e324409681d51751091e012802e83ef024401281f7047b19ec03d41f7866e00bc139814527ea4d2c1738743072e11ac3d99175047905fe01281ed02fe00bc0fb93f503ee32446af8d8706523e7c16692e91bd507de12181071922357c6c391bd0652209416688131bd6421c14a8c2d27d60a020bfc02503da36b46398d6d1a920ca40bf824319c209cc686417f804a05fc6d6409183da00940fb8dad010e31cc35a82791a92024497a874f048e247a048c0870ee60f1c048875a84f307b463986b5010e00946d680550ee63bd41df827b1a1a0c3c45e875b0d861af4096891e83ef09e40fb81450cf619940278c2883ef324461681f704f6357c5c78deb009e0a06334802884f7412c54e41f7985a324419381f70052013c6f5954711aa357a13cc1790cde05143328de10e621dcc36a87db279e1dbc24783e51bf907b60128ce90cf62f52019c72b1a06550470d40258ee210ccb958a47004a35b458c81e700663434807950503da0e4c4984033810e331402a818d1722507495884930d4e31cc6c985e5007d0096b958cc50e3601543b88087004a00cc6c986b3123e3672019cb91198a079c019832b05b64dd40a18d49041a0b22019cb91198a1c6c02a81d518e50096b958087004a18d46c94025ae56331438d80552a1216c4019802484eb051cad2425fab56507c63341d58d6a08340ea424b857e0b0c80f423f888a113432e423d847a41ec82d423d8dc6415a118c1e72b2e29ca111ccf3049a37c20ffc66916b107ee3348c2483ef19a461641dd9b92376c6f29737111a0a0a0ecc71b237a207c894913103965cdc7cb8dbe839707ec6e141b98e661cac1cd40ed8e561ccc1cd80ed0ee61cc4399831d0852109c08c872b0e121c2ca17875b067248a43618315037252ac8b0862b093609eca3241b98052072c8b081b88397072c2338630839700a40dcc49b1e6906ce51a815b820e16ea09ecd2900a63092076c72b0e623962070c3c701da0f8c0d080e103ba077c48693fb1d4503fe0d981b1003e129a045c20b1c5a25d2002c08b0e3600145a280ff165a1ab42f287470ea620a409e858d02b6139c2ee8305228e11540a192fd096d056e07f8b2d000a2d143a3808b0e3604f44b78451060a4e5a09ec005168a03fc59685e50d5a022c09e8b3481ff03fc18288a082a71d3ca9f88b5051e1bc209ac71b2bf5038e9a18d46800b0014121808b01c60c841a28a1b03962cb42f286b30116038c190874b1d290016002954b1681038e0028b4101a22c4c0f7804f02a500160688b130116187c3b9813503b22bf40028307077e0f947fd95012c361f8c40892710c3e540456f80d116260f941df8ab701162cb407185e92bee3e2c14a832307723344091400583b22bf409a8ab701a22c4c3b983e10daa1cc43b783cd000a056c596400587c21cc40688b130ee61b543b783cd026a2adc04589fd13f2001414a8b3b09ce4a842f1819526d9056e04585e90e961ac438d8571227a56940ad81b9107628120ecc0d116264b5c1f04135826a054e014866915a104d60a98adf026a0c840688b130ee624ac30986d50e621dbc1e681d921661ec42af8a4c83b3022c10c8995023d054e06894a5162504d60688b130ee60f9432f8b5d005104ce1f283c710160aac6ca80af077207fc9e840d181a203fe0a98b4081a304d45a286a902662cec3a4808b0e36076407f81c3156e178c45e912904da12dc0998b3b0e92022c0ec80ff03862adc2f18135168a1aa4136953704861c6c3a986c50782034207fc1d90d8a04d45a2813316761d24045871b165a29f407f9173110644d4014811f0cfa475459041d9826a2d140458adf03b20c845c78ad083b32b7c1948135168a1aa40998b3b0e92022c200871b03b207dc3a991852a6e42a4428881710520f3414a8f1f05a60d5c0df823083ef04cc2ef8b3a83b30764045413582662cec3a4808b08021c6c0e58b2d14fa04d418386b31f2e1d4c8948817047a07dcaa5824306ae0d043268adf065246148438aef079a0a541118ab683ef07dc014423d8266072c09a830701161c6c53e8b3b0e922cb43598753102e054c5a0823d1f2e44a4495954b13ea090c08f83572bfe19f41a08afd164219341718472847b184c867954b254e034c1218295210e2b7a118cab7040b0d0411141358266072c53e8b2d011608145a086b7026a1d3a102c133039629f4596808b03fb552c12181fb8d661d3a0e5c1cb00520c040fbc65f1681) (q (ReplayFast.packedGroup 6 0xaec7508573017e0bfc1978819107a0f640f894c481cb54242e194b3222e066ca8480e503f21cac00487730822107c1c98e0d142e3e144fd831b1dd208c42ce8787037a3a8495881e7022e000c3338bc684631cac3b98009033603942088a171dd20e4c7c296e1083e4aa40fc82311d4206f63958da5209250120cdc0e500125cac954811b010e52cc539872b2a124a444f88597006627a2095c57303cd0396395877301ca46343b740e5a74603947cd8277006a00ac713800903f21b7461e85ee81cb03941c983eb070e3f348f840e583f21cac004877302563834b70943516aa20240de91550e56488c32c94d101c904ae208945681cb185487f8c3d0a0e27c448240098ee6002439886d50ede1044a2b800f000a002439887730daa1dbc208840d07ca52a49d18e1725ae081c007819b043258a40728cd9196615c4359874b1caa44f2072d62901ca04ac6df40e5840e1acc92a80e51aae09d45d2419b8e621dcc36a876f07ca52a400791b92006020a0afc99114de005c2e240e58e3616dc07283a319f103962db871b01ca312a095cd1f031a2e7a072c15d0ae2387a063c1432b49020e2e285791eda120c83c40098106002472c408380121dcca84872b03f2020c13783e51d763e143b7880927a204cc08982591d42170c24540839f36057c36d81f90db238643959509001250d44c4880927a2428c0898219222e106c4fd80831d42047c06385c3255208c4948859d1e2e0b3a041c6db03f21b6470c8259296255543608487009a0d4c21f93988013002435e87730eb6106c88b4009810615e430686bd001e00a47b6954b0c5a09c424b80090db250bc30686bd01fa552c3b980e504ae42e496e92f68107020c06e8119025642ac0ab815f073650bc0cd92e882bf4634706412ba85e1d9c04190ff2092552a041d6ff02561b6c041412b8ee604ac96485ed29fd04ae52f8fc70539003e007942f001e4fd40af800f0256124c99c92031ac1057e0958301001d04ae095800f00824fd40af8273028a1af43068f47233651c487682b1277d057e09588f504f650aa095c00f27ea4584007812b27ea1c3438580412c42057c15093bf02890a86007812b27ea0104b2086bd0541057e8f18c4c8257003c36187090c5a11d4007c00f028903fe2e283ee801f003c1e3877324e24f6a04bc5670edd003e139814501fe003c02087731b2e19bc020838d01fe0514007849d00221d243b9871f0256274439d88c702be21ec8ae809718be5c445bb96ab174504ae39b8717117a44a40958ceb251e510c39c41b18ee6109ca0c883e81ff0b141f283bf00820c24599830f01fe06c40188fc705650c3e162830916660f941df877326190c26a1e82c587ca3fec0a240ab862a51e2007c0ab0e6e003a0e8c09705f106d6910931a815709cc05581450d8236f2055c04101560f940a28b27108102ae3b987310ede1b540a240418ee602ac1e290a501560c2402082c50ee6059caaa94b113fe057c61e40ab858a0c2402091a504e619bc3908313036a050c1be830f0e762324410831901562d24a2181d0863346f451a8cf686271c840da95d11052234439d830f828a16c48ca41b58e422dac66e85e70b6a58fc33c8cf3010e11a40da4309828a52f4162941d0d824692183c4690a7d01061f28f1b1dbe0efc39b877301da0c1c3b7839b0692330ca0a8040860f03b441f42c5a7ea588ca178773058a451c9cb862b217222ca162c737058a2eec9c342c58b3a4d2a080c11f0202079a004c0090c7618e48224267995e099c5ee41958416065444941b399120c1c0d9802882b70c1c01483991bae0c2469282c519be0c7c41488d102b61cea184c27300510c1eb958a450cfa308a182d689275a475a0d9c73704e634940148cdf0cde375c0d9824918450be63a492ca85d70f0c5ce42e78d6a09243a742e58e3651ba140c3970501039e23380e6820312aca3d84c30952040473e42cf80062ed45db8b47031a2f02129c58f24c1025e35884b8812b182c39a83490e2a0b3c1fa809526aa025a120c25304810b3e36a86bd0c160d2434e8c4e859b2fe43378bf285971b0cb6642c39cf6001215ac21d04590a2694980ef02dd054e35985e50ae2054a140c13d005109462f191a9226206549c5935683f7554422340d199161d2c37f8d5701a22e941068f1f10922084b4f8c2481a3322c19486b5025a07ec93a8dd50e92177c671871b0ea6214406841fb825a0f0c6458dbf0bca07ec6ed8ce3049e09443a48dd5034e3de41408d2884a31c641948d1b27c2197c14a83cd00524f3c3c7948b077107ee0fd871b19c507ee09686bd1b7e17942b883c3191607ec01482450e92375412881a719c634a48668280848b17942b886b51eaa230caa586cb1026090c122428186860ca494a9631027509e62f288bd0612552a128c60d0d7a1ccc1a48f790e2a375434e87492a55091e1248416847b057466d42298cfa004203bc077213907de008867d159100ce1c983eb006507b61958bd4839719c400840919972387ca6b4011804a00440488107047905e6a0b80f8812302440088087039607b43378d8303ee05143e2817883ef356483983451ba24dfc2da89ef1192050c410835704862cc46e0804b03a2051c5d341cba85e021c3b981450cde19943298de082ff1c348e685ee82f319946f04129878a) (ReplayFast.packedGroup 6 0x79e44a80110ae619f45a9820d0bf50796008812903b319f45ff4191a6ea2d82094c191001e04a20c8cf9b032104a667481e51abe07645d48129185a1f3400241e583b20f140c8834907be57d4a7295990ee642ac399937d1c4a02fa0eccc9119d20644008827b1abe029496b8deb171e30b20d8c67d00650646008800f00f2063e33e8c2c830319e4083803280f30604b95803300f219f408f4079ae5600cc03c8ca716ea082c0a38be5193e10c203cc15d2a125cac01985b103222da45ea820b00f2063c3e9889f08610646b958033031a062e33e8b5283035cac0198cdb1a422e8459794430416051c41387d10322307a0b3d23f092a1ae463e413786be051462987310daa4f3c09b87550d7e1b043b78167259a158c1fc8ce70bdd04de1af81451b7a314a060c58d026e0d240608967035a29d423d8181270d04de9b18181024b0f041a487332afe5a2a08cc33724220e5c79840f7937e536a052c6670cf200a2043c63d014901ee32f839880ab046410f4033824a04dc0198cc901ee0a7c0434033826e062c092807b00aa00cc6b8418b80aa049407b807b010e1dc47cd94fb0c1651ac51080612dfa5a848ad4055824a03dc043829f024a01ec0f2808703ce0cac6678849031604dc6a6805502921ad463b4055826e062c6a6871b00aa582444e8b950c9236a40e185828317062c121813701ee01ec04394fb03ce0794124830b18ee36945ca418b83ce46f441088490656333c0f2404b8286012a092c07b010e1cac07b812528d63b243a092531f422722092ca45024a01ec3b8813701ee35c468881e5031637eca498d4c824b07940928a4501ee50740c5412580f6021c07b8124831704dc6648d11031a2e5209bc66903cd03de09b81d9026e1d643aa807b010e4e4436180f70d961b343a08cc881ef04dc07b8cb5187e0ca433f818b0d4e04b42918b650de2083456a418b840a021c03d86c30d7a04dc3aa872b04c232c461f8cf30456330209bc0f70eb21d5404386bd272206c46318d73026e07c469f413781ee06c403d80870d7a1d643aa9391031633ec10d8c630d4e015409b418b8e561d64a03834907ea062a10dc0870d8603dc0d885e51ad106c603d81b10652086ca8485b11dae079210dc759010e1b0c3aa93910d7a34246b7812d194207c65c781e683631d643aa8087272201ec3618c6f0e3601540f84137807e079a07bc20503ce03dc0d8821b010e1af46898c790cd20d0cb448db5103e20ac0f2807b148a08cc0ae872924ce04da10dc0f703b3076467940f784360e8433f875500f61cac043942f04c21b0c0f380f7044a30fc115c29900f601542bc85231c9a07c2112c1e702a6021c03d86cb0d9a1d0463b8b8f1991086e33f81b10eb21d5403d81e7010e4e44361804d0436089419e83e5024610947068dcb0e562ccc1f29405262e0c448248136844b33d46588c5b1a8a2df4051900484371b0c3ac8755272219fc0d88055025a328467a8cb1083a316a0d8c1b1040b1b1404341b18eb201ec1c9872f07d606c20ecc6bd010d06762e2921680f701ec33d8ccd010e07646cd819d1732089438d8055040a08e44618875114a086c6a895a50e9e050c1218f6d03fa52b42d891471b72366c6d691b1053644d422891030051086e38d819d1732089402a82391186229410281d91b36328c6dc821b236244d4014860b12de11444e9421b833a2e641028ca303b2069c2c68d3928c90816118822b18f6086c0ce8b99044a08c46ba871b00aa08e43a9874f27c242a44148d51079a0a541028356847307642f28d9a8437092403d41d9833a08e45cc419d810e09c46dc860d0bce086c1d081b7046235d438d8a5100aa075463d81d903fa366cabc819c83b308c402a871b1aea075463d820d04e236e42f38087043636b4b8a814305b630240ec427184360d1402a86a90bce44e4123c1470009086e6a8821b046235d438d80552c1221246d5807a8437086c35a8c7a8463021c13a860d053a09c46a8830d18f61ad466682312ada470a118c2711aa20c3463d8231173233346cd81e7299e495c1234275999a09c46a8830d18f609d46dc429d8462179c5cc427184622e642f3830d18f61ad46668055271e204c14e82711a290a761868c7b199a4eac14a89cf03cd08c6118808684f31c6cb00912905f108c613c8d51044a333438d8055053a36e47908d15068603946cd92751b5a177c17c9139225208c214ec2791aa219fcad3812c84f333340f3830d14a231ec5c782e71b72177c2f28dad2992366a13acb8f00f509c601f807a84632f8caff4225844a021a10dca510d521acc0438db903d2366a0f8cd79050506f687594c683770d3c942419b8786026405780b50996068c0d081ba818307a4060417f8012048a07ac7090e1a03d20afc0092c71046e0088c911b0e2ea42b983291a4d03d69b0876926dd0396359827880e719a45f54009809a0024007877300e604b4a0e92b10d4e56ec0af83e50ee61ebc3b7407383f20f941df87731ec63ba487b8009009a01cc76f80ed0ede285c1cd80bf86925282039c3e5077e1dcc0bf8ae0809b54242e1872b01ca09bc47a841f07ca383419e81f90012046ca5991fd0f5e3b7c8b58ee907e22e4c07a802b0ee60efc39595090eb609bc4fd83e50742100410d86370cb2534430a9399010e1b242ce804d00e6))) (q (ReplayFast.packedGroup 6 0x50cc04286c301ce0b2c780818500ae07b40338b9b220e102c209408580a238040178469270e446c399800d2156542c30e975b070101be02887332091014609f81f100a201bc23480850f9e566c3618b111902143407880ef02de07dca0182050b4a50fc25f840b073d081699c85990e663bc20fbc6c30f9e11a478094ef17364baa09fc0850d8648d2042c051010a04fa0f8c051010a464c165813fa15600ba028c06f08d25cfca39858f03e201448c990dd2ba614fa042c06f08d20214a3985c30e5e1c4cb6c853d060e1d548c9950d20221372055c00f002d0216042806f08d202ac26f9109162200ba055d193059600ba042c06f027e02ac0429504815701bc09f846909ca137c2cc91090aca14f418393370eaa026402b9165260202ac37091af1df2496a09fc4690b4a2be438587130b225b64183919309be5d6c327942680df11a435f92190a7a464c037813f0b4a137c16889aa827f1afc90c919300de11a429e813f11da137a09fc6bf2432464c23497050a7a13f402b81f70d2a07b4aa4813e83ef26ac2728599295d07c623485c309c901be0f8806f08d2169438585a70d7e14f434d86992432464c7908dfd0caa07d2037c4690b4a5cfc35f9705243201bc00d802f00b253ba037c23700dd07c623486bf0a7a5c1490c84fd2326015c0f89149295e07d60f284de83e31afc90c805708d214f434d86992e0a464c2cc8daf190208dc77e9309287d07b638982dd1da1079e67181471749079623484cd19d9011e23490090a1e127490c8f1d09b213340238e9720165454a918f4e83b3542c23495cb0172005c02241cb8e364cb46368b63113a2254b8441b38dfe1d1c6798c9d1b1e4ad41ac40e38c0647044128813049e038a0c8d5bb19de37c464b8d8b0e8e0ca40ea8211175e0b247718d6282df46ac0b785910b49063e90c854309b257620c5c1f503b5061eaa8805282cf155c1f8411b8cf200ca08bc0a5006503e6107806881ef1af435080f680f30a2c7624011831600cc00881d90316045c0fb80f9006615b40b38079047a329a03cc117031600cc2b68167030e07dc2f2850f0af201340e58079078e03e4a84807d175a12ac2ce818f1bee046c0ae867d17c9063e0be94ec82cf061c0fb81170a1e062c2bc804d00f20f1c07c950900fa00cc5d68e8d095612f42ce8fb8823701e40c38775078e03e46908dd1183e10749c88c84822f062c0c3877500f20f1c07c807d02363b8c68c8b251b7615e40ae8cb9175a045c746411b8236061c03c8435156a54c40e58ce51ab2309c6f18b8f1919046e0c580330cfa305207cc1871f3603e208bc18b1f3200ca07cc011031607640194011830e03e4008811a8123119c23d8ed0804b199c0194011839600940b3818f002207946284011831e045c0b38011032207943618c7c8023024435487470022045c38d94d6831f061c0b380910d52045c0e580250802547c2d8874700f2063c17286352d89063e048867f057601e408b8187039600940b383290d521004a8f85b10e8e5d141728635031d059e048867f022e072c01280791a56059c646812d1ab20f3ca9d87912281059e0c381cb022e02443a380110e3601e4a988dc10d5a535a048c1870ee2072c03c809102ce378c94d8c8c82cf024408b8167030e1dc403c81b32562323a0d9c6bd0323061c3b880791b4a524c6428dfb18b9059e0c381cb004a1dc403c92b118a102460c381cb004a00440488d2b1a5e494c3338d2c81230aec0e581911bc6045c0c381cb004a004424e87710e3601e44fd8dd102ba37ec6ac89010af237040b3809083230aec08b8187065206440f39253002206cc3338dfb1ab506ce33381b283cf0d0c6ae83cf080a212c41791371ba5064615d8079025a061c3b8825b00f1045e0c88adb0396045a0c8c18700f2072c3b892b1166d00960c88117030e00940f2867d178507960c38da500f1064608b81870e3601e464695310ee200946e0828d07aa41cca6b8b36822f08a40c3832900f2309c08b8ccf109e18d444d91eb1829063e0968d52830f061c33c8010831712740084189a3aa00ca0c3c18f002104a61cd815e820715d4af0404b80961802068d1e505b23af203cc079025203446a08129002219e46c381cb1b061dc43958cbb0e362e0c0818d9f1619040e51786a90d6a1acc6c28c67020635da068c0d116d2336c00885730b6607b469340d180f2062c38d85e7041a072c00885730cf203441098d270bfe0cac19488951042024c5f88c2718562f0c8e081fd02860b6c60a40d18ae608342f3871b1bca357c83a80d103123fd2068c6b519221acc6e1826d041a0b241958c2c80f301e4068411b8cfa2f52086d72b036103460688187021a19ec698410d830e19ec0c881870252046c6c38ce9041a36ac182884919222084339810d1bc906460948ef502360514b678deb1b0e1aa400890ef031316cc6ea4187802219e4616411b80f22ea433d8b5280f3034403c40f9ae5600ca047c241011d034613981e5002212741fa812901a2593c5b085e70ee2072cb708191071a2d7c10e950b155e1b0c23a832921ea084419b81870949034600883f50252079c0c5820d01f23bd467480931bd65394648811b03aa16cc06840f9802215cc39983f5069204a470685fb113e2144204825f245a429c07c81490c8e06220c5c18b0021) (q (ReplayFast.packedGroup 6 0x1b0c35f95bb286a0104a74403d82a2053c0008019013202eca749121007a1a9c36195bb0083051400b403d817600040a8814f013200dc1ed94e92242000400c800d283a0514236839d002e1c6c9b48e488073017c3ad40018032000401e846901925304b828ee30b4a2be438785910082006c01c80bb025a0bac3b193cc80735c141e181e32b960bac1578038808311a42d2871315f20324a6083c329aa02dc8bd85752b9607840d091e104420ab4054403d88d2000406497050032053c0a8803d29d2504401b8041017604b427e845d1342113a020c00108d2032400c803d02a2053c2a184890b1656ec0a2933b009100f60a8846901925c141e18035007a572c1578163037500f61e180bb03a606ec096400188d20004007866f028a1afcb82803d03d21f14020403d8002051435f803d24320034337800f08d202041ce821d00a2011422b822d00ae4e7402e93f480af04dc57d4051828a19bc00784cd13ea4f3c020403d80a21d5c234800d0002051435f9705001e1fdc01e81270102542c1ce821d1cf6166402b805b165601fc1dd83b70d36017e3af871480a300040a2866f001e006423489f50ca6010609b928e807b11a42cf85910e1e4e7435f970500ae01c43fb93cd0daa3202000c03d0082003400280872b36491c1cd8029000204f413381ff031a01ca020c03d0032003423480812a16001404387cf2b361b0c0828d612b96015c02d8b2b221e0e74242821d1c5a3dfc00b967d078244040fd919301a237b201ed50b0e32187c00c8469007a4cec00b859f273a0114389859125ba017c02b922b241d00f638c801908d200f42d386b1002d00f601e80190082334c885857c80831afc23480512432010426c845680a31c6430f801900ae45bc023d15f002d010638c861f0032457c00b842e807b0064b2787190c3e00443a48469007a1afc87987c509ce457c00b88dd0b3e22342c285cc807b11a438c861f00324cec00b859f273a011438992dd00be021200cc00d08d250cc8a5938713f616c409380510082566c1ee81450e624cec01e806725ba01bc3888b2b221601ac02b8047010e022c1ce8485043a00647bf8ce302ba32ba045c05128662ccc2f682872746394c183408799de34dc6ed818d175d01be2349387008200f403392dd00a20f74acd943300de00dc02b8085008f010401e806722960144006814508d24e1c36390fb073a121410e8046810b00bc03ccc4d27460aca00cc39d090a087400c8e2f049e072a037c041007a019c028959b001a051499d914b024e1cc42d88469270e04c4887839d090a087471780790116339c5b18baf24fe2dba033c58d08d24e1ca198f51029e0f4c174403d80a20104acd800d028a4cec8a581270e620f74234938702861634a1980671ea2053c2f68b89006e3bc417491571a3a0d0432a86cb0dbe2d5472994c101621d6429f84e700de0d646248cef19664da46578cf319c6180c1d2803d079a118465f406f828a209440f88a5105601bc34291330d1101be0a28ddf1a7a44dc1e684610891019e028800d028a3df4020959b267611a49c3814324f6139c03c8067010a470403795a4810b33e48508e5e80f30144020959b001a051499d914b024e16c44fd86c721f60e74242821d1efe022c88240478d8e566c234818f008e3a5c14888d91fe10106020805188d2042a020c58d08d24e1c020919300f2137c4d5805080f3163423493870a5a014602d85dc8083452c093800d13f650cc234839b1cb21b0c16588670c6a07940c795510002071476180871d8a402c7d6807904160844469400d801a0104b95839f0401010605c800d005e170ca84802e803b1d6c29c8e272339003605c80510aea15dc2349543027e00342cf939d22961c2c00e904b078e10dc1f58040803b167c3858457003a0f9c020c2592a0a1dcc0078ae10406001473c838e801b550c09f95bb01720034055800f22bd003602885772866052c23493870286042c2c6943300a204fcaa180b90aee45fc00682590e6601048558a9d002a021495b8b4a829742ac2f68b54827f11a4433813f2c4601642c5413f8172095c99c834b045e509a05cc4690d8e5c1402885750aee2f6c0a585c3099a0e7c100816b01725c943998e5905c606140d4946281731b1cb82839f02d60804a858e5905c606140f580b9027e00da0f5c2e30e6a0e7c100931903520bb446c8fff0b4906a6a5f8608830b2384971416b83d63c120a5cbdb08d21b1cb828051273a452c1a6814b22de017c2be84690d8e01448a5939d17b6052c8b7805f0b3e1c3c893805700ba0bdc3ab846908ae452c6cb842e8297167c3878a890d8e5c1405d83c929d2462c071d127090d014623480510d8e48648c980e303ea3202097cce3174a36846ab40e381c601443639219017211a48f397051ce6542c097861323b21b548e9412fa326442426f40e38e6a566c02886c7243202cc05c84692e0a479c739911b270e163470091bf09ee34d477c8037025e06a4aaa80e3073e04fe1f9816a81c70f141f390a507160e442109565117d01be412932d267a052c98a406799e633bc9b4962b2ab101460288e0100ce566c0178469270e050c8a581270b62446c020800d153a01ba042c2cd17ba30cc61c80e3179101be7be95bb09d64e9c23e89b722d24c52033c06f08d2014488d8e01270e) (ReplayFast.packedGroup 6 0x4a62025c223187100b6104814702c100366ed800519de012c5d78147262a00b46b1800d2b4900b60168011000a16dc025931500ae33bc5d7814700a2362c10480ab00ce1bfc1ac94eb2e1100b6025931500ae00146778baf028e01446c582090e9200b4449806506920fd40c994b5192d015e0028087009701ac6b180572676012c0088749000a01446c595bb2ca6084444e88951bb616dc9c4406b800a33bc02580112ca60e843a495bb001a376c038806a80cb02c452d968080a30144039806f0ee601fc5d783c724e244cc3ad80651ac6457c6779653213201c40008193133a4d3203fc06f00a2358c3a5807322be56ec2f38001006615cc4348dda80df01cc037405180a201ce54c83c500fe0f940398bdb0bda002402f812280e71dcc03f9653153204cc6f8874726760f14add88d722620044852807280ff358cadd808500962f6c03f8bae810b0f143b98085214a43c2042cd63002202145d796530e9656ec46b91312e6e376a042c0111ac61d2c3b995bb217a3724141888d294a01ce9ee964c80df01bc5d78401014e015c0548d6280df37240028cef028e01bc64b80a300e634dc8028c3280e737242f490f119de09ec039406f800a33bc0a38dc90bd206dc042806f1e96358a037d0f100dd02166778d37068600140a38dc90bd243c41cd815f2eca358a033c71b244a59841e681c7039a064c52d94b7192d012e6778067001a012c6e480671ac656ec042404b817e019c6b180651b1633bc85e804b0eba16349c18780817f019c6b180651b1633bc64b80bf00ce358c0548a99299102fe6f88d0b1865019e05f83f907ee015c6f887471532019c0558f791a6e33bc2f5876501e642f40578dc90886179449040bf80ae37c43a38a990786019c0558f791a6e069c677895504ca009c1dc8351121217b42f580f3015e0bc42218143291a397c73985e51b91019605f8bdb2b76372454c90f1010a358c0d3806516a217aca0440bf80ce358c05480b98002489a05bc031163502c63a882c72b261f8c3f39129109e0d7412a84088157457c99d820f21e100366b18345168243c40558baf028e0d64413889b08620032055d0f122be358c05591c1104e226c87887511682376c2db8001006615cc2fb40ab81760f240a1800101fd02a68c38dc90bca33bc905874e814f528c6c5408f8e36235a042c5e50e96022c2c680710b4101fe8788dc90e960e840db807f010a139c555808b8b6252b2042ccef0e9617944b78451018e4e1a03fc74b03b901cead28d6280e3050c037d5a519dd01ae2db946f194a0f1c6c5406780ae04b2028ca9900a20efc13d83e50e62118202fc773066603b404b405799de019c64b80571b16017c008912d1ef234dc0358849104251040a182fc80d70ca40d383c31e3e101410383cd0f4a2d5a02fc067192e015c6c595bb0b8e1d2435a965306521d4c428805e80cf2a643e2819b29ba202c01482fb1a6e0e5c0298c3280bf333c5a0405780ae1cc402840578ee60f943b786d500a300a43348c3280930fd491683c10e661dc40a48e0d07aa175c05f404788ee24b2022ce6b01820492020ce6b0692023a01ed54b1d42285c2078336806b05ec019401d80664aa453940198b1e18549a940178ce200ca005cbfd021a002c6c0400d800200ca005c273001600346bf400b8e6e002a006c11b028a1cdc35e93f517fa0e7467f91d5030e056a005c66f1b010006b958001020e005a000c00d002e19bc0058001001e007409b86271951005e00b80190d86002c234859f273a01143879482803316c400b8019002200040058005008e593c006812f006a139c588856910ce17dc92882432c66225201ac14d18ca082c5bd4017801a0014005808700020064b278011008e1ac400b80050e92010401a4017807a1afc00c95bb002e002c002800d08d2020422b90fb073a0ad201ec019002200040058005008e56ecb27800d267600f436381d8808f2dbc659819519c500f699d8005010e00f4020c45b028e09e45bd403da6761d2401ad5371cbe029a016cbaf26a233bcb8a8d62803b19bc09b872119ee348c65485b5288d002e31a8469001616942c285a70b620064008800d003a19bc0a287210d7e1cec46488cf108e226c558401dab7611a400585a50b22169c0008019002e00741e4915e803b340405d915e8017002c35f941d007a00b40a8814f134211a400e80bb1ce60f24071401d801a11a400586bf283a0e74a60803d005a05440a789a1020600d4040833b003a0104017959b248e126c9088fb105010106000814300320044006866f0c6a2744020401d800200340a18019002216c400e866f0c6a010638b87210e76232446588212ba2074200ec0190c6a56ec023400b807a00d40068469010200648c58145000a002c36184932b960e5c19b9193242259f40eb822d1c9e0102005c00d0032000401e803508d256ec8c58145230601042cf801d21d2075c0e980b120ee050c040801100921d54028839b001501468c195bb000a1d241ce819100a23dd47d98fa31f5e22049b485c90269014600280d50bbe0be4ad2887f195e5aac6714049803200f401a846923165074017401d806a006423495cb003a43a4183401d8eb21d54000801921c6007201ec151029e11a400c803d00925c142a194e90912162cadd814526760102024c0190d4e)))) (q (q (ReplayFast.packedGroup 6 0x3202ad68b0772069c1da835127ce01a43598039069e1c3478d80550eaa1b143b7800d0d960cfc33888b5006646dcb118471015a0e74738941b05d901561dc93710ec2069c1da835127ce0d3cb458f1b00aa0bbc1799623148646dc0db83971c4101561da83512d16021c0ba83b9034e043c02a811505ea0e5c75781e481270f04b458093008202ac85383b90e1a0d440d3876f00d24f9c2f587730afe0e5c2b88e2081570f0404383f70bd603ca043c3f9010d024e07c84ba80d301a40ad405f877e1dcc2f683e50012017c2154069828a01a40ae8005031a0532034c181029602ac0068349028a01a44bf871b0e6607543a380410c1a49a2034c18103ba052c055800d0e3600e4034804101262124a8d80fe830302ac006942f04f502ae01c80ab27560a547908041272a0d92055c1dd0296187c055871b00721634924897f29ba01043a388bd0e02093407f40a5814a02e20bdc1f502f63cb415e8f3282f7092c16040a5800200cca1b80a48167332c30587cf2af638f416d403982f600040c0858d041e0674006402181661b1c2c685eb26e20f04104802100620d3c15386eb06d600e411a8972841f05ec000801681671b1c000972308c602cc86b958284130004af184770eca208a102c1f705d9060e74c803282ef3a4c102818302ee3a0c1428e84840b114c1488f408403096408f91c50b3a0b3a0ffc2591d2600ec73a828b1eb507ee8ab827e83ef43b424841f5a03e3c9c15f902283e3035472f810683db43040a541eb86a2352a0f4c3c1042906960d28010801f003c9e1400d801e0032055c00f01550466007811883cf003c0f34083801e020a0e4c00f0391079600782c2800b003c00241dd801e12ca0ecc00f08f90596007816483af003c2424029801e00a20e8c00f1905073600793de8397003c9b441c7801e45a20e2c00f26f506de0078f6c8367003c7be41ab801e4d120d4c00f21e1066e007915e8323003c908418f801e0b5a0c3c00f2e8d06160078cac8303003cb27417b801e58a20bcc00f14d105ae00789d682c7003c6ab4161801e338a0afc00f1a8505760078d1e82b7003c66c414d801e36fa0a5c00f1af905260078b58828b003c5cf413f801e2d8a09ec00f197d04de0078cb2826b003c6574133801e341a097c00f130504960078c6c823b003c4d4411b801e3552086c00f18c1042e0078cf8820f003c62c4105801e2dfa081c00f17f103fe0078c1c81db003c64540e3801e309206ac00f189103460078bc8819b003c5b740c1801e2f72058c00f180902a60078bea814f003c5d2404b801e2dea022c00f1ecd010600780411b1e0354a17800f008a359c0208d8f0ee603541df92631b9e012c5d98cf3193a2a7405180ec808b003c002800f19e60d140258bb3028e0d64413889b22a6377a020c00f01a2029c05883f5069202a4853804b0e6601040bc80a9014e02c420080448163003c6798d3d00962ecc6ef818d000902a60078c9d00962ecc1068cf3080202a412381b2814f012c05380b10002171408240b1801e012c0538f7d1bbe2ecc2f38cf31ace0d1438d8dcf1ece13e489c85b10b66050c54f80328153003c0258bb319e61c6c0ea40a7801e00346798d67068a3df40258bb30e36179c6ef933b0d2e44e48988143028e5cdc00891470b62033487780328097003c23680e31b1e33cc0588d67068a3df406080a728a61124054804a81c7003c07180ff1b9e17943b980b11ace33cc61c92b108da088c3a740e3801e03fc6e785e50162038c6b340ff801e1dcc0588d6719e6124c85e800d2306327412791bd0e9e20942ef88a300020044151858d12b503b669e9005187102c600780ed0022177c09696cf19e61c6c23680d50152070c0478d3d1b9e44c41a180b1227103b600783c3154e069c09680ed01fe077c05785eb0bda1d94b8b80f281ff003c7bc80ed1bbe0bf40078d3d0ee6497c2f68761000a2ca41ce89991b8d03b60078f791a7a04b40d383c319e62a9c771875b0bda373c2f2857101da081c07f81e102865104413889b0bf503fe0078aa7025a0f0c3ad85ed01da075c17e40ed834e0f0c0ef80af09a1035600780d1801a003c94340a981a2004405480ec81a3003c6798f7901a2359c06a800f1ace3df40688cf30792070c6e7846d0ae256940a18cf30e360f42076c00f01da070c6e78d671efa0304679871b08da0a0cad2888d0163050c05881930606081c07540ed801e359c06080e399e6035664e82e71871030606080d1801e179431a8dce8183003c2f28dcf000248c2054cf79002202fc2ef80a8817f003c23640a9801e3de4b67801107865a340c98cf3011e44c405440b1a3b6377a054c00f0b9e377a053c00f1ace3df438d846d27c248940478753193a081c8d488290792325204ec773142d02262c68010801f19ec007408783560ee2042c71523be034cb0983c101a60aac2ed407f91661692007c11b020e003c337807f182e1794042808721122f5caba814305fa00443a49687044d021e3378db0810b19bc0c08bf30e9601fc60b90892791003e337800f026e089a03fc001023501ce1e186d3251101c62c6858f0e1e1b0404e82a880df4e1c008406ba5161b1c9b88977054e011c739811d095d011e231804680cf06840d180bb07921b1ca31848701110196347949c80af0244314405180c2) (q (ReplayFast.packedGroup 6 0x5b4399801902a24c0ca5381e2804f03a433f804707ca0fdc01386c7017642f43af805f017a0ec41d79463036a487c971806c80bf0f0c01380bb03c2343c363804707f20fdc1f2805f216e01ac0a780f3222a032a036c0d70a81017e0138d0f008e0f94a534027808e0fe41fb83e507861d9485b90bb0132009c0ef87a506060e74170806d029e020c1dd855f0ac6128422f87a6804f009c00680e90c061aac3a380130e32064c05e85df00be053404784e92de9026602383f907ca529c98180bd07860f9485b83f71c2e0fe4074867f004e4c0c0798089022600444c995df273101b604c8b7280bf177c3a3858700be13a485a405f82ba1ca48274047808e1dcc7708128808f210c02f8295054a011c16a82d900da03a40098027001a0f0c0d080bd01ee1232036c84300d5011e02f80af251603f41528843008e01b40fc806781be4c0a023d28b078642f415388431a1e4e340338441008e519207ec6c7054e0a9442183c3017a0edc6878351019601b2057c05f054a0a5442180e90026009c00683c301fa070c05e83b70e260d0438680110ede03dc09c84e70eaa03cc9a080af11520bdc0f0912906a9070e00682950343177c30186ab0e8e1c6445e955909d2068207ec05f052a009c00680e90c061aac3a380130e321b2c34388a9110603f405e81a10bc245ca0d0c15d1156053207ec761004e003407486ab0c06017c14a86cb0d0e22a4894801307860edc1a0875b05c256c202fc02707860ee41da81a1017a1c3402f80970eaa07a204bc0972605017e1e183b50e1a0ee405e8193004e0034074860300be1d54363876f0d960a5c007405f87860ed43868713077202f40d0805f004e03f41cb922f29e2473c54a817103c903f6078930281d3009c25d8040804f009c07440bf82960cac07f40278786569c85b80bf2b4e1b1465190bb08f6119c3b280271a0902fe651804101fa1b142ef8013017e51ac0e3802881d3004c6518041038602fc1e180bd245a4e4407b81390eca1d843ae884307720edc14a82a50e260d0438880f3002202bc27395df13260784a6380e9028600a4121835b0c0a57aa0e3c6cd0e8e271c0f940fd838603fc07e81798cd200a207ec60b038605e436281b12dca03f40e793131656068c1e183bb038e1cc438a41c7854e070c0bc9538835f55ec961418b89d201020a0c10701460572070c673001903660ad8147028902de05b901503d63a7205bc03303ea3a6a01bc72d29a25654305926f0d421d54b5087148003086c10a800102823e6c07081c7286a080406c88eb05c600dc7a6825d029e170c5e880b681b308540e381af028250d4000872d040252bc7688f9b01c243248e28259025a0cdc38a82b717120364aaf88eb02f6076c0cf91b5066a005c6344141800206bc10a872d11d60504078855b292e195a0a0c0e1038e06bc10a9435040a1c4430b91af1712036405b8537031605cc0a093030349067e00b8adc831746bc0cf818b1375081600081af042a1cb4548417b9cd207ac0bd420188be118c2bc41af80021dc4b5040e18002084c00082210b2e15640e382150e5a4324a1a8f5f084615e4a94858123664c0c23180dd000e1dc400880e1236a1d6c10281af257a0f147cd80312aaa080413b8b4a8443542400042059ebe083c00082150e5a3d7c98b857908c6108c7c181c7286a435c11d80dd000e1dc43ad820501c303847204205a57a08141e541c788e211dc2bc40018436489c10d800d0ce6134c2638559000215fca7c8dd90f56088404485910b36237c53081c70b7e3b62110c21b098e117c23884d3042a50d422882210b424f3c509801102621cc48d7803722ae1962110c00d000206a42b48221279e0102110c0010bbe003c3a487192375087e6678004842b08540148025042a11bc72c421b88de4c8210ac213036215e423a848a8427134ca8441ad811216820d3c1a70cbe06b45f341a797d2069c699420f8ab24c0a104c089141a16c48c7859f13260042019c4a9006507d6261803283d712c401941dd895a00ca0d6c66d0065069e33b8032833b12d4019418d894600ca0c4c4bd006506062b9803282eb16cc01940118bba00420b5c503002104e62f6801081ef17ac00840e1835a004205ec1a7002102e62c980108167165400840678136019a035c00100d501e604380788157085c070402181320082049c0f7248d017e1e181ea80ab330c1354021817a030a00cd6af1b65004e00980210022004c2ef800102c200cc2c385b30ae6199c2fb8a3709ea00a444b84e703261cc443f922d026a1ca42d6847f003211d412980b2803302e4009c0ab008203e40ad85e5012656ec009801109d204e40b04013830205d4398805f0d96004c04995bb02b602ac59f858d003204f406684f9142225ba00cc58d0e62004c02083c115b23de47d495df047e00644df805480bf056c2b880ab0082024c00686030bca05ac338803303021a144568877113622c422881611222004402f9397027a16c44be81268303056c055804109d2004427380932b76179459f816b25fa033402f813d01d7083407541758086024e049802901821b1433e818881571f140554115a122058207cd0d30d62003430686b3265e056a056c57102b502ae01480938cd20302043c6d50e62004a02ac0871e360154049876116aa4e4472c40698cbe) (ReplayFast.packedGroup 6 0x3c08b82432196489a007c00f08de00b4121802701fd00b6009815b029646f44108849000a02fc667400f801e0032011c29b0081007e1e6801b8d961b34041876e803301b40c586fa8027004c00c801f12fe056c07f801b0dfe1d1cb4f8041004620840a288490ce636ac006814b0d7a09ec032401b8046007c0ad871b12fe03fc0e8801b008a00e4016802f03da00fc33490a9079a057401482950692313c7129616805b007c07f815b12fe09ec20e815c803f007c13d8128804f19a4051401f80460cdc00d80450072007c1cb8e511c9e23743f38027018203440588149005a0012013c337072e394402280391c9e1d4c4148851005e009c08c81c9008e57fc04f40478072023c1248e5f024a04fc0df8408804f1fdc06194612c06037466a827d1d79007e00d8039005e0cdc00f813d019a0724023807b041a1fc200fc01f003600bc19b871b004e09240588149039a0754023c7471c0e09a40204027803e090c00d802f008a049401387472a960102013c13f0e3600e43a988511b4e001200fc01b00720cdc022801f1c7638e43a98851004e04940688dab027d009e19b8e3b1c7200e41fa8349005e42a4577829502920ed43348759008d007e017833700360254b018029003e035406681c91c0a021200fc71b0cd20344042814880370c8c0bf81908033004c022811b020605e42f28137021a040c12483270e36006436a81c502ae013c14a815f02761bfc8544019820603843058571036604dc086810304920c9c00c84510bca04dc086810304920c9c38d93d511861d4c0ec801b020a204c428814302be0b4c78f862d0142081c3ac81e280370c9c09b871b118600fc3c6810b272a1bc200cc1b3008204dc38d85e511ba230c85488770f1a38aca3b4013808a006c02087470026046c4b481370e3600640af85e50ea6214408186731b5600340d881050d8a551200cc01b00260f143b981030ce64e4400640138026009c09440138082012c024801300321c6c02280390e8e1d4c414801f00d25104075815c80d3004c00c804500721d1c72f81328097010400c801300721c6c3a3804511ba226c025805f800a075c0f385b71269012e00c80d90009007ea20804a8037007c02f86c10036004c3e280290e3600e407a8749008a197c3a9800d105201aa032c6691b7a00a202fc1370e36007c08d81632a5e014e2db8004803f007c25d81c4803f1b040298103003e05ac8798178803f014c09b871b023615c408196ff0c1a017c00f80b300d2042c63f815f072e03941958e5727ca394202fd6ff2af6552a029d6ff0c1a024a022c187035201140d5860d00a6019402f809381a65c340b581ae80cb1acc07c8345008a06a40d5954b285e090c03280bf06ae2084424821e80a703e4359805300be02f40a28045035205342c38251103e30248de4053835601140d494dd0f8a07bc0ae8397012600a402980fe817b06ac022801900be567c0328071017a084400240bd808a06a430681ab2aee019407c83450d66061c3a880bd079e057403496cb028602fc16440bd880e1e2c427824311364ba40c085fa8177179c05d942f035256940a38127244d02ee044942f0b4206a406340238046006409640b9a1ee0fc2031c1eb00663b1a024c04900c6009e15d826f004e3d2a057c7110e1a19542b2954c81533ea400840a399aa00a204fc1410095026673f81eb1ed5023e08382490151021605183370322381c57740838e6200a2011c0230d7a006a03dc13d01d60332036c8c32a9621d412186fb27260552035c60d010a421406740698e6639ba032c6b30295017e359811a808f53ec014404392fe03fc0ad8b8f0235008e0118047004e003400c904b008601b409686b90ce604bc032404382c201a400c904b000a010c03480ac808716dc02f8019025a0034035806d06f610542c2804300e7027c008406d8ce602a2035c19309ea02f2034c7731dc5019613c804280bf006409685df14b2010a02acff31d5205f47c94027803204b408e8027003603240214027804e011e064801a804f00642ef8027025a3c84083818f000a10540764043878602f40449281078602f402181bb1d2232aa013c019025a006c3aa802728d20fd403240278032006c064897f0bca04b40c780d50e361a9c1e180270e9207c40a183d0808702e40b5801080470064017401b80360064096941d0046536439890f30daa010c08481bc8087139c00c812d004e1d240cd95bb0086177c46e888d0229010e00c819b001a0a54096802700861d242ef8d1b065209e4099404380320034273812d004e1d242ef8697226242440764023803204b4a0e80270e92006c01480230086041c034871b0c6a03944bf404380461c6c00c812d283a009c3a4801b00f6003431a81ab008604cc122815c80875074011807b001a006409680270e92177c014961f04864ba40124027878642dc05e8089002206ec940816b1a09008ea498765003604d40b0802300860f0ca0e90b7003204b40dd83b70e264a047c0807301cd008e0c980bd1112001200dc019078604b4b46801b050e43ca00dc3c30e660fd402a40198786009c399834928d20a9cb46974307ea006405a81d31f02488400d4019804e1ccc1a483c32d1a51a415381a32e860fd400c80230b12015200cc3c3004e5d0c1fa9469054e3e04b4680bd0692))) (q (q (ReplayFast.packedGroup 6 0xa40178775072607ec4fd85c3092e5c1c2ce801300423a840808ee903f20092017c0612d21008600280292a1200242cb800d0e7a1dd41c981fb13f6170c24b97070b3a103c20f92db07060404216803d013a1afc0104029800a54240048597001a1cf43ba839303f627ec2e184972e0e16743128bdb285e15e4026805102023a842078330804f108cadf4025800a00341c9950902e6170c00484972e0e1cf42ce859700263a8408f810121ee3864167940b0566552c2454021800a0024a8485c3001a5c1c24b80b707261cf42cb88fd002603142ce825903fe03ec0df8034801b002400080052a1200242e19707000a0024a8485c328ae018c24b800c80130014a8485c3001251d4046806f003b036c0334009800a5424004873d222d002600295090b86004c7cd945500120f141df84190836020400e8167004215e42c08111004a4cbc81492510e1e017403f40258306096401d801b023e2d2c4df802680431d6407880df0ab6155401b865700ea1e2402c80211696122a00ec033004900260028f9b002654242e180810072002400e856307e100260148009000a54242e18013017200e401793a08073001400995090b86371400295090b864e8401480392366048a01cc0052a123e6c2e180f10aae156c01b86570af20014a8485c30eea1b0c9ba922904b21262014c0290ab20014a848013005243dc7cd80810b8600ce2b1801c80530014a848f9b0102170c9d08029006601340124037800a09f4a4b870f2b2100ce00295090b86004c1f8802f8d864e62016cead031240aa014c0052a12170c00987751ebe15e4621820f011201bc0088131001d009e0bd819f003701540c4818d1d55004e00295090b861dd41e380131f3601f400c873d175a006c077821701563d7c012d223003b007c00e80238312063476a401f83ea06740198ece803b3b4c7dc901302fa047c14582910526410c815888720bd006e002801b2e9e542400c873d1f36004c1e385c30eea007c00e80770af2465c09190bd23fe0fb412c8599292e1db45a5913f09150076002801f283a54242e183c700322eb439e8f9b002600749cc8563244622e4043812c803f0014a0e974f2a12006439e8013078e1b1435e8b9b0c6204b49c696910b324b1a00dc0052a12170c1e38019175a004c10c94350a66013495490d70c6a4e6200cd1170009004e00283c727420014a84859d0b2e0f1c2e187751f36006439e801b00261b1430592630d7a272401b93bb025a1c548ab815906a5004e002801b2a120f1c00c859d1e22004c29981988027001400d950900321cf47cd859d0b2e0f1c2e189f12522004c360861327761c54937835321d610f4b4c83b30d49004e00295090b86165c00c873d03ee006c00983c71f361b240bf9291249602d41768fcb2b16182200dc0052a12170c211800500260f1c3ba801f0856006c931804c8037001400f801b2a12006439e85971f3623f400985c303ee405c2454013800a0064a84859d078e107c009401f800a542400c873d0b2e3e6c47e85c3092e0f1c5d6807d0b3a103c208819902023a84315805080370014a8480190e7a165c7cd85c3092e0f1c5d6807d0eea006c93186bd2dc21dbc0268dcb232d006e47e801b034e00cc75c8ecd06c63a3200dce8b1d6e3b2c1b181a6801b00347624019800a54242e19457092e0f1c5d6801908460036031800c80333b1400080628027078c0cc8d16801b07d4838400b813601ca002c0a500261d2c1d08045000a05840a6871b0bca0a0cab088bd11ae21dc40991292352007c053800b02ca03b44a984e70032003477d865f02d20a54014878f00810066141889b10ee179400c806d0411002e002801f014e011400981610e361d2c0a685e511ae46a4005877301c6054c33980bb001a54440fe801a803f00140058773003e4ac4006867301c5007e009874b000a05342f2804502c21c6c45e912901da533c071401b879a006c020400f93fe0042002c00b0ee6004c02280050b6e007c0118025015a03340ca87fd122a082c04488952b76003ca17875b039203146ff841b1c110096002801f0046004c2db874b0e3652b2011c039002601140ad80d92b49007e005941d003e002c00983a101fe19cc006942f0d7a010c020401f805a002ca0e8895001f01142f280132a7e229c419800b0ee61d2c1d08951113a003437986f7285e1af406a80410396597400f86868017004c022800f0bca002c44a889f2a7e214409e80270009002e012800f0bca004c022802f0e3654fcab0884910ea0014ad2814300be002c2db952e801715c42f2800b12fa08442d88f1f0b4e1684076845100e2008a017c00f02c200b60298a0c804b003c2f28013008a009444a8a0d0b6206b40a180050b6e56940b040258112009400785e500261d2c02289512a7e003409e846f0b3e16c409381851dad009e0c28cce804b004c007802502c205d42bc85710e9652b42e28e60804b004c007874b0e3600940458013001e1794022874b068a201c89c40258026003c2f280450e960d1489c814307421c6cab088750ae211444b784e7004a06b414d804103fa0034948865f00521d3487986c1065a1e3a012c71b0e96022a007c0bf029a009c0ae87290296004c1e7800f036e0114202884b109a20bc3c68367004a1bc413180290d961cc489f4027805a) (ReplayFast.packedGroup 5 0x1040228e19000602a40d2876d2566195c24540038b3a00cc08f8035062e11d4002969100065bbc5e240178002002600c8089006a00341b687150022002c019800f023e01bc00b801f0046011c2bc8183008605445cd80052d22002400d401781120124954400d8022001c0448033001e047c2d88037006a00fc01d802700de050c01292a907e21fd487a86451df20d040278631001a005c1ac802f104e06042fe4025807600fc012801f00465cb421c86e0804f02240058033006a4a94012972d0722024424540118032001c0448033001e00dc01a8377236a0dd41b88203002200ec3ee871502de46ac1bf80311326526423a8a130922065c29785310eb6009c02283ff002e05ec5e24027816e076c02140078066009c0158007091500b601b80968057009c1eb80330b6215e40958013028600ac03780172a5e305a015c033025615e40098143004e4a744f8802b279e122a013c03513ea552cb7f8056804b00641b98b870075008600f8022802700640dc8037007200640108027009600dc0dc802528ea16742cc80231df20134875804906821c441a480af2d360fc4027802d19aa004c028801100b61f6c29f8c0317ee003400b8cfd182d014600c8021004e0094a3a81b9009616742cc8023009200dc77c8711009a5a6c05783f1009e00b40098cd506821d243ed8c03001a177c89c404f83821242024d3bd2545008e0118048809b0dbc328404b803206e401b8039004a0084954947500461674024ced303d641fa004c00916f1011e0048b28808b0024ab14005aa620012021c0091581010600494a6807f5b84002403daa12001201dce0d000900e639f8004806f1dc400240358e5e0012019c5c3000900be0048c008053002410e402780120e52012c0052e56009c0128f6500523da40c497531cfd00a6013802500523d92015c00925260a2408f94a7095500a6004921f2525009e7b5809903ba06347b7929d1ed100960128f690312468c73f4025a33e1b947b84021ae56001200ac009072a0062009c28505220a3c75c92d10711003eb83947500dd003600b81b117ad00260029509001a0e4c2e18021001e0b7c00483c50eea42944f8817100265c1c2ce8015004a06c40804015809a0012009c005001e0024a8485c3004d003e0028021001254242e1800d2e0e1cf41c9859d0b2e004c3ba93a313f600ac01789c90fb6009493786570cb2595436e8e2300f200a4a1a8419083e28c490a92db002a02dc08086c9021e4c0c0ff81770a1e14bc07d800f0242406a014d7071d42047c000810103f238641674025800a54244458008804300240008005001254242cb800d0e7a)) (q (ReplayFast.packedGroup 2 0x1fd497c836d005a07e40958013028612aa002c00300663d7c1074001800200cc94e859d000a03bc0fc820325260402002c019006604ac2ce929d0006047c01a802d06ea12ac0209302800700640038033006e00d400780890016004400683fd07ea0db41b983fb05721c54004859d254a488400b81010052) (ReplayFast.packedGroup 1 0x5401e8033036200cc0018001003a0232000c0190002000c019811f006a0014010856321ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42743 : (runProg 6 (evenMask 217) (s42743,get4 s42743 0) p42743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h56 h64 h76 h84 h90 h106 h107 h110 h111 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7428,(R u1 Z3 1)⟩,⟨(R u71 Z748 71),Z4379,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5121 u84 84),Z1606,Z1606⟩,⟨Z2507,Z6043,Z2507,Z2507⟩⟩,⟨⟨Z165,Z3722,Z7823,Z165⟩,⟨Z971,Z4628,Z971,Z971⟩,⟨Z1773,Z5264,Z1773,Z1773⟩,⟨Z2722,Z6749,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z340 7),(R Z3990 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z4817 u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,Z5435,Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z555,(R Z4183 u84 84),Z555,Z555⟩,⟨Z1384,Z4979,Z1384,Z1384⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5623 u107 107),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3323,Z7193,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z809 u76 76) u112 112),Z4424,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1650,(R (R Z5159 u84 84) u107 107),Z1650,Z1650⟩,⟨(R u52 Z2576 52),Z6219,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z247,Z3778,Z247,Z247⟩,⟨Z1047,Z4704,Z1047,Z1047⟩,⟨Z1820,(R Z5315 u90 90),Z1820,Z1820⟩,⟨(R Z2769 u125 125),Z6793,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,(R Z4034 u76 76),Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z4847 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1945,(R Z5473 u107 107),Z1945,Z1945⟩,⟨(R u57 Z3021 57),Z6942,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,Z4235,Z628,Z628⟩,⟨Z1447,(R Z5021 u107 107),Z1447,Z1447⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5675 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨Z859,Z4471,Z859,Z859⟩,⟨(R u65 Z1694 65),(R (R Z5199 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,Z6379,Z2630,Z2630⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨Z1082,(R (R Z4755 u76 76) u84 84),Z1082,Z1082⟩,⟨Z1836,(R Z5352 u90 90),Z1836,Z1836⟩,⟨(R u126 Z2807 126),Z6838,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,Z4071,Z436,Z436⟩,⟨Z1235,(R Z4892 u76 76),Z1235,Z1235⟩,⟨(R Z1974 u110 110),Z5513,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7039,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z665,(R (R Z4279 u90 90) u107 107),Z665,Z665⟩,⟨(R u126 Z1535 126),(R (R Z5064 u84 84) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u42 42),Z5726,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3422,Z7286,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7713,(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4538,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1741,Z5233,Z1741,Z1741⟩,⟨(R u52 Z2668 52),Z6673,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,(R (R Z4786 u76 76) u90 90),Z1112,Z1112⟩,⟨(R Z1868 u116 116),(R (R Z5386 u90 90) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2874 u120 120),Z6886,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z514,(R (R Z4127 u84 84) u90 90),Z514,Z514⟩,⟨Z1352,Z4931,Z1352,Z1352⟩,⟨(R u71 Z2019 71),Z5573,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u111 Z3245 111) 127),(R Z7097 u28 28),(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R Z703 u110 110),Z4326,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1581,(R Z5090 u84 84),Z1581,Z1581⟩,⟨(R u62 Z2356 62),Z5823,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3452,Z7337,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3522,(R Z7445 u28 28),(R u1 Z7 1)⟩,⟨Z770,Z4391,Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5129 u84 84) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),(R Z6061 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 Z977 52),Z4642,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1789,(R Z5280 u107 107),Z1789,Z1789⟩,⟨Z2743,(R Z6754 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z344 7),(R Z3998 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z4826 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1921,Z5443,Z1921,Z1921⟩,⟨(R u121 Z2955 121),Z6912,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z564,Z4194,Z564,Z564⟩,⟨Z1389,Z4987,Z1389,Z1389⟩,⟨(R u57 Z2097 57),Z5639,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,Z7201,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4434 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1655,(R Z5167 u84 84),Z1655,Z1655⟩,⟨Z2596,Z6295,Z2596,Z2596⟩⟩,⟨⟨Z270,Z3805,Z270,Z270⟩,⟨Z1056,(R (R Z4733 u76 76) u84 84),Z1056,Z1056⟩,⟨(R u52 Z1824 52),(R Z5321 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6798,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4043 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1197 56),(R Z4854 u76 76),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1951,(R Z5479 u107 107),Z1951,Z1951⟩,⟨(R u57 Z3034 57),(R Z6961 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z637,Z4248,Z637,Z637⟩,⟨(R Z1472 u30 30),Z5034,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2198,Z5682,Z2198,Z2198⟩,⟨Z3380,Z7243,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7636,(R u1 Z43 1)⟩,⟨Z875,Z4490,Z875,Z875⟩,⟨(R u65 Z1701 65),(R Z5206 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z6453 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z3859,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1095,(R (R Z4760 u76 76) u84 84),Z1095,Z1095⟩,⟨Z1846,(R Z5358 u90 90),Z1846,Z1846⟩,⟨(R Z2821 u120 120),(R Z6844 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z454,(R Z4087 u107 107),Z454,Z454⟩,⟨(R u121 Z1274 121),(R (R Z4905 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1981 7),Z5524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4294 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1546 126),(R Z5071 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2304,Z5741,Z2304,Z2304⟩,⟨Z3428,Z7301,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R Z7737 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4548,Z928,Z928⟩,⟨(R u106 Z1749 106),Z5241,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6719,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3903 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R (R Z4791 u76 76) u90 90),Z1119,Z1119⟩,⟨Z1879,(R Z5395 u90 90),Z1879,Z1879⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6890,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨Z519,(R Z4136 u84 84),Z519,Z519⟩,⟨(R Z1364 u28 28),(R Z4944 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨(R u127 Z3255 127),Z7147,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4346,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,(R Z5097 u84 84),Z1585,Z1585⟩,⟨(R u62 Z2368 62),Z5830,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7364,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z7461,(R u1 Z14 1)⟩,⟨(R u48 Z777 48),Z4403,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1638,(R Z5134 u84 84),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6103,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z986 52),Z4678,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1797,Z5290,Z1797,Z1797⟩,⟨Z2751,Z6779,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z364 71),(R Z4006 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z4834 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1925,Z5449,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4205,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,Z4994,Z1393,Z1393⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5654 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4446,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5179 u84 84),Z1659,Z1659⟩,⟨(R (R Z2610 u116 116) u122 122),Z6329,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1070,(R Z4745 u76 76),Z1070,Z1070⟩,⟨(R u52 Z1828 52),(R Z5328 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6805,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R (R Z4870 u76 76) u107 107),Z1210,Z1210⟩,⟨Z1957,Z5486,Z1957,Z1957⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6982 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z647,(R Z4259 u90 90),Z647,Z647⟩,⟨Z1487,Z5049,Z1487,Z1487⟩,⟨Z2242,Z5694,Z2242,Z2242⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7673,(R u65 Z63 65)⟩,⟨Z887,Z4508,Z887,Z887⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨Z2659,(R Z6495 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1101 u30 30),(R (R Z4766 u76 76) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1853,(R Z5365 u90 90),Z1853,Z1853⟩,⟨Z2838,Z6857,Z2838,Z2838⟩⟩,⟨⟨(R u106 Z484 106),Z4102,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1280 121),(R (R Z4912 u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1993 7),Z5530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),Z7071,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,(R Z4300 u90 90),Z680,Z680⟩,⟨Z1555,(R (R Z5077 u84 84) u90 90),Z1555,Z1555⟩,⟨(R Z2319 u47 47),(R Z5790 u107 107),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3437,Z7320,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R Z7749 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z4599 u107 107),Z943,Z943⟩,⟨(R u106 Z1753 106),(R Z5249 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6726,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3974 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R (R Z4797 u76 76) u90 90),Z1125,Z1125⟩,⟨Z1894,(R Z5410 u90 90),Z1894,Z1894⟩,⟨(R (R u56 Z2902 56) u64 64),Z6894,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4144 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1370,Z4954,Z1370,Z1370⟩,⟨(R u56 (R u48 Z2044 48) 56),Z5593,(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7166,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4362,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5107 u84 84),Z1590,Z1590⟩,⟨(R u48 Z2467 48),Z5858,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3488,(R Z7401 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨Z798,Z4415,Z798,Z798⟩,⟨Z1643,(R Z5143 u84 84),Z1643,Z1643⟩,⟨(R u121 Z2550 121),Z6183,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3761,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z4688,Z1032,Z1032⟩,⟨(R Z1816 u107 107),Z5303,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2761,Z6785,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),(R Z4019 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z4841 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1936,Z5456,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6927,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,(R Z4218 u107 107),Z621,Z621⟩,⟨(R (R Z1443 u76 76) u90 90),Z5000,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u106 Z2166 106),Z5659,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3355,Z7211,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7590 u28 28),Z35⟩,⟨(R u65 Z851 65),Z4455,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5188 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2619 52),Z6357,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1075,(R (R Z4751 u76 76) u84 84),Z1075,Z1075⟩,⟨(R u52 Z1832 52),(R (R Z5343 u90 90) u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2790 62),Z6813,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4062,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4879 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1966,Z5499,Z1966,Z1966⟩,⟨(R u52 Z3079 52),(R Z6996 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z653,(R Z4267 u90 90),Z653,Z653⟩,⟨(R Z1497 u125 125),(R Z5059 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2252,Z5703,Z2252,Z2252⟩,⟨Z3413,Z7267,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4524,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1736 u42 42),Z5220,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2663 u116 116),(R Z6555 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R (R Z4775 u76 76) u107 107),Z1105,Z1105⟩,⟨Z1862,(R Z5371 u90 90),Z1862,Z1862⟩,⟨(R u127 Z2865 127),Z6869,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z499,Z4115,Z499,Z499⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4919 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5560,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 Z3208 126),Z7078,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z692,Z4314,Z692,Z692⟩,⟨(R Z1577 u63 63),(R (R Z5083 u84 84) u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u111 Z2336 111),(R Z5803 u107 107),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3445,(R Z7333 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3679,(R Z7759 u28 28),Z161⟩,⟨(R Z966 u84 84),(R Z4614 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1757,Z5254,Z1757,Z1757⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6737,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3980 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z4805 u76 76),Z1129,Z1129⟩,⟨Z1900,Z5429,Z1900,Z1900⟩,⟨(R u57 Z2938 57),Z6900,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z548,(R Z4167 u84 84),Z548,Z548⟩,⟨Z1376,Z4961,Z1376,Z1376⟩,⟨(R (R Z2077 u112 112) u120 120),Z5603,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3318,Z7188,Z3318,Z3318⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4373,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u127 Z1595 127),(R Z5113 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6029,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z7434 u28 28),(R u1 Z4 1)⟩,⟨(R u111 (R u71 Z749 71) 111),Z4380,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1614,(R Z5122 u84 84),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6047,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z166,Z3732,Z7826,Z166⟩,⟨Z973,Z4631,Z973,Z973⟩,⟨Z1782,Z5266,Z1782,Z1782⟩,⟨Z2735,Z6750,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R Z3991 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z4820 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,Z5437,Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z6907 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,(R Z4184 u84 84),Z557,Z557⟩,⟨Z1386,Z4983,Z1386,Z1386⟩,⟨(R (R Z2082 u112 112) u120 120),Z5626,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3325,Z7195,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3566,Z7515,(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4425,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1652,(R (R Z5160 u84 84) u107 107),Z1652,Z1652⟩,⟨Z2585,Z6247,Z2585,Z2585⟩⟩,⟨⟨Z267,Z3780,Z267,Z267⟩,⟨Z1049,Z4714,Z1049,Z1049⟩,⟨(R u52 Z1821 52),(R Z5316 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2770 u125 125),Z6794,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4035 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z4850 u76 76) u107 107),Z1182,Z1182⟩,⟨Z1948,(R Z5475 u107 107),Z1948,Z1948⟩,⟨(R u57 Z3022 57),Z6946,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,Z4239,Z631,Z631⟩,⟨Z1461,(R Z5023 u107 107),Z1461,Z1461⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5676 u107 107),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3375,(R Z7228 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3611,Z7607,(R u1 Z40 1)⟩,⟨Z864,(R Z4478 u107 107),Z864,Z864⟩,⟨(R u65 Z1695 65),(R Z5200 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6383,Z2632,Z2632⟩⟩,⟨⟨Z297,Z3840,Z297,Z297⟩,⟨Z1088,(R (R Z4756 u76 76) u84 84),Z1088,Z1088⟩,⟨(R u52 Z1837 52),(R (R Z5354 u90 90) u107 107),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2815 126),(R Z6840 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,Z4075,Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z4896 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u110 110),Z5519,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u122 122),Z7042,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z667,(R Z4283 u90 90),Z667,Z667⟩,⟨(R u126 Z1536 126),(R Z5065 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u106 Z2282 106),Z5730,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3424,Z7295,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,Z7718,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4539,Z917,Z917⟩,⟨(R u106 Z1743 106),Z5235,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2670 52),Z6713,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z4787 u76 76) u90 90),Z1114,Z1114⟩,⟨(R Z1869 u116 116),(R (R Z5388 u90 90) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6887,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z515,(R Z4130 u84 84),Z515,Z515⟩,⟨Z1358,Z4935,Z1358,Z1358⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5575,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u127 Z3246 127),Z7107,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z704 u110 110),Z4327,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1582,(R Z5091 u84 84),Z1582,Z1582⟩,⟨(R u62 Z2358 62),Z5824,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3454,Z7338,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R Z7446 u28 28),(R u1 Z9 1)⟩,⟨(R u48 Z771 48),Z4398,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1633,(R Z5130 u84 84),Z1633,Z1633⟩,⟨(R u121 Z2535 121),Z6071,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3738,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u52 Z980 52),Z4643,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1790,(R Z5283 u107 107),Z1790,Z1790⟩,⟨Z2744,Z6757,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z361 71),(R Z3999 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z4829 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1922,(R Z5445 u107 107),Z1922,Z1922⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z568,Z4198,Z568,Z568⟩,⟨Z1390,Z4989,Z1390,Z1390⟩,⟨(R u57 Z2099 57),Z5641,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7541,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),(R Z4435 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1656,(R Z5168 u84 84),Z1656,Z1656⟩,⟨Z2605,Z6305,Z2605,Z2605⟩⟩,⟨⟨Z272,Z3806,Z272,Z272⟩,⟨Z1058,(R (R Z4735 u76 76) u90 90),Z1058,Z1058⟩,⟨Z1825,(R Z5322 u90 90),Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6799,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4044 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1200 56),(R Z4855 u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1953,Z5482,Z1953,Z1953⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6965,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z641,(R Z4254 u90 90),Z641,Z641⟩,⟨Z1481,Z5042,Z1481,Z1481⟩,⟨Z2204,Z5683,Z2204,Z2204⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7637,(R u1 Z44 1)⟩,⟨Z877,Z4494,Z877,Z877⟩,⟨(R u65 Z1703 65),Z5209,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,Z6471,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z3860,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R (R Z4762 u76 76) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1848,(R Z5359 u90 90),Z1848,Z1848⟩,⟨Z2825,Z6849,Z2825,Z2825⟩⟩,⟨⟨Z461,Z4091,Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z4908 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1984 7),Z5526,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7064,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4295 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1547 u90 90),(R (R Z5073 u84 84) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2313,Z5743,Z2313,Z2313⟩,⟨Z3430,Z7303,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,(R Z4590 u107 107),Z938,Z938⟩,⟨Z1750,Z5243,Z1750,Z1750⟩,⟨(R u52 Z2675 52),Z6720,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3915,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R (R Z4793 u76 76) u90 90),Z1121,Z1121⟩,⟨Z1885,(R Z5403 u90 90),Z1885,Z1885⟩,⟨(R u56 (R u52 Z2891 52) 56),(R Z6891 u28 28),(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨Z531,(R Z4138 u84 84),Z531,Z531⟩,⟨(R Z1365 u28 28),(R Z4946 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u56 (R u48 Z2038 48) 56),(R Z5589 u107 107),(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7153,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4347,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),(R Z5100 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z5833,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3469,Z7377,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,Z7463,(R u1 Z15 1)⟩,⟨(R u48 Z778 48),Z4406,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1639,(R Z5136 u84 84),Z1639,Z1639⟩,⟨(R u121 Z2544 121),Z6115,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3758,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z989 52),Z4679,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1813 u107 107),Z5298,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2755,Z6780,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),(R Z4007 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z4836 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,Z5450,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6924,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4206,Z599,Z599⟩,⟨Z1427,Z4996,Z1427,Z1427⟩,⟨(R u121 Z2126 121),Z5655,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7207,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7583,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5181 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z6331,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z1072,(R Z4746 u76 76),Z1072,Z1072⟩,⟨Z1829,(R Z5338 u90 90),Z1829,Z1829⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6807,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4055,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R (R Z4872 u76 76) u107 107),Z1222,Z1222⟩,⟨Z1960,Z5494,Z1960,Z1960⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6985,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z649,(R Z4262 u90 90),Z649,Z649⟩,⟨Z1490,Z5052,Z1490,Z1490⟩,⟨(R u48 Z2247 48),Z5696,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3388,(R Z7253 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7674,(R u65 Z64 65)⟩,⟨Z897,(R Z4518 u107 107),Z897,Z897⟩,⟨(R Z1733 u42 42),Z5216,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2660 u116 116),Z6531,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1102 u30 30),(R (R Z4768 u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1855,(R Z5367 u90 90),Z1855,Z1855⟩,⟨(R Z2851 u63 63),Z6858,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4103,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1282 u90 90),(R Z4913 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u7 Z1996 7),Z5534,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7072 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z683,(R Z4306 u90 90),Z683,Z683⟩,⟨Z1559,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1559,Z1559⟩,⟨Z2320,(R Z5792 u107 107),Z2320,Z2320⟩,⟨Z3439,(R Z7322 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7753 u28 28),Z141⟩,⟨Z958,(R Z4602 u107 107),Z958,Z958⟩,⟨Z1754,Z5250,Z1754,Z1754⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6733,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3975 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z4799 u76 76),Z1126,Z1126⟩,⟨Z1897,(R Z5413 u90 90),Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z6895,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4147 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1372,Z4955,Z1372,Z1372⟩,⟨(R u56 (R u48 Z2047 48) 56),Z5594,(R u56 (R u48 Z2047 48) 56),(R u56 (R u48 Z2047 48) 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7176,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4363,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,(R Z5109 u84 84),Z1591,Z1591⟩,⟨(R u48 Z2469 48),Z5864,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3489,Z7403,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7496,(R u65 Z19 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z4416,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1644,(R Z5144 u84 84),Z1644,Z1644⟩,⟨(R u121 Z2551 121),(R Z6195 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3762,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1034,Z4695,Z1034,Z1034⟩,⟨(R Z1817 u107 107),Z5305,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2764,Z6786,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R Z4026 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z4843 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6928,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z623,Z4223,Z623,Z623⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5004,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u106 Z2171 106),Z5661,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7591 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4462,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1677 1),(R Z5193 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2620 52),Z6359,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z293,Z3832,Z293,Z293⟩,⟨Z1076,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1076,Z1076⟩,⟨Z1833,(R Z5344 u90 90),Z1833,Z1833⟩,⟨(R u62 Z2792 62),Z6818,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4063,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R Z4881 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨(R (R Z3094 u28 28) u64 64),Z7016,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z654,(R Z4270 u90 90),Z654,Z654⟩,⟨(R Z1498 u125 125),(R Z5060 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2259 48),(R Z5717 u107 107),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3415,Z7273,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7696 u28 28),(R u65 Z68 65)⟩,⟨(R Z913 u84 84),Z4529,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1738 u42 42),Z5223,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2664 u116 116),Z6609,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,(R Z4776 u76 76),Z1106,Z1106⟩,⟨(R Z1865 u116 116),(R (R Z5382 u90 90) u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u127 Z2866 127),Z6874,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z500,(R Z4122 u84 84),Z500,Z500⟩,⟨(R Z1312 u28 28),(R Z4921 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u71 Z2013 71),Z5561,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7082,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4315,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1578 u63 63),(R (R Z5084 u84 84) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2339,(R Z5805 u107 107),Z2339,Z2339⟩,⟨Z3446,Z7334,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R Z7762 u28 28),Z162⟩,⟨(R Z967 u84 84),(R Z4615 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z1758 106),Z5256,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6738 u28 28),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3983 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z4807 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1902,Z5431,Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z550,(R Z4170 u84 84),Z550,Z550⟩,⟨Z1377,Z4964,Z1377,Z1377⟩,⟨(R Z2078 u112 112),Z5604,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3319,Z7189,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4374,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1597 127),(R Z5115 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6031,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3501,Z7416,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,Z7436,(R u1 Z5 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z4386 u107 107),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5125 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6057,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,Z7833,(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 Z974 52),Z4635,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1787,(R Z5277 u107 107),Z1787,Z1787⟩,⟨Z2740,Z6751,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z342 7),(R Z3994 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4821 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,Z5439,Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z559,(R Z4190 u90 90),Z559,Z559⟩,⟨Z1387,Z4985,Z1387,Z1387⟩,⟨Z2083,Z5628,Z2083,Z2083⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,Z7517,(R u65 Z25 65)⟩,⟨Z811,Z4426,Z811,Z811⟩,⟨Z1653,(R (R Z5163 u84 84) u107 107),Z1653,Z1653⟩,⟨Z2592,Z6271,Z2592,Z2592⟩⟩,⟨⟨Z268,Z3801,Z268,Z268⟩,⟨Z1051,Z4715,Z1051,Z1051⟩,⟨Z1822,(R (R Z5318 u90 90) u107 107),Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z6795,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4036 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z4851 u76 76),Z1193,Z1193⟩,⟨Z1949,(R Z5476 u107 107),Z1949,Z1949⟩,⟨(R u57 Z3032 57),(R Z6949 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z632,Z4246,Z632,Z632⟩,⟨(R Z1469 u30 30),(R Z5027 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5678 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3376,Z7233,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7613,(R u1 Z41 1)⟩,⟨Z869,(R Z4480 u107 107),Z869,Z869⟩,⟨(R u65 Z1698 65),(R Z5202 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z6409 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1089,(R (R Z4757 u76 76) u84 84),Z1089,Z1089⟩,⟨(R u52 Z1838 52),(R Z5355 u90 90),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2816 126),(R Z6841 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z443,Z4078,Z443,Z443⟩,⟨(R u57 Z1242 57),(R Z4899 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1976 u110 110),Z5521,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7043 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4290 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R Z5067 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5738,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3425,(R Z7297 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,(R Z7734 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z4546,Z919,Z919⟩,⟨Z1744,(R Z5238 u107 107),Z1744,Z1744⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6717,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R (R Z4788 u76 76) u90 90),Z1115,Z1115⟩,⟨(R Z1870 u116 116),(R Z5391 u90 90),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6888,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z517,(R Z4131 u84 84),Z517,Z517⟩,⟨Z1359,(R Z4940 u90 90),Z1359,Z1359⟩,⟨(R u71 Z2022 71),Z5579,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7123,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨Z705,(R Z4334 u107 107),Z705,Z705⟩,⟨(R u127 Z1583 127),(R Z5094 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z5826,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3455,Z7342,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z7449 u28 28),(R u1 Z12 1)⟩,⟨(R u48 Z774 48),Z4399,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1635,(R Z5132 u84 84),Z1635,Z1635⟩,⟨(R u121 Z2538 121),Z6079,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z982,Z4644,Z982,Z982⟩,⟨Z1791,Z5286,Z1791,Z1791⟩,⟨Z2748,Z6759,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z362 71),(R Z4002 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z4830 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1923,Z5446,Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4199,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5645,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3335,Z7203,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,Z7547,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z4439,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,(R Z5170 u84 84),Z1657,Z1657⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6309 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z285,Z3808,Z285,Z285⟩,⟨Z1064,(R Z4739 u76 76),Z1064,Z1064⟩,⟨(R u52 Z1826 52),(R Z5323 u90 90),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2780 62),Z6801,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4050 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1202 56),(R Z4857 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1954,Z5483,Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z6975,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,(R Z4255 u90 90),Z644,Z644⟩,⟨Z1484,Z5043,Z1484,Z1484⟩,⟨(R Z2210 u47 47),Z5685,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7647 u28 28),(R u1 Z45 1)⟩,⟨Z879,Z4495,Z879,Z879⟩,⟨(R u65 Z1704 65),Z5210,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6473,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z3861,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),(R (R Z4763 u76 76) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1849,(R Z5361 u90 90),Z1849,Z1849⟩,⟨(R u56 Z2826 56),Z6851,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z462 u42 42),Z4098,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1277 121),(R Z4909 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1987 7),Z5527,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),Z7068,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4298 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1553,(R (R Z5075 u84 84) u90 90),Z1553,Z1553⟩,⟨(R Z2316 u47 47),Z5745,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3433,(R Z7310 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R Z7742 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,(R Z4591 u107 107),Z940,Z940⟩,⟨Z1751,Z5245,Z1751,Z1751⟩,⟨(R u52 Z2676 52),Z6723,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3931,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R (R Z4794 u76 76) u90 90),Z1123,Z1123⟩,⟨Z1888,(R Z5404 u90 90),Z1888,Z1888⟩,⟨(R u56 Z2894 56),Z6892,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4139 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1368,(R Z4947 u90 90),Z1368,Z1368⟩,⟨(R u48 Z2041 48),Z5590,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7158,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1588 127),(R Z5103 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z5853,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3471,Z7378,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3533,Z7469,(R u1 Z16 1)⟩,⟨Z779,Z4407,Z779,Z779⟩,⟨Z1640,(R Z5140 u84 84),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6175,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3759,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨Z1814,Z5299,Z1814,Z1814⟩,⟨Z2757,Z6782,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4014 u76 76) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z4838 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,Z5452,Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6925,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z609,Z4210,Z609,Z609⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z4997,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z5657,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z7208,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4450,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5183 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6335,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨Z1073,(R Z4747 u76 76),Z1073,Z1073⟩,⟨(R u52 Z1830 52),(R Z5340 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6808 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4058 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R (R Z4874 u76 76) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z6993 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z651,(R Z4263 u90 90),Z651,Z651⟩,⟨(R Z1495 u125 125),(R (R Z5057 u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u48 Z2248 48),Z5698,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3390,(R Z7256 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7690 u28 28),(R u65 Z65 65)⟩,⟨Z909,(R Z4519 u107 107),Z909,Z909⟩,⟨(R Z1734 u42 42),Z5217,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2661 u116 116),(R Z6549 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z4771 u76 76),Z1103,Z1103⟩,⟨Z1857,(R Z5368 u90 90),Z1857,Z1857⟩,⟨(R u127 Z2862 127),Z6864,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z4915 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u71 Z2007 71),Z5540,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3201 126),Z7075,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z686,(R Z4307 u90 90),Z686,Z686⟩,⟨Z1564,(R (R Z5080 u84 84) u90 90),Z1564,Z1564⟩,⟨(R u111 Z2332 111),(R Z5794 u107 107),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3441,Z7326,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z156,Z3675,(R Z7754 u28 28),Z156⟩,⟨Z961,(R Z4603 u107 107),Z961,Z961⟩,⟨(R u106 Z1755 106),Z5252,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u52 Z2681 52),Z6734,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z334,(R (R Z3978 u76 76) u84 84),Z334,Z334⟩,⟨Z1127,(R Z4801 u76 76),Z1127,Z1127⟩,⟨Z1898,Z5419,Z1898,Z1898⟩,⟨(R u57 Z2936 57),Z6896,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4154 u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,Z4958,Z1373,Z1373⟩,⟨Z2057,Z5596,Z2057,Z2057⟩,⟨(R u126 Z3303 126),(R Z7178 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4370,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1592 127),(R Z5110 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u48 Z2472 48),Z5955,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3495,Z7404,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7502 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z807 u76 76) u112 112),Z4422,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1646,(R Z5146 u84 84),Z1646,Z1646⟩,⟨Z2556,Z6213,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3763,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z4702,Z1044,Z1044⟩,⟨Z1818,Z5308,Z1818,Z1818⟩,⟨(R Z2766 u125 125),Z6788,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4027 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z4844 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1939,Z5459,Z1939,Z1939⟩,⟨Z3018,(R Z6936 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4230,Z625,Z625⟩,⟨(R (R Z1445 u76 76) u84 84),Z5006,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u106 Z2177 106),(R Z5672 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3606,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4463,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5195 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2623 52),(R Z6363 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨Z1077,(R (R Z4753 u76 76) u84 84),Z1077,Z1077⟩,⟨(R u52 Z1834 52),(R Z5346 u90 90),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2803 126),(R Z6829 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4066,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4889 u76 76),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z1971 u110 110),Z5504,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3107,Z7017,Z3107,Z3107⟩⟩,⟨⟨Z657,(R Z4271 u90 90),Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5061 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2260 48),(R Z5719 u107 107),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3417,Z7278,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7698,(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4531,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1739,Z5227,Z1739,Z1739⟩,⟨Z2665,Z6635,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1107,(R Z4778 u76 76),Z1107,Z1107⟩,⟨Z1866,(R (R Z5384 u90 90) u107 107),Z1866,Z1866⟩,⟨(R u127 Z2868 127),Z6884,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z503,(R Z4123 u84 84),Z503,Z503⟩,⟨(R (R Z1314 u28 28) u30 30),Z4925,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u71 Z2016 71),Z5562,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u111 Z3243 111) 127),Z7083,(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩,⟨⟨(R Z701 u110 110),Z4318,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1579 u63 63),(R (R Z5086 u84 84) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5809 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,Z7335,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z163,Z3718,Z7777,Z163⟩,⟨(R Z968 u84 84),Z4626,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1761,Z5260,Z1761,Z1761⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6741,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3986 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z4811 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1903,Z5432,Z1903,Z1903⟩,⟨(R u57 Z2943 57),Z6903,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z551,(R Z4171 u84 84),Z551,Z551⟩,⟨Z1378,Z4967,Z1378,Z1378⟩,⟨(R Z2079 u120 120),Z5606,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3321,Z7191,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1598 127),(R (R Z5118 u84 84) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6039,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3503,Z7418,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,Z7437,(R u1 Z6 1)⟩,⟨Z758,(R Z4387 u107 107),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5127 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6059,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z976,Z4641,Z976,Z976⟩,⟨Z1788,(R Z5279 u107 107),Z1788,Z1788⟩,⟨Z2741,Z6753,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z343 7),(R Z3995 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z4824 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1920,Z5441,Z1920,Z1920⟩,⟨(R u57 Z2948 57),Z6911,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z561,(R Z4191 u90 90),Z561,Z561⟩,⟨Z1388,Z4986,Z1388,Z1388⟩,⟨(R u57 Z2095 57),Z5630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,Z7198,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,Z7521,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4427,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1654,(R Z5166 u84 84),Z1654,Z1654⟩,⟨Z2593,Z6275,Z2593,Z2593⟩⟩,⟨⟨Z269,Z3803,Z269,Z269⟩,⟨Z1054,Z4716,Z1054,Z1054⟩,⟨Z1823,(R Z5319 u90 90),Z1823,Z1823⟩,⟨Z2772,(R Z6796 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z395 1),(R Z4042 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1195 56),(R Z4853 u76 76),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1950,(R Z5477 u107 107),Z1950,Z1950⟩,⟨(R u57 Z3033 57),Z6952,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,Z4247,Z635,Z635⟩,⟨(R Z1470 u30 30),Z5030,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5681,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7626,(R u1 Z42 1)⟩,⟨Z873,Z4484,Z873,Z873⟩,⟨(R u65 Z1700 65),(R Z5204 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R Z6411 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1092,(R (R (R Z4759 u76 76) u84 84) u107 107),Z1092,Z1092⟩,⟨Z1845,(R Z5357 u90 90),Z1845,Z1845⟩,⟨(R u126 Z2818 126),(R Z6843 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z452,Z4079,Z452,Z452⟩,⟨(R u57 Z1248 57),(R Z4904 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,(R Z5523 u107 107),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7048,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4291 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5068 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z5739,Z2295,Z2295⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,(R Z7736 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4547,Z926,Z926⟩,⟨(R u106 Z1746 106),Z5239,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6718,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3898,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1118,Z1118⟩,⟨Z1871,(R Z5393 u90 90),Z1871,Z1871⟩,⟨(R u56 Z2888 56),Z6889,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z518,(R Z4134 u84 84),Z518,Z518⟩,⟨(R Z1363 u28 28),(R Z4941 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5582,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z7133 u28 28),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4339,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1584,(R Z5096 u84 84),Z1584,Z1584⟩,⟨(R u62 (R u48 Z2364 48) 62),Z5828,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3456,Z7347,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z7454,(R u1 Z13 1)⟩,⟨Z775,Z4402,Z775,Z775⟩,⟨Z1637,(R Z5133 u84 84),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6083,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z194,Z3741,Z194,Z194⟩,⟨(R u52 Z983 52),Z4675,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1794,Z5288,Z1794,Z1794⟩,⟨Z2749,Z6760,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),(R Z4004 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z4832 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,Z5448,Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4203,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1392,(R Z4993 u107 107),Z1392,Z1392⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5648,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3337,Z7204,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4440,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R Z5178 u84 84),Z1658,Z1658⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6311 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3809,Z287,Z287⟩,⟨Z1067,(R Z4743 u76 76),Z1067,Z1067⟩,⟨Z1827,(R Z5325 u90 90),Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z6802,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4051 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R (R Z4868 u76 76) u107 107),Z1203,Z1203⟩,⟨Z1956,Z5484,Z1956,Z1956⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z646,(R Z4258 u90 90),Z646,Z646⟩,⟨Z1485,Z5045,Z1485,Z1485⟩,⟨(R Z2212 u47 47),Z5693,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,Z7668,(R u65 Z62 65)⟩,⟨Z882,Z4506,Z882,Z882⟩,⟨Z1706,(R Z5213 u107 107),Z1706,Z1706⟩,⟨Z2658,(R Z6493 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1100 u30 30),(R (R Z4764 u76 76) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1851,(R (R Z5364 u90 90) u107 107),Z1851,Z1851⟩,⟨(R u56 Z2832 56),Z6856,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u106 Z473 106),Z4099,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1279 121),(R Z4910 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1990 7),Z5528,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3182 62),Z7069,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z679,(R Z4299 u90 90),Z679,Z679⟩,⟨Z1554,(R (R Z5076 u84 84) u90 90),Z1554,Z1554⟩,⟨(R Z2318 u47 47),Z5748,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3434,Z7314,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R Z7743 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z4598 u107 107),Z942,Z942⟩,⟨(R u106 Z1752 106),Z5247,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6725,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u71 Z331 71),Z3955,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z4795 u76 76) u90 90),Z1124,Z1124⟩,⟨Z1893,(R Z5406 u90 90),Z1893,Z1893⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6893,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4142 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1369,(R Z4950 u90 90),Z1369,Z1369⟩,⟨(R u56 Z2042 56),Z5592,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7163,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4354,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1589 127),(R (R Z5106 u84 84) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R u111 (R Z2449 u107 107) 111) u112 112),Z5855,(R (R u111 (R Z2449 u107 107) 111) u112 112),(R (R u111 (R Z2449 u107 107) 111) u112 112)⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,Z7490,(R u1 Z17 1)⟩,⟨Z787,Z4414,Z787,Z787⟩,⟨Z1642,(R Z5142 u84 84),Z1642,Z1642⟩,⟨(R u121 Z2548 121),Z6179,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3760,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,Z4687,Z1030,Z1030⟩,⟨(R Z1815 u107 107),Z5301,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2758,(R Z6783 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4015 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R (R Z4840 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1935,(R Z5455 u107 107),Z1935,Z1935⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6926,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z620,Z4211,Z620,Z620⟩,⟨(R (R Z1442 u84 84) u90 90),Z4998,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u106 Z2164 106),Z5658,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7589 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4451,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z5185 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,Z6351,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨Z1074,(R Z4749 u76 76),Z1074,Z1074⟩,⟨Z1831,(R Z5341 u90 90),Z1831,Z1831⟩,⟨(R u62 Z2789 62),Z6811,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4059 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4877 u76 76),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨Z3071,(R Z6995 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z652,(R Z4266 u90 90),Z652,Z652⟩,⟨(R Z1496 u125 125),(R Z5058 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u48 Z2249 48),Z5700,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4523,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1735,Z5218,Z1735,Z1735⟩,⟨(R Z2662 u116 116),(R Z6551 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1104,(R Z4772 u76 76),Z1104,Z1104⟩,⟨Z1859,(R Z5369 u90 90),Z1859,Z1859⟩,⟨Z2863,Z6865,Z2863,Z2863⟩⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4916 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u71 Z2010 71),(R Z5557 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3203 126),Z7077,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z689,(R Z4308 u90 90),Z689,Z689⟩,⟨Z1574,(R (R Z5082 u84 84) u90 90),Z1574,Z1574⟩,⟨(R u111 Z2334 111),(R Z5802 u107 107),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z158,Z3677,(R Z7755 u28 28),Z158⟩,⟨(R Z964 u84 84),(R Z4607 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z1756 106),Z5253,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u52 Z2682 52),Z6735,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3979 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R (R Z4804 u76 76) u107 107),Z1128,Z1128⟩,⟨Z1899,Z5425,Z1899,Z1899⟩,⟨(R u57 Z2937 57),Z6897,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z547,(R Z4166 u84 84),Z547,Z547⟩,⟨Z1375,Z4960,Z1375,Z1375⟩,⟨Z2069,Z5600,Z2069,Z2069⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z739 71),Z4371,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1594 127),(R Z5111 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6011,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3498,Z7407,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7505,(R u65 Z21 65)⟩,⟨(R Z808 u112 112),Z4423,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1649,(R (R Z5157 u84 84) u107 107),Z1649,Z1649⟩,⟨Z2560,Z6215,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3764,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z4703,Z1046,Z1046⟩,⟨Z1819,(R Z5314 u90 90),Z1819,Z1819⟩,⟨(R Z2767 u125 125),Z6789,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z386,(R Z4030 u76 76),Z386,Z386⟩,⟨(R u71 Z1174 71),(R Z4845 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1940,Z5462,Z1940,Z1940⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z626,Z4231,Z626,Z626⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5010,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5674 u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3372,Z7222,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3609,(R Z7593 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4464,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5196 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6375,Z2625,Z2625⟩⟩,⟨⟨Z295,Z3835,Z295,Z295⟩,⟨Z1079,(R (R Z4754 u76 76) u84 84),Z1079,Z1079⟩,⟨(R u52 Z1835 52),(R Z5350 u90 90),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2806 126),Z6834,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4067,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4890 u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z1972 u110 110),Z5509,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7026,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z663,(R (R Z4278 u90 90) u107 107),Z663,Z663⟩,⟨(R u126 Z1530 126),(R Z5062 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2261 48),(R Z5723 u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3420,Z7283,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7707,(R u65 Z70 65)⟩,⟨(R Z915 u90 90),Z4535,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1740 106),Z5229,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6653,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z4782 u76 76),Z1108,Z1108⟩,⟨(R Z1867 u116 116),(R (R Z5385 u90 90) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2869 127),Z6885,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z509,(R (R Z4126 u84 84) u90 90),Z509,Z509⟩,⟨Z1341,Z4929,Z1341,Z1341⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5564,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u127 Z3244 127),Z7084,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4322,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1580,(R Z5088 u84 84),Z1580,Z1580⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z5812 u107 107),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3451,Z7336,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z164,Z3719,Z7798,Z164⟩,⟨Z969,Z4627,Z969,Z969⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨Z2719,Z6743,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3988 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z4814 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1905,(R Z5434 u107 107),Z1905,Z1905⟩,⟨(R u57 Z2944 57),Z6905,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z553,(R Z4182 u84 84),Z553,Z553⟩,⟨Z1379,Z4977,Z1379,Z1379⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5619 u107 107),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3322,(R Z7192 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4378,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1600,(R Z5119 u84 84),Z1600,Z1600⟩,⟨(R (R u48 Z2480 48) u64 64),Z6041,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3505,Z7427,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42743 ok42743)
