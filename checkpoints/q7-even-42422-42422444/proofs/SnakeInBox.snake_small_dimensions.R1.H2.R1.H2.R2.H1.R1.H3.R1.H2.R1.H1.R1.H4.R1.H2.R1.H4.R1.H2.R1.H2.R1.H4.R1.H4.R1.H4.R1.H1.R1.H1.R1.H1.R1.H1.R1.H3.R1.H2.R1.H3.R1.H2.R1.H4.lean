import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s27267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557411659787) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1117019159478976552) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 1103475376321282056) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 7305703368091958116372) (lf 7986798647) (lf 7986798647))) (node (node (lf 13490069641) (lf 14630600715) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 1026930672914726964) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1103473179177041956) (lf 14966972619) (lf 14966972619)) (node (lf 3162391) (lf 792723701350400036) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 900819991501799478) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 7969624018563054534664) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490121) (lf 1071965575314260038) (lf 3490121) (lf 3490121))) (node (node (lf 8043492070650799079562) (lf 900814488306286632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 139652204838998) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498697) (lf 7453250292487068925960) (lf 57731273498697) (lf 57731273498697)) (lf 94568469331979))) (node (node (node (lf 1138823) (lf 1144014369366392843) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 954868685662060588) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 1103486371706159116) (lf 57729259987013) (lf 57729259987013)) (node (lf 1121531563521802424) (lf 738672809240461334) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 702640716170477700) (lf 125351439925259) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 7114244148) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522263958621798418) (lf 1103512761730449446) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3211559) (lf 7010555472807673069606) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670547) (lf 105563586117696) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 123158187917376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321433) (lf 7010438362724686807048) (lf 15101321433) (lf 15101321433)) (node (lf 3375461) (lf 8781623064364780814404) (lf 3375461) (lf 3375461))) (node (node (lf 6375612447) (lf 136347495333928) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 126458065141862) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 972878683709308936) (lf 15906676909) (lf 15906676909)) (lf 126454307012619))) (node (node (node (lf 2483134469) (lf 123158725189704) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 123156845740076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 134700107366420) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204243271870) (lf 8191327228716233981974) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695883) (lf 109961632350248) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1117019159478976564) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587159) (lf 16443179112) (lf 48934106587159) (lf 48934106587159)) (node (lf 3522861) (lf 7453376409769309945894) (lf 3522861) (lf 3522861))) (node (node (lf 12416376981) (lf 136353670201464) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 123159531028552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 6125039683181291503624) (lf 1876069) (lf 1876069)) (lf 3539307)) (node (node (lf 14966841503) (lf 119860189790248) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1144040757645852758) (lf 5033730115) (lf 5033730115)) (node (lf 16040960177) (lf 8191246156226359771144) (lf 16040960177) (lf 16040960177)) (lf 14228185128))) (node (node (node (lf 1105927) (lf 125358553784420) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 116560446799924) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 1103475377529241626) (lf 5033730061) (lf 5033730061)) (node (lf 3293449) (lf 792721502327144480) (lf 3293449) (lf 3293449))) (node (node (lf 10805715085) (lf 1035922482765021228) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622121) (lf 116560447225910) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564368585) (lf 134703731245130) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 101166881767472) (lf 3350935) (lf 3350935))) (node (node (lf 14564139169) (lf 126458870857830) (lf 14564139169) (lf 14564139169)) (node (lf 104466222497946) (lf 1026943873765376072) (lf 104466222497946) (lf 104466222497946)) (node (lf 61029808365607) (lf 738665112659066888) (lf 61029808365607) (lf 61029808365607)) (lf 3506553)) (node (node (lf 123708011454621) (lf 139646433148968) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853827) (lf 1117019166458445926) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795)) (lf 139646432772107)))) (node (node (node (node (lf 155659) (lf 15033491508) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 900814488306352172) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1103490769484300296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712130743) (lf 7969885233938512265236) (lf 16712130743) (lf 16712130743))) (node (node (lf 221195) (lf 125359359058020) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1144024264971190324) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1103490771363348516) (lf 16040845519) (lf 16040845519)) (node (lf 3293463) (lf 101166076461092) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 123157517402166) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 900825484362317888) (lf 12282388627) (lf 12282388627)) (node (lf 123710025195727) (lf 828743704423596040) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391821) (lf 130854232637544) (lf 3391821) (lf 3391821))) (node (node (lf 103914386186389) (lf 1035922479140667432) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200686117047) (lf 14631469162) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273269289) (lf 828759097586614280) (lf 57731273269289) (lf 57731273269289)) (lf 105563585773579))) (node (node (node (lf 1204363) (lf 123158188318784) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 8486367059599694495788) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 1103500665357533196) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007229) (lf 7231916392896497319958) (lf 2007229) (lf 2007229))) (node (node (lf 385041) (lf 126452897759334) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 126458467762228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1103500667370799146) (lf 14698569923) (lf 14698569923)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 123158725361736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 1116998268757917760) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709958062240) (lf 7969669054559328321544) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506533) (lf 8781560015069509140550) (lf 3506533) (lf 3506533))) (node (node (lf 4228112407) (lf 123157516566568) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1144050659022061688) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076833839) (lf 7231979435594699227144) (lf 61030076833839) (lf 61030076833839)) (lf 136349911810059))) (node (node (node (lf 4630814725) (lf 1035937874786959432) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 1026940573351444524) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1103475377260806166) (lf 13490495625) (lf 13490495625)) (node (lf 3187075) (lf 7231862351899992031258) (lf 3187075) (lf 3187075))) (node (node (lf 1433759) (lf 15033663528) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 954868686333149238) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 134702925938750) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260721) (lf 909818391173873702) (lf 3260721) (lf 3260721))) (node (node (lf 14563942551) (lf 125354795368534) (lf 14563942551) (lf 14563942551)) (node (lf 136902151184567) (lf 1117009269243183176) (lf 136902151184567) (lf 136902151184567)) (node (lf 13134550210374361710628) (lf 7231844327605877866504) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309935)) (node (node (lf 1297071879269629968) (lf 109958276907048) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624713411) (lf 136354476015736) (lf 13624713411) (lf 13624713411)) (node (lf 974947) (lf 8191264170624869285896) (lf 974947) (lf 974947)) (lf 14630871080))) (node (node (node (lf 581639) (lf 136353669906443) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 1026920777309929524) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1695823) (lf 1103500666297057306) (lf 1695823) (lf 1695823)) (node (lf 3244301) (lf 7969885240535582031904) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 105563585773620) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 1035927976699150390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 134705073422430) (lf 16711950553) (lf 16711950553)) (node (lf 3473729) (lf 891809490222497840) (lf 3473729) (lf 3473729))) (node (node (lf 972878685320429716) (lf 125354795417700) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1548461) (lf 8486529204579442917448) (lf 1548461) (lf 1548461)) (node (lf 108203214782563847118798886) (lf 828753600028393480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 123708011454609) (lf 14630600744) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111478853765) (lf 9371981942711529554020) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040053) (lf 765688909446594572) (lf 2040053) (lf 2040053)) (lf 900814492802809900)))) (node (node (node (node (lf 548883) (lf 136347495333899) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 1035922479140732972) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 134699302060040) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144050661371723958) (lf 999880488116797460) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1269899) (lf 15033524330) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 125358553464884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1843401) (lf 1103512761596231716) (lf 1843401) (lf 1843401)) (node (lf 3244315) (lf 855774096133701668) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 1116992773615976502) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 119860996079680) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202833862815) (lf 8191020976244990836744) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277145) (lf 7969885257028256448574) (lf 3277145) (lf 3277145))) (node (node (lf 846764701413228692) (lf 100059182432296) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292319) (lf 126458871316582) (lf 12819292319) (lf 12819292319)) (node (lf 66527500509225) (lf 7453277314084833198088) (lf 66527500509225) (lf 66527500509225)) (lf 14228357259))) (node (node (node (lf 1597587) (lf 1116998270033264704) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 9150485875051465343020) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 1103469879568367636) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438225983) (lf 999900282413105174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 136347495776267) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 15033253940) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 10256777044239291965446) (lf 1117002669220626504) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 1026943873228505152) (lf 105015642841255) (lf 105015642841255)) (node (lf 6778806339) (lf 6125012661583527231496) (lf 6778806339) (lf 6778806339)) (node (lf 3424615) (lf 999907975907491910) (lf 3424615) (lf 3424615))) (node (node (lf 10805829783) (lf 1144014369366392872) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 139652607492182) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584176538181550126) (lf 855758702970912776) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3489988619))) (node (node (node (lf 13221568645) (lf 1144024265575612488) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 123156845903916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328513094792527882) (lf 1103490770423824406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3285391) (lf 7231862355198526914592) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 136349911810088) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 900819986804178998) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 1103503967650562116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424565) (lf 1071947978162110502) (lf 3424565) (lf 3424565))) (node (node (lf 10805747849) (lf 139648446742614) (lf 10805747849) (lf 10805747849)) (node (lf 12819341483) (lf 1035937872303800392) (lf 12819341483) (lf 12819341483)) (node (lf 1099008066820260036) (lf 8191075019440519381000) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391859)) (node (node (lf 12953329823) (lf 14631469096) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 126458467795046) (lf 14161600707) (lf 14161600707)) (node (lf 1666396739890462770) (lf 8781623031379431981064) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125351036780555))) (node (node (node (lf 1630343) (lf 15033491542) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 105558888153140) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1103475377931894816) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 1450129) (lf 14631010356) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 119858982109238) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 5903588682303826657288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 104465953521726) (lf 3195205) (lf 3195205))) (node (node (lf 155033153003530) (lf 1117019161895043174) (lf 155033153003530) (lf 155033153003530)) (node (lf 12684992669) (lf 9371981927318366765128) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 7453232278088559411208) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 2885984291) (lf 126458870415400) (lf 2885984291) (lf 2885984291)) (node (lf 954873085387358340) (lf 9372063008604333998182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523817079) (lf 1071933684510949388) (lf 8523817079) (lf 8523817079)) (lf 123156846141484)))) (node (node (node (node (lf 1138821) (lf 100064618528822) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 954863188103839788) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177416278150) (lf 1103472078054785036) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 206716307161176) (lf 720658410730946582) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9887652990688889487364) (lf 139653010219134) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 14630436916) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159128375440) (lf 1103490771497566246) (lf 123159128375440) (lf 123159128375440)) (node (lf 3244321) (lf 972867686445547556) (lf 3244321) (lf 3244321))) (node (node (lf 151734014066692) (lf 105563585953856) (lf 151734014066692) (lf 151734014066692)) (node (lf 30239992635415) (lf 116561118314560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708908190) (lf 6051207670890045292552) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277151) (lf 972881980096708670) (lf 3277151) (lf 3277151))) (node (node (lf 1302559) (lf 14630158376) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 1035953272848695396) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630363545429098538) (lf 855785093397463048) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 15033663499))) (node (node (node (lf 1409359877) (lf 116561655455816) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 1026937274816561196) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098123534344) (lf 134702523645972) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 140204310388959) (lf 882787997316579350) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433745) (lf 94568469332008) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 125351439925300) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 134703463465030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3375405) (lf 8191210143922015158310) (lf 3375405) (lf 3375405))) (node (node (lf 12282224791) (lf 15034122396) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 9371972915721065496640) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789603) (lf 7305604282303086018568) (lf 15369789603) (lf 15369789603)) (node (lf 3359083) (lf 999917871512141912) (lf 3359083) (lf 3359083))) (node (node (lf 12819095707) (lf 1026926274868150312) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 1035953265466703958) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 17114718415) (lf 8191237149027105013768) (lf 17114718415) (lf 17114718415)) (lf 105557411561483))) (node (node (node (lf 11074183301) (lf 15034122375) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 1026915280154820652) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860593516682) (lf 1103512760656707606) (lf 119860593516682) (lf 119860593516682)) (node (lf 3178761) (lf 828753601639006240) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 116559776546860) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 119860995997750) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493385) (lf 1103503967784779846) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408183) (lf 909820590197129258) (lf 3408183) (lf 3408183))) (node (node (lf 14563844233) (lf 14631010410) (lf 14563844233) (lf 14563844233)) (node (lf 12819259547) (lf 123159933681736) (lf 12819259547) (lf 12819259547)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 12953329821) (lf 139652204838952) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 1144050659424714872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219)) (lf 126453166161960))) (node (node (node (lf 9740205138888510980100) (lf 139647037456470) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 116561654906932) (lf 11745468587) (lf 11745468587)) (node (lf 1695943) (lf 1103490771094913056) (lf 1695943) (lf 1695943)) (node (lf 3178773) (lf 828755800930730020) (lf 3178773) (lf 3178773))) (node (node (lf 5570207763) (lf 10469851188) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 123157516992566) (lf 11879686289) (lf 11879686289)) (node (lf 122060489179290) (lf 6493884492663606050824) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260743) (lf 107764488405060) (lf 3260743) (lf 3260743))) (node (node (lf 10537361555) (lf 1144050655263965304) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672815) (lf 125358553464918) (lf 69823216672815) (lf 69823216672815)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15033491467)) (node (node (lf 12013838499) (lf 1035953265466703912) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404100) (lf 1103466580228128776) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523800679) (lf 738671709728833556) (lf 8523800679) (lf 8523800679)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 286725) (lf 109960223064116) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 136347495776296) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 134702523547656) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986667575) (lf 7969786154746709934100) (lf 7986667575) (lf 7986667575))) (node (node (lf 900799099506311300) (lf 136354072559627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 1035937872303685684) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1103475378200330276) (lf 16040714443) (lf 16040714443)) (node (lf 3211543) (lf 8781442902787499622436) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 116560447635510) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 9371972910223507357750) (lf 3557187619) (lf 3557187619)) (node (lf 1576312102153994270) (lf 630578721601978376) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3162443) (lf 999917876880851032) (lf 3162443) (lf 3162443))) (node (node (lf 88521223397525) (lf 116559775629352) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114341567) (lf 15034171604) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 7969759126551875895304) (lf 57731273498665) (lf 57731273498665)) (lf 10469408779))) (node (node (node (lf 1204359) (lf 900825487650652224) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 864785692227010604) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 1103489670241091596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1121531563521802424) (lf 828753600967917590) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 774698310208405636) (lf 1117018059967332363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 139646433148980) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 134702523826218) (lf 14698586323) (lf 14698586323)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 14295474325) (lf 116561655595080) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 1026926274868330560) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179297) (lf 7231799291609604079624) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391845) (lf 999906876395864132) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 139646432870440) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1117019165653139558) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 999900281473581064) (lf 1957999) (lf 1957999)) (lf 126454307315814))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1026915279752052780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1103469879702585366) (lf 14564270279) (lf 14564270279)) (node (lf 140204243140798) (lf 972859989864153110) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1302663) (lf 14228357160) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1144040757645852724) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 134706147819630) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178801) (lf 7969885243834116915238) (lf 3178801) (lf 3178801))) (node (node (lf 14563860629) (lf 139652205084798) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 1026937276695609416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139018789) (lf 6272613635771236352008) (lf 57731139018789) (lf 57731139018789)) (lf 3162479)) (node (node (lf 1318945) (lf 123158724673576) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 125359359737956) (lf 5570601027) (lf 5570601027)) (node (lf 1958065) (lf 891787499989942280) (lf 1958065) (lf 1958065)) (lf 5771689991))) (node (node (node (lf 73735) (lf 126458065109003) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 100061329932340) (lf 57727649128485) (lf 57727649128485)) (node (lf 614413) (lf 134702523695130) (lf 614413) (lf 614413)) (node (lf 3326217) (lf 891813892027105312) (lf 3326217) (lf 3326217))) (node (node (lf 11879456909) (lf 94568469839916) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 1144030865799495734) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 1103512764146368586) (lf 16711885013) (lf 16711885013)) (node (lf 3375425) (lf 855780693203468336) (lf 3375425) (lf 3375425))) (node (node (lf 14564139145) (lf 15033663594) (lf 14564139145) (lf 14564139145)) (node (lf 103366039781530) (lf 1035951073020133448) (lf 103366039781530) (lf 103366039781530)) (node (lf 56631493189671) (lf 8781388844198808289288) (lf 56631493189671) (lf 56631493189671)) (lf 3539321)) (node (node (lf 12953329809) (lf 15034171432) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 136354475212906) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859763) (lf 7305658327697637818380) (lf 1859763) (lf 1859763)) (lf 139647305891880)))) (node (node (node (node (lf 286731) (lf 125351036878859) (lf 286731) (lf 286731)) (node (lf 29139809902627) (lf 116559775694892) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768226848774) (lf 1103492968507588616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114783975) (lf 8191246162823429537812) (lf 17114783975) (lf 17114783975))) (node (node (lf 352267) (lf 126458870685798) (lf 352267) (lf 352267)) (node (lf 11068262641749675245580) (lf 14227783732) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101190345) (lf 1103492970386636836) (lf 15101190345) (lf 15101190345)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 1026920781068402742) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 1008916280579260480) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 7231790284410349322248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277139) (lf 7305793463174249873470) (lf 3277139) (lf 3277139))) (node (node (lf 88521223348365) (lf 94565113888808) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 136354073313400) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500738633) (lf 7010555456314998652936) (lf 66527500738633) (lf 66527500738633)) (lf 109961632866376))) (node (node (node (lf 1335435) (lf 1026926274868150283) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 954873083708637228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 1103503963892465676) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941693) (lf 792716004769005590) (lf 1941693) (lf 1941693))) (node (node (lf 647185) (lf 126450951569419) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 14630600756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 134701583761450) (lf 14698569875) (lf 14698569875)) (node (lf 3408169) (lf 891813892429758502) (lf 3408169) (lf 3408169))) (node (node (lf 47832447049751) (lf 1026930676673052744) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 123159933616192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3539301) (lf 8191327255104513048646) (lf 3539301) (lf 3539301))) (node (node (lf 6375596055) (lf 1026920777309929512) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 15034171478) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438291535) (lf 7305766411889671651336) (lf 69826438291535) (lf 69826438291535)) (lf 136349911965816))) (node (node (node (lf 9463472261) (lf 109960223342664) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1035947772606201900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270217) (lf 134702523662358) (lf 14564270217) (lf 14564270217)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 125354795368488) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 864791189785149494) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1103490773510832196) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309873) (lf 8781559997477323096102) (lf 3309873) (lf 3309873))) (node (node (lf 12416376969) (lf 126454307012694) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 1144030867007455304) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 7305631303900850290696) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342703)) (node (node (lf 10805829789) (lf 1117002666804314152) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 139653010899070) (lf 14161584323) (lf 14161584323)) (node (lf 974899) (lf 909801898499457032) (lf 974899) (lf 974899)) (lf 15033491496))) (node (node (node (lf 1122439) (lf 136353670062200) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929636) (lf 1144014369366392884) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 134700510019610) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 891800694129475616) (lf 3293453) (lf 3293453))) (node (node (lf 1187977) (lf 109961632350260) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681342992) (lf 1144014369366655030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 134706147213416) (lf 16711885001) (lf 16711885001)) (node (lf 3522881) (lf 972874283515314224) (lf 3522881) (lf 3522881))) (node (node (lf 972878684649324680) (lf 1117018062383415396) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548445) (lf 9150611991234194735176) (lf 1548445) (lf 1548445)) (node (lf 108203214755541699262988326) (lf 7010510420318724866056) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359103)) (node (node (lf 8265006124671624773776) (lf 136354072559656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 1117018059967381604) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007269) (lf 792710507210866700) (lf 2007269) (lf 2007269)) (lf 116559775629323)))) (node (node (node (node (lf 548899) (lf 136348770959412) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 94565113954348) (lf 55528894308389) (lf 55528894308389)) (node (lf 927851487757353094) (lf 1103512759717183496) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 1400971) (lf 136354475335800) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 126458065109044) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101141137) (lf 1103475378334548006) (lf 15101141137) (lf 15101141137)) (node (lf 3277083) (lf 882795693897973796) (lf 3277083) (lf 3277083))) (node (node (lf 7748434236364146507923) (lf 1144014371380248630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 123159530963008) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202699612367) (lf 666607518621007880) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342681) (lf 8191246185913173721150) (lf 3342681) (lf 3342681))) (node (node (lf 846764701413228684) (lf 105557411659816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325175) (lf 15034122346) (lf 17114325175) (lf 17114325175)) (node (lf 13282128667113555558440) (lf 7969786148149640167432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 10470088790))) (node (node (node (lf 1597603) (lf 116561654906887) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 9371846803936382615596) (lf 56627600613411) (lf 56627600613411)) (node (lf 12101532535098123534404) (lf 1103472078591655956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1720444884563640414) (lf 101165136936982) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 136354475212852) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 134701986414640) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 101166210678822) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 1144024266984898632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 8486529200181396406336) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 6272586614173472079880) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 1071965570348154950) (lf 3457383) (lf 3457383))) (node (node (lf 12819112095) (lf 116561117970472) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 125359358771286) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114718439) (lf 7305793433487435923464) (lf 17114718439) (lf 17114718439)) (lf 9328558120))) (node (node (node (lf 10000375941) (lf 14228185174) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1117015864433901612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439491) (lf 1103500666028621846) (lf 120410416439491) (lf 120410416439491)) (node (lf 3318163) (lf 7305649331493499338784) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 139648446742568) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1008916279908171830) (lf 16040452267) (lf 16040452267)) (node (lf 189121973370952) (lf 134703328591940) (lf 189121973370952) (lf 189121973370952)) (node (lf 3473717) (lf 792726999885283370) (lf 3473717) (lf 3473717))) (node (node (lf 12416458901) (lf 15034171548) (lf 12416458901) (lf 12416458901)) (node (lf 12819341467) (lf 109958277021768) (lf 12819341467) (lf 12819341467)) (node (lf 1099008066820260004) (lf 720650714149552136) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424627)) (node (node (lf 15100813471) (lf 15034122280) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1117019166055792742) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 1071931485487693832) (lf 2023669) (lf 2023669)) (lf 125353654517800))) (node (node (node (lf 1122313) (lf 125351037157387) (lf 1122313) (lf 1122313)) (node (lf 10994466657705893576714) (lf 119859652853812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 134702523744288) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 15033663540) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 1117012566570106934) (lf 12953460911) (lf 12953460911)) (node (lf 122610245001371) (lf 6051162634893771505672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 891820490707484740) (lf 3162439) (lf 3162439))) (node (node (lf 1270031589404983306) (lf 1144040759659315302) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1564735) (lf 1144024264971468872) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7969741112153366380552) (lf 131407143297191) (lf 131407143297191)) (lf 3473791)) (node (node (lf 2886000675) (lf 15033253928) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1103458883646619656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121147495) (lf 7305586274501646270484) (lf 8121147495) (lf 8121147495)) (lf 1026915279751708683)))) (node (node (node (node (lf 1204357) (lf 123157517230134) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 819749695953223724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 1103473177566429196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307046488) (lf 6125057705276382412822) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 95118293082253) (lf 139653010145291) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 15033090100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103492970520854566) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 1071946878650482724) (lf 3277089) (lf 3277089))) (node (node (lf 1243022085866012676) (lf 123158188490816) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638307581975) (lf 1117009268706312256) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479582) (lf 6124994647185017716744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 15032811560) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 125358553514084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630361895557480490) (lf 882806691161735176) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15033663627))) (node (node (node (lf 2483101701) (lf 109960223178824) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 116559776137260) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101532535098123517960) (lf 1103486372243030036) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140204310257855) (lf 7969885235038023893014) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695889) (lf 10469408808) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1117018059967332404) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 134703731900490) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391789) (lf 855775195645329446) (lf 3391789) (lf 3391789))) (node (node (lf 819742003734659206) (lf 125358553923684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1035933474525855808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 7453178234893030866952) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 1071975465952804952) (lf 3391851) (lf 3391851))) (node (node (lf 14966579355) (lf 1035933474257109032) (lf 14966579355) (lf 14966579355)) (node (lf 869298094524989600) (lf 1144039658134208598) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 17114718383) (lf 882780300735184904) (lf 17114718383) (lf 17114718383)) (lf 105562444922920))) (node (node (node (lf 13221666949) (lf 15034122379) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860392116362) (lf 1103469879971020826) (lf 119860392116362) (lf 119860392116362)) (node (lf 3211529) (lf 7305658338692754096160) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 119858311430188) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 123159530881078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930389) (lf 134703462809670) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424567) (lf 972870984980430890) (lf 3424567) (lf 3424567))) (node (node (lf 14564139157) (lf 136354072854648) (lf 14564139157) (lf 14564139157)) (node (lf 12819194011) (lf 1026940575230492744) (lf 12819194011) (lf 12819194011)) (node (lf 61029942616135) (lf 828752500516749320) (lf 61029942616135) (lf 61029942616135)) (lf 3424633)) (node (node (lf 15100813469) (lf 14630436904) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1035953273654001764) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651)) (lf 136348502523944))) (node (node (node (lf 79791760605864921497911300) (lf 15034171531) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 109956934729780) (lf 11611234467) (lf 11611234467)) (node (lf 1827023) (lf 1103500666699710496) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 765702103586127908) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 136349911810100) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 1117015865104990262) (lf 12953460881) (lf 12953460881)) (node (lf 120410617757850) (lf 7010393326728413020168) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511))) (node (node (lf 14698127515) (lf 94561490010152) (lf 14698127515) (lf 14698127515)) (node (lf 69823216672799) (lf 126458065109078) (lf 69823216672799) (lf 69823216672799)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 10470088744)) (node (node (lf 15235063971) (lf 125351439925288) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103469878763061256) (lf 1630279) (lf 1630279)) (node (lf 8523800663) (lf 828753600833699860) (lf 8523800663) (lf 8523800663)) (lf 94565113888779))))) (node (node (node (node (node (lf 548869) (lf 109955995041803) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 819749693805723692) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1103486371437723656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114800375) (lf 7305793440084505690132) (lf 17114800375) (lf 17114800375))) (node (node (lf 1138699) (lf 136354072715384) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 109958276907060) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 134702523777060) (lf 14966972615) (lf 14966972615)) (node (lf 3227927) (lf 882806693040783396) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 100066027814966) (lf 12013707411) (lf 12013707411)) (node (lf 1499315) (lf 9150620988537844842550) (lf 1499315) (lf 1499315)) (node (lf 12913288357382309134366) (lf 5534689829625983565832) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195211) (lf 118759604682840) (lf 3195211) (lf 3195211))) (node (node (lf 88521223397517) (lf 119858310512680) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 125358957035620) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500755017) (lf 8191120055436793167880) (lf 66527500755017) (lf 66527500755017)) (lf 100066028216374))) (node (node (node (lf 1335431) (lf 116561117970439) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 981890283426283564) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 1103490769752735756) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905573990584) (lf 7010510428015306260502) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 774704907479523466) (lf 1117018061242564708) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 15034171444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1103489672254357546) (lf 14295916739) (lf 14295916739)) (node (lf 3260711) (lf 792724800862027814) (lf 3260711) (lf 3260711))) (node (node (lf 14295408773) (lf 109961632464968) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 1035933474257289280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321377) (lf 7305586267904576503816) (lf 15101321377) (lf 15101321377)) (node (lf 3424613) (lf 7969903275824812474438) (lf 3424613) (lf 3424613))) (node (node (lf 4228112411) (lf 116560446799912) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1144040763417411686) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438324327) (lf 101164197412872) (lf 69826438324327) (lf 69826438324327)) (lf 10469851147))) (node (node (node (lf 2483200005) (lf 1026930672914726923) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1035922479141011500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 1103472078725873686) (lf 13490512009) (lf 13490512009)) (node (lf 140203706269886) (lf 999881587628425238) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1433735) (lf 10469687336) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 136347495776308) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1103489673596534846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211569) (lf 8191246172719034187814) (lf 3211569) (lf 3211569))) (node (node (lf 10805764233) (lf 14631010390) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 1035944475950366792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339076) (lf 6493974564656153624584) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244399)) (node (node (lf 1297071879269629968) (lf 1026930672914726952) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033746499) (lf 126458871365734) (lf 5033746499) (lf 5033746499)) (node (lf 1941681) (lf 8781541966586139164680) (lf 1941681) (lf 1941681)) (lf 9060401192))) (node (node (node (lf 188423) (lf 14227947531) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 119858981683252) (lf 57727112224777) (lf 57727112224777)) (node (lf 565261) (lf 1103486372645683226) (lf 565261) (lf 565261)) (node (lf 3178765) (lf 7969876233336327274528) (lf 3178765) (lf 3178765))) (node (node (lf 1187981) (lf 1116987276057837612) (lf 1187981) (lf 1187981)) (node (lf 26941055115281) (lf 123157516828726) (lf 26941055115281) (lf 26941055115281)) (node (lf 136904298930377) (lf 134704670769240) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408193) (lf 7969876242132420296752) (lf 3408193) (lf 3408193))) (node (node (lf 828750302433935496) (lf 136354475507832) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104465551409306) (lf 123158724952136) (lf 104465551409306) (lf 104465551409306)) (node (lf 61029808136231) (lf 6272640657369000624136) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 15100813457) (lf 125358956118056) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 139653010145386) (lf 125908377182403) (lf 125908377182403)) (node (lf 1728691) (lf 747674510937079820) (lf 1728691) (lf 1728691)) (lf 94561490010123)))) (node (node (node (node (lf 548875) (lf 125353654517812) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 119858310578220) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 1103500665089097736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783927) (lf 891794097059708948) (lf 17114783927) (lf 17114783927))) (node (node (lf 614411) (lf 15033491562) (lf 614411) (lf 614411)) (node (lf 1351106279510458404) (lf 14631469108) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695945) (lf 1103500666968145956) (lf 1695945) (lf 1695945)) (node (lf 3162395) (lf 7305766427282834440228) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 1035927980323160118) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 8486403099391829803072) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 7305577260705321746440) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178841) (lf 7969876249829001691198) (lf 3178841) (lf 3178841))) (node (node (lf 103914654638221) (lf 1116987273641295912) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117023) (lf 139652608196734) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500738601) (lf 7231916385199915925512) (lf 66527500738601) (lf 66527500738601)) (lf 109961632899144))) (node (node (node (lf 1597579) (lf 105560230330379) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 900814489246040108) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 134699570495500) (lf 48933166948361) (lf 48933166948361)) (node (lf 16376496316) (lf 891813891356016662) (lf 16376496316) (lf 16376496316))) (node (node (lf 385055) (lf 126453166194790) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 139652607492148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981901281160872082) (lf 1103512761998884906) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))) (node (node (lf 10256632915856606773254) (lf 1035937875927810120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1026940574693621824) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 675614717875765256) (lf 6913040483) (lf 6913040483)) (node (lf 3359079) (lf 972886378143219782) (lf 3359079) (lf 3359079))) (node (node (lf 6375858207) (lf 1035927976698888232) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 125358956118102) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438291503) (lf 7453340364479616499720) (lf 69826438291503) (lf 69826438291503)) (lf 94560953106443))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 119858311020588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 1103486372377247766) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3227907) (lf 8191210137324945391642) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 126454307012648) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 981890284097372214) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1103492972534120516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 8191327237512327004198) (lf 3375413) (lf 3375413))) (node (node (lf 14563860617) (lf 10469851222) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 123158724788296) (lf 16711688377) (lf 16711688377)) (node (lf 1603338648727093284) (lf 7453205256490795139080) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3482023)) (node (node (lf 106113677910173) (lf 1144024264971190312) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 125358956167268) (lf 15235326147) (lf 15235326147)) (node (lf 811059) (lf 8191327221019652587528) (lf 811059) (lf 811059)) (lf 15032713227))) (node (node (node (lf 1237127) (lf 14630838358) (lf 1237127) (lf 1237127)) (node (lf 10920940888539839889416) (lf 900825483422728244) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6375989323) (lf 1103472079396962336) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 972865487422292000) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 14228357172) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 123159933534262) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117015867454554312) (lf 5534653800828964536328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3547567) (lf 1071953475720249392) (lf 3547567) (lf 3547567))) (node (node (lf 972878685320429704) (lf 1144039660147687524) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559213) (lf 9371972920119112007752) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118569510) (lf 7231871349203642138632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3383707)) (node (node (lf 1335331) (lf 139652607492136) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 9372063007504822370404) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 891789699013197836) (lf 2007253) (lf 2007253)) (lf 94567060389932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432870411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 1116987273641361452) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1103463281961631756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1693419988264484952) (lf 8191048005539336503318) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1663115) (lf 136354475212811) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 14227947572) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646737) (lf 134702523793446) (lf 1646737) (lf 1646737)) (node (lf 3178785) (lf 7969885242734605287460) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 900825489059938368) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 1026937276158738496) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202699612319) (lf 5682272789415183171592) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211615) (lf 891817186803892286) (lf 3211615) (lf 3211615))) (node (node (lf 846763051944411276) (lf 109955995041832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 136354475966584) (lf 17114325167) (lf 17114325167)) (node (lf 61030076604459) (lf 792708308187611144) (lf 61030076604459) (lf 61030076604459)) (lf 14631010443))) (node (node (node (lf 7158066364012550996100) (lf 116561655423048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 119860995915820) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532526851584983048) (lf 1103473178103300116) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1720444884563640382) (lf 8191210135125922136086) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 139646433312779) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 139653010145332) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 134702926594110) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 10671546515) (lf 14228357206) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 1026926275271098432) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 6493947543058389352456) (lf 15504023779) (lf 15504023779)) (node (lf 3539303) (lf 972888577166475338) (lf 3539303) (lf 3539303))) (node (node (lf 14966595743) (lf 105558888153128) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118384) (lf 126458870415446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911055) (lf 7453367386077380771848) (lf 16040911055) (lf 16040911055)) (lf 100064618266664))) (node (node (node (lf 11074117765) (lf 14631469067) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 1144037462198173740) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 1103503964563554326) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3449251) (lf 738678306798600224) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 94568469397548) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8486403093894271664182) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248486510664) (lf 1103512763743715396) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3522869) (lf 7969876238833885413418) (lf 3522869) (lf 3522869))) (node (node (lf 14563942549) (lf 125358956576868) (lf 14563942549) (lf 14563942549)) (node (lf 12685041819) (lf 1117002666804428872) (lf 12685041819) (lf 12685041819)) (node (lf 9003074083391570215076) (lf 6125057697579801018376) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619)) (node (node (lf 123708011454623) (lf 125358553464872) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1144040763820064870) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 7231799293808627335180) (lf 2007267) (lf 2007267)) (lf 126452897726504))) (node (node (node (lf 40134926016521) (lf 126452897726550) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 1026926274868150324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1103486373048336416) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 747687705076613156) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 125354795368500) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1144034164334379062) (lf 106114751766673) (lf 106114751766673)) (node (lf 122060489244874) (lf 6124949611188743929864) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211591) (lf 972885284000301124) (lf 3211591) (lf 3211591))) (node (node (lf 10671595675) (lf 136349911810154) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211743) (lf 14631469142) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108016365720846534) (lf 8191102041038283653128) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539327)) (node (node (lf 11208532131) (lf 136354475212840) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1103463281693196296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121147479) (lf 7969669061156398088212) (lf 8121147479) (lf 8121147479)) (lf 1026915282369413164)))) (node (node (node (node (lf 1335429) (lf 1026920777309929483) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8412535047308448284716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1103475376589717516) (lf 1646665) (lf 1646665)) (node (lf 136905708437720) (lf 7010501420816051503126) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 95118293049477) (lf 1035953265466703883) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 125351037157428) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151171) (lf 1103500667102363686) (lf 5839151171) (lf 5839151171)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173))) (node (node (lf 10537312403) (lf 1026926278626541632) (lf 10537312403) (lf 10537312403)) (node (lf 11437260579116744491030) (lf 1144030866470584384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1144037465621381278) (lf 6272568599774962565128) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342687) (lf 891820485338775620) (lf 3342687) (lf 3342687))) (node (node (lf 2214846487) (lf 126450682724392) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 1117018066141511780) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1941733) (lf 891813890416492552) (lf 1941733) (lf 1941733)) (lf 125354795688036))) (node (node (node (lf 4630585349) (lf 109960491614280) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 1144030865128407084) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1103489670777962516) (lf 13490512069) (lf 13490512069)) (node (lf 140203773386943) (lf 8191246163922941165590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302667) (lf 100066027552808) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1144039658134208564) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070629994644) (lf 134704671424600) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941))) (node (node (lf 10805764245) (lf 126458065551462) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 9150620994035402981440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 8191047997842755108872) (lf 15504007331) (lf 15504007331)) (lf 3441003)) (node (node (lf 12819095703) (lf 116561654906920) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 126450951569494) (lf 1597507) (lf 1597507)) (node (lf 1144045712428351662) (lf 7453376393276635529224) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 109960223064104))) (node (node (node (lf 13221798021) (lf 125358553751652) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 9371972904725949218860) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982089117834) (lf 1103472078994309146) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227913) (lf 747685506053357600) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 123156846313516) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1026937275487649846) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 1103512763877933126) (lf 15101272277) (lf 15101272277)) (node (lf 3473719) (lf 891813893100847152) (lf 3473719) (lf 3473719))) (node (node (lf 12416458889) (lf 139652607737982) (lf 12416458889) (lf 12416458889)) (node (lf 104466222563498) (lf 1117012567778066504) (lf 104466222563498) (lf 104466222563498)) (node (lf 61029942616103) (lf 7231862342004387381256) (lf 61029942616103) (lf 61029942616103)) (lf 3449251)) (node (node (lf 106113677893777) (lf 125351037157416) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778593349) (lf 1117018066946818148) (lf 6778593349) (lf 6778593349)) (node (lf 2023635) (lf 738667311682322444) (lf 2023635) (lf 2023635)) (lf 136347495235595))) (node (node (node (lf 9740205152082650513412) (lf 125358956118027) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452195) (lf 119860189790260) (lf 11745452195) (lf 11745452195)) (node (lf 1958095) (lf 1103503965234642976) (lf 1958095) (lf 1958095)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 5570224147) (lf 139648446742580) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 8486529194683838267446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999919527894007962) (lf 7231754255613330292744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342663) (lf 999907981276201030) (lf 3342663) (lf 3342663))) (node (node (lf 14698143899) (lf 819749693805658152) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 14227947606) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365720617126) (lf 828755799051681800) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 10469310475)) (node (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 1103472077786349576) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523800631) (lf 7305658332095684329492) (lf 8523800631) (lf 8523800631)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 548871) (lf 9060401204) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 864785690750517292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1103489669972656136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791))) (node (node (lf 106507) (lf 139652607492107) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1117002666804314164) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1103489671851704356) (lf 16040714439) (lf 16040714439)) (node (lf 3277079) (lf 909828290805055524) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 119858982518838) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 954873085050814528) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357382309134366) (lf 5903624711100845686792) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260747) (lf 122058139566174) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 123156845396008) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 126458468663398) (lf 106115691372703) (lf 106115691372703)) (node (lf 66527500754985) (lf 765686710423339016) (lf 66527500754985) (lf 66527500754985)) (lf 100066027552779))) (node (node (node (lf 1597575) (lf 105562176667712) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8412580083304722071596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1103492968776024076) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007277) (lf 8191102048734865047574) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 1144039658134208523) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 125358956118068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1103490771766001706) (lf 14295916691) (lf 14295916691)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670533) (lf 119860190478408) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 105560230510656) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272225) (lf 7453160220494521352200) (lf 15101272225) (lf 15101272225)) (node (lf 3457381) (lf 909835983359918150) (lf 3457381) (lf 3457381))) (node (node (lf 6375596059) (lf 100061329932328) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 136353669906538) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076833871) (lf 1071957875511640072) (lf 61030076833871) (lf 61030076833871)) (lf 136349911933048))) (node (node (node (lf 4630683653) (lf 1035937874518523976) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 123159933452332) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1103473178237517846) (lf 14564270277) (lf 14564270277)) (node (lf 3162371) (lf 1071939182069088278) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 14631010344) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 139646433312820) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1103500668712976446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244337) (lf 891803992664358950) (lf 3244337) (lf 3244337))) (node (node (lf 12416458903) (lf 15033663574) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 116561655185480) (lf 12953526455) (lf 12953526455)) (node (lf 1603338648727339044) (lf 7010483398720960593928) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391)) (node (node (lf 158331889238032) (lf 1035937872303685672) (lf 158331889238032) (lf 158331889238032)) (node (lf 13356277955) (lf 15034171498) (lf 13356277955) (lf 13356277955)) (node (lf 15973843120) (lf 7969903241739952013320) (lf 15973843120) (lf 15973843120)) (lf 14630060043))) (node (node (node (lf 319495) (lf 136353670029432) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 123157516566580) (lf 57727649128457) (lf 57727649128457)) (node (lf 182523896823820) (lf 1103489671180615706) (lf 182523896823820) (lf 182523896823820)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 10805715081) (lf 1144008873822109740) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1026920777310191670) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 1103512765085892696) (lf 15101272265) (lf 15101272265)) (node (lf 3440961) (lf 7969885249331675054128) (lf 3440961) (lf 3440961))) (node (node (lf 972865490509791368) (lf 1035953269090599012) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581245) (lf 1117015866312949832) (lf 1581245) (lf 1581245)) (node (lf 108203214782563847118798918) (lf 6494001586253917896712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 15101075617) (lf 126458467762216) (lf 15101075617) (lf 15101075617)) (node (lf 125908377215173) (lf 9150621013826612281444) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108019663920054450) (lf 7453250294686092181516) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 900814492534374444)))) (node (node (node (node (lf 286739) (lf 126453166161972) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 123156845461548) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 1103503963624030216) (lf 127007083520195) (lf 127007083520195)) (node (lf 16577781943) (lf 972858890352525332) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155211) (lf 15033253899) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 15034122292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1843407) (lf 134701181108260) (lf 1843407) (lf 1843407)) (node (lf 3195163) (lf 8191210142822503530532) (lf 3195163) (lf 3195163))) (node (node (lf 12013756563) (lf 100066027978806) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 116561118150720) (lf 169328347856932) (lf 169328347856932)) (node (lf 140202833862863) (lf 7969660047360073564168) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227993) (lf 882809987549134910) (lf 3227993) (lf 3227993))) (node (node (lf 720662262378037388) (lf 1144008871808172072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 125359359688804) (lf 12819292335) (lf 12819292335)) (node (lf 57731139051561) (lf 7305703361494888349704) (lf 57731139051561) (lf 57731139051561)) (lf 14228357255))) (node (node (node (lf 1335443) (lf 1116998268757737483) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8412616112101741101100) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1103512759985618956) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 647199) (lf 1117019160754192486) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 125359358771252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530437) (lf 134702523875376) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522857) (lf 972878685722574886) (lf 3522857) (lf 3522857))) (node (node (lf 10256777031044682629126) (lf 109961632628808) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 1035947773948379200) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 8781325793804024987656) (lf 7181475939) (lf 7181475939)) (node (lf 3408231) (lf 8781623065464292442182) (lf 3408231) (lf 3408231))) (node (node (lf 10805829787) (lf 100062672109608) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 126458467762262) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 8191210127429340741640) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94567328481320))) (node (node (node (lf 11074084997) (lf 1117002668079775816) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1026943871886327852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 3260675) (lf 7969876230037792391194) (lf 3260675) (lf 3260675))) (node (node (lf 7600842271574581133446) (lf 10469851176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 954873084379725878) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1103500669115629636) (lf 1777753) (lf 1777753)) (node (lf 3391797) (lf 972868785957175334) (lf 3391797) (lf 3391797))) (node (node (lf 14564139159) (lf 136349911810134) (lf 14564139159) (lf 14564139159)) (node (lf 136352328261814) (lf 1026930672914841672) (lf 136352328261814) (lf 136352328261814)) (node (lf 125909316706469) (lf 7969714090555602108424) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 123705863954589) (lf 14227783720) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 1144039664308437092) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 972852293282758664) (lf 679987) (lf 679987)) (lf 125351036780551))) (node (node (node (lf 1368199) (lf 14630871126) (lf 1368199) (lf 1368199)) (node (lf 10920940892388331913224) (lf 116561117970484) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731147) (lf 1103473178908606496) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 6494001601647080685604) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 10469687348) (lf 1319057) (lf 1319057)) (node (lf 106114751783085) (lf 1026940574022533174) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178821) (lf 891817192172601406) (lf 3178821) (lf 3178821))) (node (node (lf 972878685320413320) (lf 126454307045478) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559197) (lf 9150620998433449492552) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 7305658325498614562824) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 2617548835) (lf 125359358771240) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404162) (lf 1144040757645885542) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2023543) (lf 909804097522712588) (lf 2023543) (lf 2023543)) (lf 119858310512651)))) (node (node (node (node (lf 1106053) (lf 900819990092513334) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1144008871808237612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1103469879031496716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 206716307161192) (lf 7305631311597431685142) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155085) (lf 136354475368568) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 139652204838964) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 1103489671985922086) (lf 1843345) (lf 1843345)) (node (lf 3211553) (lf 891802893152731172) (lf 3211553) (lf 3211553))) (node (node (lf 1243022085866012676) (lf 116561118724160) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1499191) (lf 1035944475413495872) (lf 1499191) (lf 1499191)) (node (lf 1144037465621479630) (lf 5903633718300100444168) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244383) (lf 8191327250706466537534) (lf 3244383) (lf 3244383))) (node (node (lf 846764701413179532) (lf 14227505192) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 17114325151) (lf 139653010849918) (lf 17114325151) (lf 17114325151)) (node (lf 1630363545429098570) (lf 8781442887394336833544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 15033663623))) (node (node (node (lf 872488965) (lf 116561654906891) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 123159530799148) (lf 56628003282983) (lf 56628003282983)) (node (lf 99135754527523827993837576) (lf 1103475377126588436) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1720444884563509310) (lf 7969876227838769135638) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302673) (lf 1144050654123114616) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1035953265466703924) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 134703329247300) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326251) (lf 7305766428382346068006) (lf 3326251) (lf 3326251))) (node (node (lf 12282159251) (lf 14631469212) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 9150611986836148224064) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789635) (lf 7010456377123196321800) (lf 15369789635) (lf 15369789635)) (node (lf 3342697) (lf 1071967769371410506) (lf 3342697) (lf 3342697))) (node (node (lf 10671579287) (lf 119859652853800) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 15033253974) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023)) (lf 100064886702120))) (node (node (node (lf 13221601413) (lf 14631469195) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8486529189186280128556) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263322349706) (lf 134700241584150) (lf 113263322349706) (lf 113263322349706)) (node (lf 3547567) (lf 6494001599448057430048) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 900814493943660588) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 9371846809433940754486) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486510664) (lf 1103500669249847366) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3359031) (lf 891806191687614506) (lf 3359031) (lf 3359031))) (node (node (lf 12416360585) (lf 126458468204646) (lf 12416360585) (lf 12416360585)) (node (lf 12684976283) (lf 1144024264971305032) (lf 12684976283) (lf 12684976283)) (node (lf 1099008066820014244) (lf 6272631650169745866760) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375481)) (node (node (lf 10805813393) (lf 126458065109032) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 139652607492202) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 7231817308207136849932) (lf 2007251) (lf 2007251)) (lf 126450682626059))) (node (node (node (lf 9740061023700435124228) (lf 136348770959446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736874783114616842) (lf 1035933474257109044) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695947) (lf 1103489671583268896) (lf 1695947) (lf 1695947)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 126454307012660) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 1026943872557416502) (lf 12953460909) (lf 12953460909)) (node (lf 122060489244826) (lf 6272523563778688778248) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227975) (lf 999906881764573252) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 139648446742634) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 15034122326) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720846502) (lf 747672311913824264) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 14228185099)) (node (node (lf 11476967587) (lf 139653010145320) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 1103464381204840456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147447) (lf 7231862348601457147924) (lf 8121147447) (lf 8121147447)) (lf 1035922479140667403)))) (node (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8486322023603420708908) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 134702523580428) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905708437688) (lf 7231862349700968775702) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6346382602072256233604) (lf 1035953267949748324) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 126450683002932) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 134701315325990) (lf 5839151123) (lf 5839151123)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 14295408787) (lf 1035933477881299008) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 119859653034048) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1144036915530023070) (lf 6493929528659879837704) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3514795) (lf 972885278631592004) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 7113965608) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1144039663905783908) (lf 1581121) (lf 1581121)) (node (lf 1941677) (lf 909828288926007304) (lf 1941677) (lf 1941677)) (lf 126454307283046))) (node (node (node (lf 1409392645) (lf 119860189790219) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 119858310856748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125765) (lf 1103500665894404116) (lf 119310502125765) (lf 119310502125765)) (node (lf 140204243271902) (lf 891795196571336726) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1433739) (lf 105563585773608) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 126450951569460) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 134705074077790) (lf 48934106587207) (lf 48934106587207)) (node (lf 3457325) (lf 882796793409601574) (lf 3457325) (lf 3457325))) (node (node (lf 10134659209) (lf 14228357226) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 119860996145224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1035953273856082082) (lf 6051252706886319079432) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457387)) (node (node (lf 14966579351) (lf 109956934729768) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1117019159478976598) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 7969885227341442498568) (lf 1958125) (lf 1958125)) (lf 109960491499560))) (node (node (node (lf 7231862348606289805445) (lf 125358553464843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 9150620983040286703660) (lf 57727112241161) (lf 57727112241161)) (node (lf 614469) (lf 1103473178505953306) (lf 614469) (lf 614469)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 1026915283510263852) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1035944474742407222) (lf 35737416622125) (lf 35737416622125)) (node (lf 136903762026697) (lf 1103500669518282826) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522871) (lf 972878686393663536) (lf 3522871) (lf 3522871))) (node (node (lf 14563942537) (lf 125359359230052) (lf 14563942537) (lf 14563942537)) (node (lf 104466222563482) (lf 1144034165542338632) (lf 104466222563482) (lf 104466222563482)) (node (lf 57731273252903) (lf 7305649318299359805448) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 123705863938193) (lf 126450683002920) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940559313576148996) (lf 1144039664711090276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023603) (lf 6494001588452941152268) (lf 2023603) (lf 2023603)) (lf 136348770959400))) (node (node (node (lf 13490004101) (lf 126458468065382) (lf 13490004101) (lf 13490004101)) (node (lf 783720904639398026) (lf 123158724673588) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 134700912672800) (lf 13893198023) (lf 13893198023)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077))) (node (node (lf 3422773267) (lf 864791194482769974) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 1026920777712959542) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7305541231908302716936) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 108864000032838) (lf 3457353) (lf 3457353))) (node (node (lf 14698111123) (lf 864785690750451752) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 136353669906518) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 7305676339897124077576) (lf 66527500755045) (lf 66527500755045)) (lf 10470121512)) (node (node (lf 12013854883) (lf 1144039658134208552) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1103473177297993736) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798679) (lf 7969741118750436147220) (lf 7986798679) (lf 7986798679)) (lf 1116987274916986924))))))
set_option maxRecDepth 524288 in
private def p27267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c38c46f18e8e1c4234dc7470d35192e3b3864a8d3b1d9c378464f8ece1a722e8c74f0ba1128638584a0802b193c00a464d8c9a0052325c64b0029191e3238014a033036403190189f8b019c7e24fdf81f601947ef501180de404282ec6070c393e260498f888c4717a43114f5580e23d522a9c5eb0aa5092e037824a88af025422b445b812a116a129c06f04a5093e037824e849b01bc126425180de094213fc09304fd12de2f684b6882b01c420a413b80da04ea052c08f014915462f585508aaf17ac2ab45558bd6155225ec5ed097912e62f684b8896b17b425a44bb8bda12ea041c06b0105187e2f4861e8c4317a43104111812204420c0c0910301105e0388416883301c420c505b8c0e3e527b5c3cf1ed53d760278f5c9e8301bc7a0505985b2400280cd01900ed415e14786bf8da61d3435f4ff181b63fc282ac36d054d3efe0d2806706363efa7b2c5251ec9106e038841a8d1b1d943464041810e035c14480410131414e07a812ca0a300c41fb504f8062006c22483f4a09b040c01a504b84263d4a824c1b1019d411e01983f6a08b07d41145043816e02ec28f50418ab6131c4ef8bb90b1a2efa81fc2d30b7919ce035804f010502c633980b0a07b03c423c80cea07703c481cc47b019d19fe3a3867ea06f0e840e2503586361942819c6f30cb140c634786f49f8b0aec7e247058ece1c12817c093058e033a816c2f9019d3f960588fe5025d117604a845ca05701bc16480ce80030c6c00050298912147a22cc09508ee1162813c5270931409622184988cef19dc0584bd78c622f5a336c66d016108b611682408ea31da43a885d0a0470f1c25983f09fa3018c12b803b00ed1a9e17b83b88d13036412d82b500011986031803d085e01e2176c3a105d916c631885b08003018c000871b0d4e08fc00780031fa1000603186610d12000232ec65d0eaa1a640e34fdb802a02c47ed864aa04307dc15546fd8dc21bf280fc055052e40760fb82228cdf19bc058501ba0260e9a80ccffd0389405e03180d3013201e47fd86689f7f03ec09646cf80de3efa139c08b04e51ad63b486ce882701c423c83c7082519ae35a871b0cd54056071829b05f9027e04780e30536027a809c75b0dcd4046164824aa01f1b4c356c74d0d593efe1648fbea01b17c430b500b8b46171a3adc75d0eb519d633a80b0a0130d1c1db500788f6147a802c52d200715fc7a9476b8eda1dac7d9467b8cf61d9c32d500188fa033a359c27501623f6c35946b18eca1ac27ffc1f30aca0912351c7550d453ff634c8ffb8eaa19727f8c06704b63fc27fcc09508b13fde1878ff59f62185a7f5c04b0147023c05146678cce3fac1744ff1807201da367c6cf061d3f263b386669f873f0c17446a18ba23f24390409f80aa027a34fc6a10ca71d9c359464980ce3fc2002c69f0d4e192432986590df60012338c67101610016002807a8def1d5437b4ff38d4e1c6c37d4ff183e609027f7c3c5099a10327f6c595078a1142000c077000204b27f5c7670d893fa604a8fe788ee033a328c65101611a163aa86849fcb1a143aa86708ca3194433946cb81b60bae058867505d6194c3654005800a101a340c7650d013f8e03b8fc181623f0432c4fe180de0ca412546938e8e1a4a343c08f01ca028a328c6510d0e04b2050c08f01413f367e6869e9fbf068c0964fdd8eca1a7a7eacfd50d011a3e3b3868e8de71d943794fdb8ece19ba7ecc0b705f93f5e058866d1fab192434a81c69fa71a1c3a386a49fa304b403b8fcf8d023f363b286589f971d9c33d4fc98eda1d3a7e3c6530d4d1cee3b4873a845b1a9c05886530ce90896112801d04593f160f9823e9f8702c43618fc18eca19b27dfc1f504953ef603883c7082d3eee00f8f598066088a7a8c0511eb11b7e2f88f508caf16cc32042018cae1b7a0ffc1ff0402179a7dcc6051f6f17a41a6861e8c3b17a426f861c9f6b17b43164fb38be218da7d8c7591f5f1da436746558eb6195437383a29f5b18247d5c5e90696187a7d4c5e9069618827d3cf6d00693e960fb8fa380aa089a7d0c5fd0c6d1b8e37186d78eda1b5a7cfc4eb1f293e760eb812303211b4636883a50caa1b9a7cdc76b0eda1b327ccc30104720c7a3a9c7530ba13e5e30286409f2b17a430e4f938caa1b6c1904f9186be0d84185827e9f1f1d743684f8d85f60bcc067453f805e00c429f4f8b86de18b27c4c2cf04fd3e1e2f584b49f0b17f41bb831e9f07006c01883f09f0307e40fb83629eff0e0c1af4f7d812a11fc1e7845c9ef70da41b14f79816e02ec28c4f7786da18b27bac07108253dce37c8f718e8e1a1a7b7c0c1018e00d27b6c1f903f6179a7b5c07108fe104a7b4c0710c3a181c20d4f678912033a7b2c47b1ec706d428c46238c0e188a7b0c0310251189627286249ebf17a43124f5d80d603a40414455812a0f2422a4f5b88f2146e038843d078e105228bc51b0196145a7acc06b01d611240414f5780d611e4222841488ab11dc22a4f5588f211142094f538c2e151c391c75909271da4391448b8916124c0674f518c2e3d3e31a8f4d8eae3d2e3b6876a9e9317742eb834b09d21882088c11103013d1e2f085dd0af615d416b824a9e8b17dc30c4f43894a129c01a4f4183fa0b3c1294f3f964213445854ad395ca13445694f3d847209aa219c4010865) (q (ReplayFast.packedGroup 6 0x45943ca5183a2ca21ea8c0c5190c8945fe18886d50ec618628bec08f0032024c0158229055945ee047809305560a942d09154a2f3136425a51778a8e45d639386d2a2b30db4047809305ee45628b9c3010621459e1b7808f0122459a8b8c7110ce92036406820f042e1f4a406c7b3042220328b7c52f0a8d45b68b0916b8f2a1e468b28790a2d30254048850b09f1459e0f08192a2cb02540489163894613ea8b0c36f011e02440ec8192a2bf00640158222a2bb02f4014813aa2b742b415651598b3e0aaa8abc2ad22ab006401582289f273e4c3b8515383b20eda8a8c08f0122453e0ed8192a29b1cc43b8514b859e07f41265149885e09942a189c4a2870b248a1514793aa0f744de51458bce08141b1514383ea09328a0c68706e2028289fc0ed07660bf289ec565081544ee046846d0cd944e61338eb299e3035c06e8cf081c7038c14a80a2a26f17e431a513581da44ce0d980cea26303b4897c1b5019d44b624384188ed71dac3ab512b8e46185a894c52f0a950c9688e80cf01220d8a18ec31d0b960c92893c1a3224b03ec0b9512385960bf2890c5250931447e0238118a23b024c16880cea23710b403c867b8cf6046288cc59f01453f960328fe4a22f017401a511583e20a1c13951138a76444630785e6a21f11cc2ad8406a21b033405d824d003a020a885c1b7021204ea884c59906e609c41ae51078a4613da882cf8f0dcd440e1be830506b9440684283baa1ff13a47af50fd8a5a151a87dc71d0e4143e62748528a1ef17842a850f585a20e72879c50908ad43c625184b4a1df136c86f50ed8e3e1cf2875c59d0c5943a62f490e786e20fe62cf862c87df0fbc00f83f8a1cb0f241f850e39f2a176c2a950e1838614a286fc4a3096d437625184baa1b70f9c25e50d986020ddc19043cb8bc2154c2a8805d07960fc27d9c4ff1f65435e0f083b6a1ab0f6c25a50d382f613da7c3c3e71f0d43463ac8618a05b14e429b8034a027128c27a48ab85e240b2431c3690c591e863d08862913b16ec2dc90b88fef16ec06747d78bea186480983a483bf077c0e780ce8f431e842f6808701160dac316859d0b3e22ac44e87d70fed433e26790cd824612da865c6c1051d43260ad8190a18f0dac31650c585a6430e0fb827ea18302340458fc68faf1d04360828f04221f5a85fc75b0e7942f631d835ea17711ec85cc497019d22ae046808b0b3a22744558fc78a5e166a005c0670df61bdc7e386710016090285bc08d08de19b285ac08f01c2033a859c01b044542c61e3843f1ee9393602b80a09c2b01641144e139c26068c8584e139c2a384c0d58e4c9c2b06a40d281ad1c2942c60d381a51c6901ee203903300f542be0da80ef207104ce03284cd0e963dcc0994665807e019406a80990e861a0433250ad8bd608a2855c03d01b6099c217807aa15300f42118407206601e2772c423084e3b9283bc09920ee071a853c1a9063604b2335c2bb03e619aa852c0570145428e2e0862c9fa711ec28e4fbf853a18b21e9c3d307a2179a11fc31b1f7e3f4c11f50a1879a0fc284fc29f014542762dc863e9f9b07bc7e88fcd047d426e03681bd019d42661d8862ca12f014c051508b873a0dac845504980da412284ac52d0a95424e17e9091819a1262847c5c50c59423602980a0a107038c02a9082a1170c141b1508986e2167c15650878702033a842c2cb038240ea841c29b014542060e08f66a0ff0efc202507d86d60d8283dc101027541e602e83f0a0b306f40369058a0ef3f2434b4f6785b23d9a83ac485083141ce7e58118a0e30f1c2428f74a0df00dc03b502380b6408a836c4791ee941ae1878faf0dca0e8a834c12f1ee20052151c47909310a8615182a10c59419e31e85bca0cb0f1c7ba506380660fca830c5e90c59417e09786810cf1414e08c867f8cfe005281ec0250445405e02a80a09fff3db41154ff38ba21b32154c04b01410a96154862b05493fbe31e82d907393fb607080a29f9f015407280a09ed302643348ffb00ed3d861e383f48cd7026433582748edb063431643cd879a0f2c2f3476980ee1d9e7e78fde8ecb015415180a28ebb1b5c36646a581de1262333c66701310d0e7e286a51ee23f7a19dc33b0bbe0d0a3aacff3080d16c623a85b0845b019c116475380b63d82002c06900090bb615b82ec8e9f02347f6474d80d23ffa3a5c46d1fdd1d2604390168e8f17a47b44743833a414a39fc07120791a260ce86888e73016411146258bd2189203dc06300f501de031807680fb018c03e407980c601e211fc067047d09d6045827482e702240b9440980d21022203c069080d02660438098880b01a4202440d80d21032205c069081505c604481708487019c121424580ce0912120c067048104ce0328132825f0194097413180ca04c2096c06502591146046845084ef022c13b47318eba1d4a392c75d0e611b6e3ae86da8e3f1d7439247098ed21c2235dc7690d7519363aa864c8e1f1d54387467d8eaa19f2336c7650cd9191e3b286468e071d943a146ed8eca1c0a375c6ed0dd51b5637686d48d831bb436046af8dda1aba380c71f0e011cde3a6873e8e671d3439946ff8e9a1bfa393c74d0e4d17463b685d08e5b1db439c471d8eda1cb2370c6e10e951c6e37087368e331b8438e47138dc21c4a388c71b0e9112863a384a08e17) (ReplayFast.packedGroup 6 0x1c4037806b004e005c6808009084a10ac6b78db307e20fcc85487db0b8615e46e2855d02461e7a3edc06b00e23024316806f1ade364c12e87db004a1ce41b8877a8fb7154c87187db0a6a16143ea40099a021074038806b00121fb4902920719fe107c67e47ed80d63bdc9038d02801301bc0358d771a0201c40358d831b86107477b90a90c5a021c292806d00d601846968d53098e067406a87ed0b86374c16184730aca00223f6c06b00da34b42638d951b8e382c6c382850fd9382e062802504fd371e035806d1a5a131c1b887929b0701c40358d4f9b86107c6dd40099fca0024008840c9a03031c0358027181a481c6808d4f1b6e115c2308dc69a9f01ac20e8c0d240e3404013801707e6373c904862b00d601bc6b98c0d00e236fc2af8d4f1eee0dc43cf91d920b6183c1a74d4f80d6482431585251a9e303406280b51b06480417e8d929b0701bc0358d7300e236fc06a808700da34a40ce80c5004a0ad412e8e0b050a09fc6c14e0b80c2382c7e1520980d630340388dbf083a18b46e790a9084236da903c0b5002e45041fcc3f90d0d4816038806b181a302420f8c06a40709541204d9380e201ac6c9520180e201ac31683b11b2736546c784251b25477e7fa91729def009c00b85ed0bd60fd26d1c06b1b4638460a985289a1347f42be806b1a1214840ad8da29c170ff43f64d9b82f60c141af485d87ba2172688c60d23bd34268fe857d1a12108c03885211a2134268fe857d0a423422688c15b1df9342620e84dd1a12056c77b4d09804e005c1f84d059b4a10846cd457d9a0a01ac0388d0d1c16031c0618e0d086238242908319112616142be888a9a0b107406380b51a0a10a42138e0f1c22148424c4d07804e005c26e83f09a0b01ac688806d1a0a34249008d0702c2343c263852510e148060358d1100da070c8ffc1670a4247f620e91d480131be437b8f710ce2002409751fb8a6a154a8f5d1eb1aed1d863808760a3f342dc32c51f78a5a15128facfaf062915f6835851c8af315f42ed8578a3e747cc21884271dfd47ce77d84291e093be677c842f08463bfa77ccef308523be28f4c07100de3aac12f8efea1d717ac87551dd8be218ca854c027002e16741f9506b8c16477278bc0c7004e115a789c0c501860ea41ce407b8d6a1d62001c013000601ea766c36b23d13b162ce85509d731a7432d4e7386da0bdc1dd4e418c120d2430f4e35845216843164e31860241aa713c60723b137461df90a8903301c4037806b1ade202673982611d4518867f9830e86330c644048620900f45d418746218c423e523dac07100d637442b28dbe8c43031c06191f2863318841a68809103201bc766806d1c820c644038621018a030c1a58e270f6a0c6c4138f169c4f097c79c481990120c6440c806d00e238f40378e27100e39142af825f20b61f5243cc81b111608e43e548198c420d3403780710632131c7628809100e188406280c3069620643da831b1e26209e8dc839c903301bc0388ec504be3cc2403c07100da01ac6e68d2b098e370218cc621018a030c7188eb906320d341a5839d23b6206218cc8090c4238c475c831906921f1440c823920b621d218cc06d1c6221e431080c50186209c18c834b073a20641bb8e348633209c3108e311d720d2c3e28819100e096c12b831b063241aa75cc879018a030c037834d0696209c1ce881906ee3ae2718c80923711886404862100da01c40378f031dfa38c475884c71f2a181c3048875103208e43e24621818e030c31091f38c0a14728edc06d00d634ac18d8dae9013476c06280c323ea0d341a587cb073a206c44c806b105220241bb91f2a3eb030c8ed80c70a3a47d430f860710e247dc200888aa3ef138c2758834a3eb01c477e51f3860217f47d0876f0ee23ebc36d830f063e095c12c8db0a3e30ddc7d091ef874647b63758774a3d709546ca51e982f606428f3c25d1ab147961b98f96a3c7350412e8d449caf097c1338e56a3c30e0c1b383b8a3bf01bc0368393060a0d128edc6050c3e13ac302807100de0d2c3e591df23b6222c438884100e201bc2c484011d8d477e3e591dd111608e440d51dd80e201bc8edc5b30af94766038806f23af14d42bd4edd80e201ac6ce825b1db9475606380b50931456e314915a84830ad41164005800a09028e9c36906bd47461df841f0809473e0f791cd858609028e5c01f004e00b40198f4309713976730825b1cb9419e05d80b920cd47261e4845ca38f183432051c58572035c33851c383fe092a33ac065035619d28e0c3d70bcd46fe2798f7c848b0aec1225171821a04ea35bc0df01050b960348565011a16540f982e5048245c435442e585ca09d435b91718dc216ba172c2e522e216ba8dec48307ae115a881c367220546ee3ac84930a8946e63028f94a36f0d9c31651b58b66182c31f51b38be618528d8c4a507e546be2978544a35b0f742c58544a35706cc88e51a98be218528d3c62b0326425e84b8190a34b14d42a850e58aa6154402e90e487c70f8c1f58034a0a3006c82851a384220b8c14851a186ee0e928cfc4dd21bd46766b48ea908463aaa8cdc72b0d5e09aa8ccce9d1d5a165475a519784723aca8cac4e30c41464e8b288848caf182c32b5191842215328c7c6050c3d4636303861ea31702fc8c4c02b0495461e2748620a30b))) (q (q (ReplayFast.packedGroup 6 0xa2404c4dc182c20a7a43ac29f002601c420e80090af91fb66e087ed10e9370620e8009083a01c4854857c90eb01c408a841d004e005c0b0857d211e0fc41f984b70bc2154c14c8da28fdb10740388ef719b619ee2178cca853f004c00080710fda398c6e08e5f0cf6371c14f807118f221d26e3c0b5002e028a33dc07100da385c07a806f1cb600e46ec80d31b8e19a404c82811b46394c33d8fd09b8f01c46ec80d300de396c01c8ffb00ee097c7354dc180021fb4009807100da385c07a806f1cb63fc401c867a9b67000408a806d00d605923f6c7ed033a01b403881a11c7a0004035811523fd1fb620e80c7016a1fb424c4d398d0a03d43a182310c99341612b8e7e8fdb004c68286990fda3fec038806f1a7232649034d3981b23f44903881980e2005c01290ad19111fb6000811500da01ac3f6819702ce13743c747ed8026000406c80390d323fec03b86971f9201c431586291a72026414091e91a96368c3f688191fa239fa6d1c0172079352e06280b521320bf269cc07100de378c12f8dec9a0b004c08cc0d9038d004e038806b000201b46048d9d1a4a03d400981191a96067409786850d3234e406a8d049a7301ac038806d1a4a34360ce81c69a0b481c67f4765811607cc325411980e201ac08c81611b7d0466035807100da133c08a80c3004634346828cff023234e40c0818502cd046603580711a0a33fc05a8017014201ac038806d1a4a03d40d1812f0d063f2c6828cff099e045408c80451abe059c05a876500d601c4604876c9a0b01ac038806d1a4a03d46d18d390346417c6824da3807e01ac038806d1a4a03d40378d6f018a046433c867d0d0219a4853812f1b56029c0ce835b0132352c6bf8281050a44fc6c74d0d899e437c4294d0ba1be0fc2682c03f02311f1633e8690802747f403580711812000408a841d018e009c00b801309ba0fc49038db319fe115c2308dbc8f0b177425b401380260906035806d02cd004e035807100da349429285271b8213146df400d8b8615e2005c55f04ba0ad406e800b081a0034009824080031f143c2807100d600046828d9c80031f14000807100d6342c0ad8d0c9b43167442e4d0b8f0a1f1468580009a2701b40358d23084234b2685cd1300d610846854d1380d6056c6894d0b82b6342a6b9c31b0d11197632e80768f8b36842178d731b461f140388e0c9b471e140388ef89b4335cc3c2800100e23bcc0ad8e049b2b16748d24d838ebe186a38cc5030e321a2a6b9c42908461e1400080711df2056c7034d0f80da01ac0d081ab1a2d21d606280b521323efc17e47db830a02823e2c15b00011e160008739883a341c8fe42e586d60602004c52723a9000600084ff00da0b943ed91fd0e72109c0048e111be900260008739099a002417287db23fa109c43a87850f8a380a43ac4ff00de38446ff473980021f6c8fe84ff00e201bc39c8e111bf91ce600087db23fa13fc038806d0e7238446f94739800200243ed91fd09fe01c439c8e111c011ce6172825b00021f6c8fe84ff0e7221d2684c6171f620c4243ac0711c2238223edc2e500e20024000806f00da1f6c77d8e2f1d5e3b7c26687c584b61f123edc071000201bc03684271c5a3aac76e8739898a1f12172c07100d61ce48fe80010f0a0b923dac425085636ca3c2c4ff1c210b96038806b0f090026038806b00120b943c2cd0d1a1e109468942e580120b9421484271c1d0b960388e0908623832004c00100e2002417291f2801313fc038806d00d61e140a985290b86002403780710af201b403587db1a5235cc3da84cd10e91f6e26188708f0b01c403587399b3a36842128da48afb15f478d84311e3915f6216842f1e590ea61a88cd7085a332a1a8c4230852109c78f42e589fe10740a9852923a900266df8d25098a21c2000c57d23fa342400483a90002107421184270fb610a478f90a90c5a360c03780250e723a647368ecf0076095c06c80770cb23f742e18f3b0aca473a000c57d23fa342400483a90f0a109c211806f00da360c29482e51cca3bd471b8ebd1dca03640ce868904b60ad400083171e1a3c4c31e835306a23c847278ed508e6159404481f304590b962be91fd1a1200241d484270f0a360c294842900e201bc03691f31cda3b3c7218eeb01b20674344825b056a000418b8f191e26142c31e835108aa3cec76d8f3508e60b926c9c2bb2229360e29281531e0534068ba854c8f0b107421184270f0a1f6e77b8cce8f0b109c2148423083a18b48548f1e875315f48fe8d0900121f6c20e80c300e201bc03685250f0a3bec71d8ec31cd2335c06c819d1e5a10bc12f8f1b215218b46808ee7056a1a2400083171e220ea47f785c69a0301c401287391d2a00ec038806f1d86097c03b86591fba170c797855d239d192615d86488e730a6439c4785a3fa15f468487db0a4a01b4035816d001210c421691fd0afa34243ed8525083a01c401380171cd63c7466d8d01215218b41f881230f0a360c78a478580da01c471f806f1d8e0c6c3c24d8387523c4c8dc834e9a0301b40388e3f01b201bc76383170d123ba418b807119b601bc76380c5016a0d1c17e85c3211e0a647998e97058633f612b8fcc8fdb0b7412d88188fb701c47088efc8f3f1dac80640098afa47f46848da300da01ac292816d23fa15f46848da3083a) (ReplayFast.packedGroup 6 0x60275ec07b0c353a563ac86169cff14d430385749cd31b341874e67a3ea1d62732c6052139393e727909c9cc70dcc3cf4e5f80ba08a21d3d173220a0e9a72ec3971ca5396e2c6904a9caf007c1144e538c86393e2e9862c9c8b02940b64e3d85ea0aba71dc4010acd38e62fa8aa29c6f13dc2eb88629c5f1b541884e2d8eb64032714c1af019d200e00088029c3717c47a94e198eb218523c5c0010f1520d600088349c2f0b4c2e34e11888615e2707c6050c8538360d781ea94d717c42fb8a6a9c170d3c65e465d81b21972704c0d520ed002e2bf800a9b8f03746e34e078c4e456a702ce571cb9380e04391c48fdb161c8cb4133835604ca11fc2c1047d1e4e07687ec8afb023c3c9435186a215f2700c1a702e537fe07291189bfb076c87c4df588e644f26f9c2cb2269378e01f80989bb30af413942ed81ba0bb23a7c46b0e9d1d3615f874c8e9701a43a54749806e1d2214ec1bb053937561bb8fa09b9b07047f74dc181ca45026ddc0e5213d1d0e03287429b670d9c7bf46b780961ada6d1cd451b02028a6d0cf811f4536467fc845709460f2425d4d8d9ff2115c1ea90d29b03007400f8d5184fe033422b4d4d8c7e19142ee835b09ed000e2b280029a9705ec27c4d498c56351e0bd84f70bca0d8a6a2c0b9017609fc01984569a87122416980ce9a8312148584d3f824612ea69cc217051d34ae0bd878e9a5307d41254d1fa182085c86587409a330c1419e4d1789b243c2689c2110f61343e1c491c69a0f160c10890fc9a0b0b241284cf189261aaa404c02f003608a23f6c3b303d51f560fa824e8813178c2bd4245877e1022052d07b02dd001607280a48007000c00241f383e609123d3c059025117fe2ff85f50bf62fc239cc0370e711e4e03580df1ecd0aa606f82a8844f07dc113478f894613da3bdc53d00691dde1ce836706c51d960fe8f888e73034c7b447199012096c68243fd87fa1c6446a821311bd1c66107821111e90ff645c88cb042e22ea19cc59f05f909062bc8575067204ea116c2c90499002e2f9852d2376185a004c56523990006000800b001201b411684270852390a116c06d00d634a42128d2c800347f400587ed0012000420e822d084610a41fe862b04810ff61fe806d0c5a42a471c43fd80da3bdc627424188521484293806d04820ff40d08e4487fb01b470c42418852149c0368e190846107412080b500da005c8a08d071ba9090606c8629007201b403781c720ee1a641408ffb00ee352c6d1824104b6098470d4241884610740368d071c5108b6036806b001600245fb83fd0c5a1e4c3d38ced00da01ac00585270a4234ac6878d17000200fc06a8d2d045a0a0483b422d80d6002c036806f1a3600242af84711b46346412c81ef048208b468f82c30b8634ba1fec41d2152344a15ac6331e9a1862120c1ef2405002e120873900150a76279818080173c5c00482410e321ddc14e87ed02c2000407a806f00d6018400583fd08d60f143b28d6d1a9236346d482b5033a037481a476581ea01bc0358061008e1dec6a08d451a8e0ad40d490a7063619443418cf10c961d940f78d43203e34fa3bdc04701ea01bc0358061033a1dec6c58d67214e0c6c16086830ca2192c3b280d503de35ec67c901f1ab11dee0ce804701ea01bc035806101ba1e3c6b583a1056e1dea3c7c0dd033a03d406380c300c20ad433886511aa234e4326823b099a476c290851d0cae1f521fec06b1b6a10846e5400b8012090438c8777053a1fb40b0800101ea01bc0358061001635346b88db51b2206741df804701ba0ad41fe868f0eca36041ad91271a75002e3f68241000202d400b800b2282058420e80c7016a126426e878e9aa3067406e8fe48f1f0d4c3c7485d844615523c7c115031e1e3a005c0090fda090438c829d083a031c05a849902c201ac29084dd001606740d58d5080172174316846b00de01ac6d08d6d1a9236346dc8dbb099a002a42ec06b0bd6217460348758bda17a42764777883a031c05a849909ba1dda3d3c089010e022c035879319de0d5c67b4793816a005c8a0477b8ef607121fec68307fa19ba3bdc6990d2a1a1433683fd87fa04ba14ec71904821fb4004800100d6107443a85c502c21e4c06380b5211e0a742748498853b01ac43a90991a9601ac1408371053a0d3c18b86650ef61e9c2c88d0290eb30442108c068f2701ac6a484211aa51c6612087390e320024214842304821fb40b08e668e33002421484230002090420e80c7016a126406c8027002e148426e83f1033a03d47ea80131e450906000811500da01ac0b3800123fa1494004824101ea1e4c0d58471099a1c640094793801210a42138f388483000443a8009098e09043c991fc84830454120487580020454036806b02ce002420e80c7016a126403585251b9a13343c9c1db0f251fb66d9841d018e02d4813806b0002045414fc06d02d5004e0d584cd025d0026009829f083a0022009c00100da004c035811502d5004e14f8013000201c43f68dc110ea3b9c2188ee890eb370443a829f0002004c6ec80db022a107406380b500e201bc0308df31bea10c47638f27056a3fc432c91211bc63cc26fac0db018e02d4038806f00c23b0c79282b51fe219648908de31e5537ce013801708ab342c22a4de3835644ea6ecc07100da38ec2188e3e9b8f)) (q (ReplayFast.packedGroup 6 0x17ac29a9110a43b13fc727521ba43616142c389bca0af415c187521b968a16444eb5219860217dc18f521785c60e8a90ac6b702c944f605e913ca41302440109208a427481c1ae521196ee2e542688b40a41f3dd42bc520d812200ac8264f9d82463e748528194a3ff18141c191e91f2e122428c80bd23fd298e2fb85f514c5482e240851ca4130d7c1b08093240d05e60bc904c9c6f0e4c30691ef06ba051c71b520786160c3401a52058122023c0ca520383ae065c06f8166a4030b0467e51fd86c20d7c04985df23f936ce6d991e8a3ff06ec89e51fd87063e441b091f385a619028f7c3050726183482f8344a3d30e0c32151db8792115a8eac5eb061614e42f351098a6616948849136a39b0dac87551c58246138425e4ef583ba0ee22e7c49b0b9e3bd28e0c59d20c146ee2ee84af1f29465e8f78634a0070df4801515b841e0c3a8a0c57b0aee44fe2438f74a27b03240e08f909deb3bd425d50cb8c120c141b590caa26b138c42e512b860a0e4c1af5121860a0e4c1ae5119841e368a865c35d0eca432a88ad00d0d6b3d4c3ac85cd0d693c4e2e5880687af0f5c22c465586e6195242ec12309790f5e1eb885d09463c4c27b50f989c643461a68f5e9df7167c431485d87ae2174695896290bb43441eb885d08b60f5477d50d5842e292a868c3d70946217477d8f38a1970d2c68c50bf810605b2853c2170426261a84fc2c90b8d41ee307853d0bcd41de10b82131319417e3b2835ca09b0d8c1af82d104fd217642e8458a09717c48254985842e261281ac52f2069412e2fa8bb0a06b17c472d89e2a04f1c8c30a4f17894612d486f8ebd8792016c1f9485d87ae3af42ce885d0b3a3c5a75ec3d7094613dc6958ebd1e26259275ed02707ae34ac75e9034976713445d94f45841e27ba75ec4a309ee3c4c4af84a31d7a12d486f83db022a0ff47a291289d7b257c29784cf09c2237449482170b163d4c2e58ebca06b0f5c25184f71a5640d254dc4d1153540f6108899aa06b23cc789c47708ae00cc013801f09ba3c4a813c59f1e2e0f5a80fc4a32037017402c84baa00b17a418286090bcd400e1a38d188cab195430b43d787ae11627f8c30506c938c61bb8e309fdf44ac8d74fcd842e084c4bf46fb8e221bea732c71f0dcd393e2d285f90c653636180875121a135361088f52974316344f14b9b847239da229c5d30baa15d21ebc4530c4e167c2ce83d7236a3cbc7328d4917362364476893b127a240c4a082170a5e393a5cdca3b152a2e6c5d08ae1174e085c300900487af114c2cf8fcd127e3534229859f1f9a250c227859d1276167c46c82170a5e24e4248892307ba152c390872b0e5a1b546a885971b4624f42d183d712053536229859f1f9a23b26a4cd491b1a120c6a64e658c0a383c732863f08ae46f41ea84f706b2179a1a4c30522060df430483490eca0cf27e8c213131d3f3e3038fb69f9b080c6a443d78c1e3c8c2ba83d71e713f1e0be839709ee17743214fb1a17e165a7d1c52d0be6400a7c4c3010c0217424cfc211133d38ee29985a51c753dbe10989829e8b45d418a4f31842e01ee03d8f449c6f1d9468c4e1d8bd246da229ce37089e114c8da8f2f1c3a217446c893f127a240c49d88ed042e14cc6d186d30e4e1cdc2a385970afe168c4a08e8f8c0a18fa746c2dd0b8d393e30090029c3b0dac7278d8c89cb13947ca4d478be63cc2229ce3710ba114c6a38e37128623b446c893f127614bc10b8e1d22060d9c8308903128217f47e78f529c3b38dc2298d4711b223b449d82171272250c49f8f23122e3a344a085e920c211dc22b8033003e0f541eb822b09ee24d41a983550bce182470e89029d1b14bc2f88f530b163ec270ed10b06ee387474784cd1d19217642e8f389ca7085c6d1c301061d351e1b58d469b030f548e0485d8066007c42e4d518a6616942cb474181e20bf2229ce37089e09c46a88e531f12080c3a0893e840735446c08da30eca02546c6836b02f6064c06680cb08a63dbc27b81951f22080c2ee813d02a607647d1474191b224ec10b8fc70e7a1d0438f86c1225211941474fbf86d605ec27b85d70c593e8e1a0839c9f1323b423b8d8c9dab0d9c182837d06bd39760f385289c2f09fc1638e169aa300bc0188d509ca73604729803310bb0f5c1e4885c9ca7115c76a8f6e9c6f0da471b8f891ca639741ca8fa312713e2671b836920c23efc7c48941122e0da44a1893910c617642f5835d12760dcc7e6900d1f9f16344614fcd8ec61bac1d182dd054e0aac24b90169f7f38dc227827106d2418449f89411272218c2f5893b0a5e3f1c39e871f235a3ec624889229f4702547278457004e42e27c4c2f7054e3f3c1554f818be217d44a84f7f8dae0c7a7b4c37307453d9e1e48f6f08ad3d3610990fc9b67177c6d94f3988ee115a798c57f0c2d3cbe1c98f2b8c1a190a792c30522253c8e1e7847f08ad38de0bd8e369e4317ac431407b860201ea78fc5910b0a27e278dc0951e8612d425b83c9024200d278bc5ed10c53c4e04a84b5096e0f248264efb87923bea781c4cf21a93bee27184b4976f13445db4ef980022132411c00110453bde07580829deb0454188431386020c4a779d01b0c313b9e2fe83770c693b962fb86169dbf072c0674edd87ae0f242a84ed5840a07dc2a94e2d9c5a1dc2761c1b70212) (ReplayFast.packedGroup 6 0x8140938a3b952a28ec7988ae094cf299c04b836b241a18346888f2f112242ea093c205024e14bc5d5ca8d146a085c2e8807b0afe2b645c38ab38726195a102c36b040a1764559862d1756025c5c581e102f62f1624b91a68b830e0c1dc85c10c812eae2ec836b0c5a17945d58a5317152eae04b84e517152c462748f949567025c27485df1f29294e18285e5012e0dac0bd90d309f6143404a8f910172076c8d349d189d2416a433c2171edd139628590d287770df48044205956608141dd420386d605ec826801d06be0d8c1688025241a080a1ddcb8b10ce0dac906817b06be41341b1801d05a2080e9218202840b025c10283bb02ea05ec8038dfc8777025c0f0836b20c248341af904d234e0e0401280bb069a0eea102c20502f62e24102817b012e28d45888a8d042e294c30490cb13a213941b982e3167e0e8c1ee925b0dc9294e2488a52840b025c1b5906106be41341b19233040a3d2480246c186d605d489e42918d820a425bbc60709c92ace0938b8b024e025c30284e5245a294c5464a6786d60e5c0ba835e94a30f745284a53971228d456c8b3f042e0c041ee880694a3163c8c84891872a16ec320463b8a1e19122a5c4e923710d2644e863e861b0e548f9835c824f025c2858d4b1a923efa04bd1cd012e22241a484cf061a2f0c251817b0c76437c27d830b024e3c6a1a4c097239a2f0c186854b0bca473404b834917ba0c1457b85f705fe2abc8bf811509760dac0bd8f9c8a97473404b830d0c762f0a186d0f5012f0d2404b85e505fe0c2c18683050a962ac45f18a5115f2085c18786d50ec6294c2fb8891111a01ec30b84cf0b1612dc25a8be516c9294e5c9854b812e179453390cf1566294c04b83050a96291c10b807b15d9152e2a58d909567152c5298a0f178a2ad22a5cb771566294c533852f012e0c142f28a470a962bb25bbcaa51567025c0bd8a670bca2eaa529c3491566294c5bb8a679c6e47f404b8305141e299c2fb8f029cb72bc47988a4c9b23492c04b4d838be234fe72d898287773e341dd4be5824e0f8401a4baba1a6144c6c84b77812e179417f8217061e1b4c393912907b634fa04bc09716ee18ec5e34a419e26151a04bcbe51b06025c5bb863b2069025e5f28d830a5e025c52085f51cb6261a04bcbe50a5e2ddc31d8b771b062f2c5d580970bea1864576477b8a761dea5f2c34916ee18ec5e44b779b0640f4528821723fa2ddc5f285f1222a16344f94e37a3fa2ddc5cb852f1c6d40f65bb852f23fa360c5cb8e378be2396c4e94d839b062ac25e2c5f11789360e5078d831c6e17c4781c621133538de71b863b154938de5bb8ab49b070d245594d4d842240f2310c52f1a9917466c18546812f085c1b58393224247bc30681231c6e09c42e88197029e025c25e8d3920ae0f6c35e85cd24c1186610b86210936152e10b85f706020c3c36986d50e4e1d8c2a58f030c31201e4039128a28b1c7c7c78315061e04542e6925d09753fce10b83011fe518ee0bd836b06be17b42518d2b241618ec8a252618e3e152a6a6c58d1a99400e3b29002a497179490551ff8d761b928fec34917292dde5bb90f5a39a2e3a82fc5b3236a42142e34d838e4e360a1d7c3af0c3541762bf858d13e12f164cd8bc5207b16343914d8d8bee36325bbc34917262e5442c885b146e2a3c5bb852f042e17d47a9857f0b162e445a08657236a0e5c1ca8b830a26125406747238c2a0ebe391916e86930d248e683af17850d261a48bc70692492c5c94d1981621c2c2814bc5842e40f22e8c30520be34621a4c3af06d62f141a491ff0ba22f2a310c3010c4117462978aa5148e2eac57682170bf60c045c1830f0da61b3439385d12252126c1ed91fd09be12d25e2c3af178a1824865837317062a945958a47042e18744f191fd05c644a473283a2978b0ebc52383af21ea2f2c1b58aa5042e2bb46d18b8324c21b4c366861d20ba1cdc7a585df22122f120bcc36b005e05e2919c36b246543d692690f4a4c32a9457682171b461b4c393912923fb0f745ac4ff38c063fcc6d150f597060ebe0bd836b21ea47f41d7524b8946495a87ad24b21e93f4610b8fd0930b084c4c243af8bd20dac0bd920b0bba17941af8363075e187a7e8cfd1142d497e3038faaa26b44d48dd9256a4bb0f6c2a5525b892644a292ccdd51f373e6c6d152578246138c25b5057842e415a92ac52f0b3143d60bd836b241617742f2904d06c600743b28fed040644f428e90f501760d2c0518341027a064a8a2d1452099080e0bd820309f1482e0bd836b21a613ec89e920a8d831b043955253900e45ba678ccf104dd494611c8568a49f120428c524b86d6492a6c8c4fb024636428b1c17b22c5493627191b8a49705ec8dc90c9231d492616b91c2a48f154402e8222a48b13ac8dc52438d0e42bc0c94f4f9e9e18621d7c17b07020ebc8db91a70176351428e8d4aa483032c24c523f819a0b4c8c051e58b46479291ecfcb0de948ee27590d0a47313fc18c523787c6154291ac5530aa23d6602e8f5907e148ce87a80b70366469a87ac36321ea0d7a918c5f916a148be0178033095943260b090c8a45b0e4c865522b85ce0b7c0585229817614728fec38323f93e461ce8f90a44f120422b52258b3a47ea911c5df0c8148862ce85569fdb06447f68194a43f007401983f0a223)))) (q (q (ReplayFast.packedGroup 6 0x157477f4f698bfa3e4c7d04f13835e02440778fe69d6f0f040248014854b024c04782a50f5d38ae01c80f701b205cc92380789c4b06ac26290ce9a7f11c48e8411b8d063f2c08d489981d601ac0e09038912711ac1e28404911b10f4838488b81ee066c0b948898342046243cc109053921c601c911a875b0eb43164841889603ac414c5211dc515b611c856c9037167c7bb47f18df23dc409747ed8bbe17740bd90d306d642f23e5c23d0ad11e5e0bd836b06bd002623981ef00111de677d80968b331384757459787ce3b122b1cee71b123e121bcceab0633133475842a7a1f615aa030c7cb00c2224c7d68061112600044208f9f054e20a440d8061112621c418c80c5018601c4037806d0c0a181c44c839d10f20ddc75b84cd1c490a9e0308893000248ec42042a1a4aa082413882a680c3018444585f31a7e3a54030888b002e009439d83790ac6167c17b836d0d96168c44685330b3209c415382ab215a0a822b1c3790926018444587f11a0e22242f5859d1f161e5a1bcc73b00c234fc44580c5016a01c4037801710520de417e87f105c6028c93a8ea51dd237ac2d185630b2e22321bcc0611a7e222c2f986170ebe1ccc1bc87790b46223429985691a2221e23bcc59f00c234fc44585f30c26185c3b186eb105201bc2e382dd0ef20d3c3f647799ed2471a365c59f05ee171a1bcc0611a7e222c2f986170eae3d2c44c80c7018a01c40368871111a16f42d28e4f1c8e1334799406180020184420927310b101863bc80c500e201bc036806b00c200942bc906b0b462264446900d161e1b7c3ac8373035a1cec93c881b06ee0de4414836724f6177c1ae887104fe1404789828105ee1b2c715527b80de01c42bc85a30af647642f1888906ba09c492a527980e201bc03692778c1e49042f18344a4eb01c40378eed1dd2159475252738b1a2224938c59d24df0f9c8d2526d8ae63b7a6e3c03f1b8d15f60e0857c9bc703546f152338b4248ca8c3c6090696461a2d8c2c50b6119460328650801315943aa8008a4d7067486742ef85ea0bbc06752698a763dd2933c59d20be195a932c05b07e1498e0779000861b1904169830d06c2043c0c0526189ba12da3fbc5b90fed4976287909c9cbb0e341c580ce9c7b137472e476b8ed646a26e7c09b1c7936fe048809509f536de1a88db71b7e373a904c36b0122024c05e80bf2116482292dc0df0145492e29b83e50aa139e673c8556a48f1a3c32d45ff8be217fa2b8c5710bcd490e1b781e1032d4906307857aa46714e410f85529e431674790509181724242916ce991b9e095c767520d831213ea905c4ff21c20e92903c12321bd47f60418166a3e71374294459788c6165a8f7c123233d47761f284a5097546b6048809306c5469e2ce8552a2ff07041af513d816602fc17e50e588ae14dc87250d9819a43627acc59d1b2a3d648fd5115816e49027a4cf490b8d43d602e8550a1e72d8c2c389c29fb303247ec509381e2424a86cc0bb05f907e62f181f9248d42ce01790b2a19f03d409750cb85ee0aba843c59d0bd646da34bc6970d1e05ca50cc59504e91b46368830e8bff17fc50c433d867a053c1a2505785b216f281ec345069d1a267368dcf1dd6390c3448ecea06b17f486c4dbf884236fa804d22709f540166d1875d21b105de0bb84f69fd7177c8ec92069f7f183c78d85e69f3b00e403c4f9b841e09aa78dc3071e353e4602b86869edf06fc0b64f4f826e059a7a4c0b9017616f2798c47723b53c6e18480349dc711ec24c4ebb9dc636c412d8eba9e2734b42668dc29c5738ac2668ee89e0700043de4edf85ae0932745c49908fa171a743c5f11e9d0ad62f882b49cf30fc429b8552839705dc0e581909cb7369471bcee104b63aca716c13902cd36462f2833c9b131b6c3b84d83820a041c2f341d783ae3b7a6a6cb751d3e097c6c44d4986960cf269fc7cb0b0e222a5f2cf9b1dcd1fb644987cb10361fb44454bbf84723e125d5c9f504722f825bec09b03252dd612e82671ad12c3e71691dc94cf0dfc8434a5f802e009c035807107ee113230cc5f70c31294e5a384d116f928ee58384d1161d1b065ba84d1167d170629791ac82f3085c88a4127824e17040bc85e5219905e60bc8127012e21742e081db012e14a4360848f0a3d217604b836b094605ec826803310b928662fc8bbe90bb34ac87984fa8ba3297c10b8ac082f3049c2e085ed06d618b40bc85d10bba43322e8c5bf0c8105e61b581790bca0d647ce84b482f30e5c1ca80970bda0dac316920d10ba05e425b85d1030614a424890a9217517461cb8395012e0dac8268025064905e642e809707260e5c0bc813b06d612c40ed816724063fac0cb45c1812e137409343bb9cf23a2c2ca8e86864b123c24b8324840b14bc2cb4127824e0eec2e08a3b0409170604b8127040a17441b585d90c5a177c0f085c1060a14bc5298a0b143217dc69f43bb812e07841b583ba94a7294c2f88d4d134a3cc44cb4a53952e3cc45714203a11e0ee2093c203024e0c141028a67012e17641b5862d0bca13945294203824e0c142ec85e5040a025c1b5862d0406294c5f28a34840714bc2728baa824f049c2e88203171117462978127040a080c2e88a3d1b06282a2e8c205012e14bc54682170ba2162c2488b3e97cb2a347988ad894cf396c555412794ce) (q (ReplayFast.packedGroup 6 0x244205c77706c905c66b285951af1003605f80bd012602443df800d02e2177c307877682e305c400687bf017e02f404980910816178c3bb8fab1109102e00680bf005615ec94e857b001a1efc67f861f110a05c600687bf012a02440b8840b09fa17742f085e50af633fc30f889688171efc0068d7f02e3025404884fb0bba17842f2857b19fe124430f88a50fbe163c427400d8f7e192404a808f005a006404980911aae497c8ae840b1c26003468a8ced1a3a349c0b8874f1a5e11849668d23088e0fca0b8c7070d2605c2205c0c1017a1474203c6070a423e52006d25f22ba33ec2ac8091001a34f420386f50d1e449a203c0951b920f14235802d0032101c20e842107e636e2006c559012a00b400c8471099a00343a5840d08160efc20e8db507ea4594437474b8122025469d80fb0df23dc4009400d8ab2023c048874b0dea1a3c3e9800d19de03ec70047d38126024469980fb0fa500362ac874b0dee11c40d48069010a024415e87f10ce2035c69a918b001933ee2ac8095012236b469b8cfb1a421fc46d74cfb812a36b40478cfb0c0e00b400c8d7f16ee3b241fa84611b5135fe0608d7d817a14723f8c1a301f613343f8874a9aaf355c6bdc09101263fc26abcd5722da0d3a6abc7bf116e024c0488ff1103e355c69288309aaf0ddc6cc4d258126024441347bf8f7e195a67bc09301220da41b0482786ce0d823dfc7bf231e22cc04a80931afa367c2d985951b4d1f4e04980911a6634746c2874b206238023dfc5b3017e00ac7f085788d3f33dc6ab82891af519263df86491b3a1f4c2d9869e8fa71f4c4138dbf018202f428f4827817e02f404980910bba17842f2869f0af6349431e88269a4b0244049836499ff02fc05e80930122209e19487768fa7024404a92d88d3f024c6bf80951b7a37142ca88b28c93181c30f834b0ab202fc015824b1ade006496780931afe09643e9869f0c911f4e0498d7f011e364c67f47bfa5a64b7496b87d30b06160405f80bd005200ac12687bf1ade0d2c09d87b71a4a0c6c6d584eb2476209a3e9c0bf003200ac96887d2a5bb229496dc5830fbd4b6627c8884a5af463c30f80c1017e00ac30485bd04a64b566e2855d1add4b4e3ec80bf003200ac968c24d1ade0964967c2291abd4b3606080bf2372416c2de52cb812635fc04a8dbd1b8a16544598e7f115938be2cf90608b9746bc7f7872b0b9638ba964d027235d4b1e2c69298a40b07d4936503d89e63d8a3c9c6290f2603b490283b38ba617642f48df3076640ac81e424383de095c12152c58bd217b490852c38bee3fd46d152c1869e330295fc99b155e084450750a79cc60ee27a2d0a71e8a293a5bfc5cd061d273e95492bf0bd617a42f68b7f16f2273c2e452bf8bda2a2a4e7c5eb0bda273c5bc821315154af62f5804f045207dc11286290c4e1adc7ae82aaa5771bcc38652b98bd617b45c789d304262a3a95bc17b1da940ce8198892a56b078429446a18d421512959c5e90bda2d22958c1d3038214a242cc5ed10b2033a7b0c5eb0bda3d82957c5ed15bd4ab62f585ed12754aa62f485ed25522dfa955c4450d6d4aa62f585ed16f216344e748538bda214a66cc4c7098a3362953c60f068949463009250a01f167494785c69de3290468285c69c673acc719831b1de13e6e8078f9a9b6706d40d78db2a54b0c04300823922b615a438e86cca547040c14e52a181360aba277c21122dd0f561ea84ef08b94a7e10b85c8a0c70074831529d8662092a94dc2d50652470a94cc2130b9147ae2d08552a2ff06ec8bf4ea59d4a47ac6b04ea59d4a096c12b8e809d4b39d41308ea4a52f018c03280691a494a5613182551aed4a4e3158192a42700cc0158025003a0dac909529183ea38520bcc5f102f14a3e74790851f2d49fe26e84bca4b7012c92d51ed80b612d2363c6c705d146de04982d324c5468631481909ddf3bbc2af8ea69b2317746c8400388e6000a770c479083139f673e8e891dc209547594e7d9cfa098c12c8e9e9cfb39f412e8e709e6f0f742a24f29a3da4682765c0ef0a513b2626d8f949d833b047648f270aca3cda760cf291d82156c7654f298abe15747944a69a0da268600f8082931b27f44d08217131928761078211157528165028a69041e2872502c213042228128c4d189019d379612d8de48d9300ec03c41c983921a6c364432f84a2093419781fea15342a42f691b6a15312440e1927f096614a402d85ed0c56423c1dc81c106fe42a42ce90bb005a0fca946c03701314a2e07d812ea5130dbc0c943b18762423a943c4c709a54a1621e8412a5070f142358406a50300dc03c527f83863d4493ec4dd02de14a40b384b7068e06fc8b8527b889e13d28e7c05d006a0f9485e42cf809e08a411185a10aa107f60fe82cf049511fe23f83cf08351c6e07886a9888a020a2c9c55d239e1aa438d8592a4f30f2491346fb8df616ba93ac06500ce0c8a82ac59f20a949ce342864d093a433a8a6c50b09ed290616b82508d6b142423b84f48b931ad42e48a408d6b1ad430b511b8b6615d285ec05d04551d763ae8da2a07301748a09005848e088a7f3c5f30b4a18ca7c9d14d0c6d1c5628181730d1e1c523b9c7330ee51cde1b38361077206bc93142a18a5e1c9c39b82a10a8d1a9e1b686a69c6f01cc6a68e369eef17f48024eff8aca) (ReplayFast.packedGroup 6 0x17a4960481f8066007c703481381964192407c5eb0bda0fbc627480d9ee2197c218841d0bd217b4140880f101a0a6c3f18c87199e00ec132807709da03640e98c76901f1a0c7e480d3251920362f585ed07de308a3fccbf7085e315a3fac41d05f229a23f8c01f20d91fa60b18cc08fc7015c7b047d98bd617b41f747d3802210123e4c7bf1d123acc12b8da48f7f1efc12f82591ab51efe73882651ad11eee7bd81b906b91ede0e985288f671ecc3db8cf904ba33d23dbc25f04ce377a3d9cdeb1bca340a3d7cd4d1cb51e6e70291e31aa507e60fc82248eff27fc2c089cc881b096412f8d6284a73a943bf825308191e462a18b428f1b264c7e689b88eff3a94131826504b2359a3bbc5fb24611d76074874b80a2020a134c5350b66182c1348574881710f42a8400d88161d2c3ae8777003200a40948091012a023c94984fb0bc21dfc2a8800d10b6124441c858b10c11dfe01692650922216a3bbc8570ebb459420581230f291d2e205916b03b6048c42d440b88161d2c3ae916510b51d760ed87908e9f17842ee911a8e97102c3ca81db10f5102e3a5808f0122102a3a5c08f0122063c3c8471787ce43dc8bc46e989b2436a34fc08f0126422217ecf291ba9003617e8897001a0304016841b018200b40068f750c0e3e7a349c08f00520064048812902a6064a17ec00d018200b43a58f7516ee106a134c0c1005a12447ba4171849615da010c5df0bc615d2006c00d02e23eb48b6826905fa1dfc34981150f6e1eec01080bd018202cc05f91890f660c04188815b0d9a46e47a586d70fc63b9c7c285a30aba15e43ec4693811e00b400c8091031e05848dc920885fb1a7c8dc860504d2008405e80c1016602fc8c4916d011e024c0488f9f02b605840c782fd1ef6102434942fd817e02cc00c802b05f91a7e01080bd018202cc05f918922da0064015839d19ee0bf617e822304a509a601080bd018202cc05f9189012a00a4048918f231a187c38b813b0a3e16f43e4825f1d62388c7568e4b1d563ad42ad87f084a7097c13382651cdd05c63d59161001a1f7c0b88253004202f406080b3017e462404980911ef60d3c2048e3706721a7a129c021017a030405980bf23121f7c17e834f1c6d05c604980911fe21eac05f80bd01260244058908a801b00340b8825304d21674060809301223fc405890570b8d1ab62af8dc484d305c405f80b30126024413482fd060a3dea155c5c31d6909a60b880911da9094e006801900564894111800d244a08240b885352482094c16e822f012602448ac925f0fbe20c413486ad0dd20e8c1b98ff084a7183c04780930b3a48948af82ab06e23eac3d54171801a094c0b885eb017e02cc2ce916d244a0bf4383c2990c5905c61298361001a1684129874f018202fc34f875d0c0a1c1c2de817125951d7604780911f2a187c7cf815b02c2063c349474f86c2168405980190056020c34f84eb1f3e438c2ed8f51059d1a7e0478093103e22bc3ef88130c0208e41808cf706d20dcc156831f04121d721b0c0bf016645b417e4253801a0d843c6869f0e9e02fc0158253017a02cc00c808304461ddc1ce92450fbe0d3c73e47778056006411180bf04a603041c1923b20ae207c45988130ffe22dc45787df041e16945cd469f801a1e343a7869f0eed1d3e04780930b421d3a34fc0190056088c34f87ff0ff21ebc3028f9f0b121fa23bbc78d06c202fc05e809301220e743bb81710bbe3edc457478d86c2003405f802b049602fc05e80930122475c204860b0eed1a7e04780930d3e1e34679828319f11e3614282871ab10d863c6809301220d841b587aa8f1b1e3470791b90a42024c048907d0f351e3600680c1017e1e342de87a38b3a171a0b8c0bf018216f4015825302e24b523c6c0bf0b3a1e320b8c55f02e11e3629a86070af634a48fd46938efe1e8c2c4878c8817063c3ca400d801a1a4c205474f86d20aaa205c74f114a4b6c45780c1017e02f401080b3012602448c485790b66102c204c5df08111d3e05f80bd01660064049809101063e7c91d85df0c0a0e741b24717812a02442ee84fa8d27003434986090166006404184eb1f511a4e00686930e2d1d2e8c9886a8e2f02446bd87171daa20c238bc0bf017a024c048839f21161eaa349c649016600640418491112d19268dc8163231d02c6049809107263fc2006c0b1001a192405f8019012600ac04883051ef608ac349855f0e2e1fd4406824d1aa91c5e324855f003200ac115800d0b0602fc015824d0f661ebc10b8d548d270064015809301220c147bd822b220602fc059889f101e1fe410b824d0fb20bf4206d1e71aa902c60068649016205c42af840d0bca36fc43f4507817e03042de4171817e03042de80bf0056094c04a8d71012605c2058c0bf0056094c04a80930162141c6b8817182e235e42ad88ac816302c4283c55f113e22bc8dc855f09d621242c787d8816300a405e80bf0056094c058813b1a3502c605f802b04a602546b8846b011e33d40488d31012635943178069010a03ec0d185071aea18f46b582bd02e61a4c05880d70b86359a283c0911a62068c04a8d71078a11ac0168019099a141c38b86f7080a107421083f31ad91c1e05f802b04a602f401487070c0a22bc09d88770abe156c68d8d79099a18e46ba47078bbe103605f80bd0126))) (q (q (ReplayFast.packedGroup 6 0xbc411f806f228609348a58c8f192200cc0f68c830d66105c644855b07e91ace2e18c91057e022c140848d1e7200a464581990b2a11bc359423f800605c42e182f105ee02b480a8293103e1d3411f8025002e42b23a6c4171012334c4188ceb193e32ac66d8317077e11cc3a685650ea920262f585e9101e0fd65b789c70b1a2da211fc5c302e2000c056829305ee0bc480a881f091a115c0148199047e334c616846119c108fe11f8cd5185e1184671423f87ea08fc12f8c971836118464d43f580c6157460d8c9319364a0415f91f8847f17b44eb40ad8bda323c6488c810aba097c4eb400382e2170c2f585d50ba617b417883ef087a15d4056824d1cbe323c6488c8919020b0c12f8002815b17ac2f6801d208d00a62f5862905f2167c455902f011e455a011c5eb0bd20be417b801b10120fd405681010206008c1a78153023a0c5c0148c4518ba31b47ef80d91ee2197c0b8928101423062014c5eb0bda41441fa803b05ee17a4011834f062e02b408e81530206040400d82f90b6208fc014826519a516c606c80d30142305a11fc2f70bd2008c1a78317015a040c08083f50b6208fc3b3c4912571191e132854313a908fe2f59149047d16c617b85e900460d3c18b80ad02b6040c08083f518d205c462987670d9108fe21686c90cb21a04017cc571fbe31aa014cc670ed2313a011c0ad02020fd417b82f9005e008c01488ab047e01cc43d816c847f0474079c48f03d500be06580ad0202312c0818c630bd6202464283f5004600a401785d705e204d40e08df3197e13dc63980d9047e32dc44f80f30cb207bc3408c951fbe0c5c808423f8bd617b482840f387ea008c01482f1005e02b408085eb101232140818c63026a37cc63980d91896022401d806301e6227c32c86810c8e004c1e08cb91efa32ea09acc4b0ba6176419f8cb50496325412b81ef047d02b61fa80730bd6202407985d90bd2175c17b80ad033204d408981af02ca0d3c18b85b1186631146368039025a229606c87039ee2197c0b880788b630bc401780ad0bb2175c09a81130372174c17b85e907ea01cc0d78165069e0d141268559062e06ec079803b0b8605c42d886590d9201f406c826518fd16c60cc86810e0604b462c8c4d0b623152056c0ad004600a443d88aa913f05c4364487b8bd217b4246848f09d902b643d83f500e617ac40480f305ee323401d887f062e04dc0b58c53015a04b47b8865f02e201f41328ce4815b0c5c05680a7035233f46638329193921fe2f48e0a90f7133c1fa8073004600a417c82f110d6033c2ec85d7026a044c0d7816690d717a42f6848d091e48423f1d2b9188a131c64440098bd6321465b8cc3197a312c65c8c95077e131c2b28009153e084c5dc43f585f20fd417b82f10fc5218626384c318a9212626289ce908b314466b8cd9139d1f8e00d80830bd620240118029005e17542e985ed0b8611148278491091a112c2ba80cf049a066409a87e319a6313c6658c87199e325c40784c704b2277a3f1c5eb101203cc3f18813991e31146468c89098e4aa23f1c5d50ba615d402487e3106233ac62b8cdb193e0c5c032812d077e07bc2b28f710f4200523f1c5430fc6203e407855d0abe3372407cca10ab632623f1c5eb17b50fd600d85eb101200c42f68bfd18220fd424883f7180e150c2f585ed171d0fd607982f705f2006c406813717ee0c5c17881710fc62fec0ce812d1ee230442e180650bd620245fe80310baa174c2f485ed07ea301c2a18a8116d62714422820b0b0e3adc5b48c0b1ed615d23f1cc11101a17ac4048bfd003600c42f687e307ea1e4460347e3826e008c01485d30bb212346f981d7067e054c3f1480d8bd20d3c60147f982b6300a3fac1a1038d1f8e2ec85d70fc606c40d781128fc712440f544138ba6176409c834482e30bdc3fc8171082610742ea85d30bb218a42cf85c30aea1f8c6698ccb084a10a46678c0702c61adc0a6877f06811f8e20e87d88eff452c8a182ac882717a41a78831197232dc2148f51180505c63fc841d0baa174c2f482f105ee170c209834f196e3d847ad801d02e1104e42487f50ff210742f585e90b86104c14a829b0fc632946438c0719aa3dac1328ccd0b2a27ec2c58a0288271fd43fc841d0efe104c603477f88f20c5c3fc841d08263dac7ba8c23199a20343bf881e901b2124178800d0e7e11e43fc841d05f2426c0dc880f101a204c7ef8c668eff0a4c424843105e2170c3fc841d05f21dfc2098cd48eff174c32080d3010e018c006873f033217ac2f6846f10c219dc37083ef0546333c6438cc50a42099466885b10c621dfa430c2c508263312424c7f9083a17ac2f683ef19a51fe617b8281109201cc031842d084610bc6728cdb10620c5c430814f02b605843fc8c4118fe03d43a186651ee230b414a829b1956323c791808b03e23adc67048619092216e2178cc090af11e409c8f75005a1cfa424c41d0baa174c2ec862905ee167c4248c111062170c95e86b70fea15d41568cdb2296107c6728163029a0d02424c5e905ee1084424834f19721fd460148498856108420e85d50ba61764314859f1092302466b85c302c64af435b814d0aea0d048a582ac909310743fa85c310922fcc7b584611815212660985eb0bd20a5414d8c0117fa150c7918c0b0b2a27ec2c88bea9063) (ReplayFast.packedGroup 6 0x312c3328c39009a1aa2004c0030ba6176417b829b0012017c1a0880d1062321435b8259092226a202fc5d905360a5404780030ba617a417882f7069e0d1402f873f03724aac5fb8c0118222fe412c834280bf4aac5fe40098b86174c2ea857b02e2176414d8295040e000c07986b71ea2017c225800881e7174c2ea857b0bd22ff46098c09182209642b288090b262804248905c80bf023c01185d50c52175c17c806b00961adc0ab8f51006a12341ec80290142072c7fc402f81ea1942001c0ff01b203cc17b85e9069e00bc1958329062e017c14a80030076008c14081710d92196432d86811fba193c0968cfd04860b0c12b855903de3f1410e8cab0abe150c6568ca7194a121c28d412d8bda311c3a18fdf186a317c0c383f681ff03cc17b85e9069e00bc19480ff062e017c14a8003007631c463782571f8a3f7432c8198805f03fc17b85e901e60d3c18b8003007600bc0a7815b02aa31d46188c43035203d40968f710cbe05c463f826500f905560aa80f3005e053c0c58c4d01b2000c0f8828103d5062e06c800302aa07c4079802f02b60a040c58c3b03d70af40b886c90cb21ac4139418b81b2000c17b85e901e60d3c18b803b0e061d0a0aac2f70bd203cc1a7802f029e056c07f831700be0a54001803b189230dc63888a50e8500be07f82f70bd203cc1a7831700be0a54001803b00e6008c2f6818b03d6059c1fb8187005e05541328caa805f017c03985e905ee03cc07f8003052a0d3c0c581eb02ce17b401183f7030e0c5c14081f104360364017421b98ea310c09a8c5a805f017c03985e905ee03cc07f8003052a0d3c0c581eb02ce17b401183f7030e0c5c01d802f189a31943b48265199104d609a8fde805f067c02f80730bd20bdc07980ff02ce17b401183f7030e0d3c18b80030076046432e869904ca1a1401741eb862e05041968c31186e30ec61a80d9057a33f20c5c0ff05ee17a4079834f062e017c14a800300e604540b38e2d00da0cb4014886b18f632a464e80d9057633f207fc2f70bd203cc1a7805f052a023c00180230bb20be40b0814701fe074c0ed8f7b0bb218a42f685d703020d7435a8329076601c43e0885304ae311c64c84c7193904d634186531bb103fe95c800281e703fc00180f303b64ae2079c0ff00be023c17c82f105ee04d482481b101e504d62f6802300be03fc0c5800300e60be417882f702d6149c0f58e0d0366318c09a801d0141062e0c583f681ff000c07f8265198103fe63980d90006017c14a8ca303e200ec17c82dd050201dc32c865b0d621a34327821d04360ab411f8115030e318c6ec819b20320e8c3728faf062203fc0b9423f80e605bc11f85eb0bda111c1f742ad9c9a08fe65b8543198106660b8807c82ab31846248c7101b21da202fc1710b3e18a40018209055a008c2f682f905e20bdc140805f02aa0664094805b0e9217ac2f68c230c8e30b20ccc03b0c52064c3a48c1701b201e432f869b06b630840cf81c682ab024c0aa8153027a08fc0d9819903b61d24614886b10b106662f68129002e066211fc5d30bb20cfc0fe8c4b183e32d464a80d3063648020ccc1b301e6447202fc1710502017c3a48c1480bf05c42cf86290006082415680730bd20bdc1408199069e0c5c11f874d027238b402f83f518fe30b43328c5680bf18a40cb874d062e170c0b880030076082403985d50ba60be42cf84470886017c2d8857500f21dfc32c84130d0206e40178265101e23323a6c5c302e2167c314800304120ab404985d50ba617b417c82f10e7e15d43bf874d091a40bc3e0826504ae327a3a6c5d50ba615d42f68809168a33ac66d8565193d08fe2e180930baa174c31482f10b3e05840a3823f0e7e15d43bf874d1012315c6728cdb098e273a3a6c5eb0bda12442468a5f0f2508fe2ec81af0366474a0ccc749183d000e00187550526207c2f585ed0e9a17ac3aa9155000608fc1788171033221ec2e18c2f08ea11cc6158819215d21ee0b8887a8333000c3aa8293103e08fc0cc889f1e72309a44fc5c3185e0a4c2ea8c2d183a17ac8aa85d305e2165444f873f184a15d42ad9143115220242468028913f30bc2e985d7035e06cc0da84f70c8230845eb8c2a8333034c00187550526207c2f5915500c60bc443d8c1d1846170c045803d185a30bc79c82bf184e0f0403c86590de619b488781990e7e309243dc2810e911d560018281183205c43a443f780a604a21fac5eb0bda4acc056cb430b1a26f2013c0570bd617b41fa4003804e0a6c14a8c8305e20a042e1800302e2324415f80ad052a023c2ec862907ed009e14d82951906023c11f85d90c520be41788281015205c401380ad07ef1eec39f40ad990e170c6488c8f0baa174c6448575077e443c05686f5049a194c0f68272804f023c2f585ed00ae02841f783f7091a009c0eb423f85e20bdc11f80d901a631b480a8c168e9b01741fb46b380b604a21fac3c907ed08fe00181710b8617542e982f105ee0a0411f85770aea01bc23c802907ea110c3598c87202a1d2461146b38332018c01e86b3052a0a6c6418c91057e3c8c64591f900f11ace03986b303ea1b3c85680591c591ace140874918310fd623c85eb1eea3dac019801f0452321c64583f5052a118460c43f5992217b46418f23191616545a3423f82e2170c03185eb0bd2)) (q (ReplayFast.packedGroup 6 0x8a42cf902081e703cc17643e380023be436f88508613178c184830707c63b12335c57f0be63fda1e9c3d31ee919961a391528157134c386870f0de61a6420280af0156071a32ec47109861014328d2bb09a5193e37a865b080a02ac03c464784ca150c03e8eb907bd16c621688891ffa07aa2c9c0f710e115ce0c980530321065602c8055032915c61b682ba8a0b040c0c044ad87a6105a20ac9cd0b1a2db20bbc50d02ed0ab6156858b204d0fde10983f706290a461488546881b070432b4257881a3b4474d82571ba510362068d7904ca39da1fad04b0bea17cc4368baf10de0fd49338bac87eb17d41fa92c71531104e1b8819087ef45d42a442e585ca0d721fac5f513b50a0e04a8481225d09fe13f8deb1bba0a0c6f443d586ce0eda1d9c1bb249d0d0e1b790d686830bdc1da433fa4ba42e2196c4a30be2437c25d84cf07b64b22145c28b0d7e0c3a195cecf0636390a17cc377242d0b4e1b882bb8b3e3ed2156c58b0a990a6e0e0851c852b0b64899424381ba090a149c36f077109fe13f8ed3050e3a0213fc289050a39ea10ec523043909d620e8f6a84b307fc126418b81d6062a121c2b90ce10906214910e847f068489d41ed81e207b210ec4812079086e24084f308b9081e23d85210a3107ce2b7857083df474c3b2836483db0b3480041eb81b201e20e5c2bf143107262618d3f0a0a1c2c37c41a988863daa0ccc1bd0275043603783350bce0f340868f430959062e22289a11ead061e0cf82b70cd905c623e863d0a4214720aac3d31ea904d61e78f5482670f3488b413186d6065a096c2d30906115c0198efb04fd03fe1eb848107a903ce1d0819f039100a690b910522b5008e23d909c80130da43dd4003800600240148bfb01e605840a38c0d17ee273c26384c51812303c038802281e7000c6018029801217a417b8029069e31cc079815f10fd03ce17b85e900520d3c0048c73028a312c03589cf098e131465c8cbf004706d4011402980d600242e985d9005205740b1814b18f6310c0c589cf098e13141a28c7918fa07040114029801231cc014815f197900a60048c7300d6273c0a2800918e6174c2ec8c4b067e131c26281b3197232fc011c4850051002600182f905ee002418b880d0046013409f808302b221fc2f4834f189617ac2ea85d30b8611144188cc3197215d4820402385ee000c0048317101a17a41a782811872008c60f8de30cd21bdc2e18f5102e220c46618cb707ea111465c8027877e443a011c2f70bd2002418b834f0006203414d86b70ece3212004c0230012000c2ea85d305e20bdc2e1802701e615d4128814d065a300a079c44302aa215c406402782e2008c0018027088603cc38d83f5182103ce22187f0804f05c42e18023001201bc00185d50ba6176431482f905e2167c2ba91430efe452c1268251011e00740f68027067e42140798491010630446098bf71812303c2ad84cd16a1009e0b1815b17ee302494b8bfd18022fd4022808b01ea1d0c341864b077e0f146038027181503ce19488750896300a011c00900de070c01185d50ba6176431485ed05e2167c079812d0b8603fc0b4804d025204c438d869f0aea1dfc1268251030e00cc19f8f39210a312c6318cc3197232ec65f80fb0266156c66040ff8b8601bc2ea85d305e203fc09a92c5091a111401485750272094209ac5c300de008c2ea82f105ee21fc6728139001a00a439f848d04824432096c1c3025a05b2079c0090386000c01185eb0c5217a42f682f7069e0cb419480f317ee059c602869325222ff40cc85ed05020a541fb8c01030e07c409a8bf88333000c2e18bfd038630342ea85d30c520bc42cf877f0aea1cfc3b385d90c5217a42f6921122fe14a2079c0090baa174c314859f01e6170c0cc877f02aa15d20ccc15705361adc3b38c3281e7055c2f482f700120d3c194832d0502062c62980f3198e019407a8743052a0a6c3418ca9191a194c04581f1057a09d4022864b077a170c79c8ce70b2a337a0c5c2f70bd20d3c19685d50ba618a42cf89cf0b8605542ba91430efe1adc24887e282ab3d5400f871a80bf121c02f41318bd6411202fd26d0ae600cc20d400980060a040048bff00be327464a8157029630d462389cf0cca131c60d92ab1931017e0b18c948013000c004805f025a053c601412d80da0bdc001880d027200a44358c0c80bf002409f814b1872070c00482f7027e053407f814b00060bc402f40ff80da14a424781bf0051017e0e1862905ba0a0495c8c85202a0a4c0cb8c1f194603546f1803f0cd64ab433486a31f8a07cc2c18cf122dd0026140800901fe017c0968163189619940ac8163187104b60b18c1e80bf03fc00482f70502017c2e985d910fe03cc0ab834080bf03fc2e185d300be01ac2ec82f105ee21ac01480bd025a0d1444c884510c2273a096c5d30baa15ec418880f255d03fe02f80090006174c2ec82f7050220345fb8c0917e60d040ce866517ea056c60684c702621a2c37e85c302e237d4609405f8012000c2e985d90c5217a42f682f105ee0a0402f834f068a03fc5fb8bf30cca2fd4349815b181a01c42ea85d30b861cfc8428c110aee304c9588c0f0aba13145da40ff8ba6175417c85c308f211142bb8083003e1052079cc2918a6199461f405f8006174c2ec82f905ee0a041a0880d183e) (ReplayFast.packedGroup 6 0x3d0a1c4c0011e8d0d2e87381268673000428587ed10f60d2214fc50b1e5d095e109852d06023e24734422987121992037c58d0afe271a036c3cb09e901ae27f8b9a80c3142c26e8754804b142c31f4001800201842488f02802f13fc731400180020e9c41a400180c200042f6806f00d601b400b83b104a5005e00b8025044600041b68017004a42b471a406d89ba01b2063d0e7014501b6000806d00d6079c0b640c59d92136c3c240c386d6366a05ac3730f2d01c60c88dc1031d00061d380c3016a0d2c0008ef90f7a200c03880010426210c10787e70b420824411806f00da01ac4cf91eb23f6178c2ed8847068a161c2f9865480e3030c05a880306963be400087bd002e009411488470b0e2afc2f987590ebe3ebc399830f0b9a0bfc688885100e2088c0638567018a15a2063c5a5109503160008d1110a2211c77c80c700da159414f83e306e60b3c41d903f099a391a038c0c7018a01c4037806b1d2e39d42b285bd04ad08a6000860f23b24b1c42140b5874e00041ce884d10061ef406280b500de01ac00b822904a60ce43c582131086304c73c478b80020e9c40b839d109a01bc03587bd0452094c16e8803104638c442891b909c620d2114c001102e200c18087bd1046005c01282090452368c71386cd108e1b5c3008239177e0c7c42883730c0a383c58892388c4b0c0456343f78a5a0fda1d3c49100c10e7654c80c38186018219dc0d901b63bca14fc5650abe2c3a061c491106a208c06183a7073a070c036806f06760dcc77c80011076189414f84cf0fad1896091878a873b01b4035839d02d90e9e036806b073a05b40008817038601b4035816b022a030c77c85f7104601bc0358803060234241d38b751e050e7641a84dd00c1030e061918700c1030e31280c50186463c1ce8823231e01c40378001102e21441bb8b6f0c3e181c777884696df01bc0368e328c4b1894030482380c2124441141dd83ba2df25b5c4a3022128065008b6b17ce163c5b74b6b8b12160c5b54a01939627f42c08a008043178c2ef85e50af64924010429f80d60a7a60bc5831e79039e073815f0e9612f260ac5dd09be3e1a609c59d09c6438a605c5ed1b0612c44354c058a7207d42a94205a1da0812600cf45257d2ffe0488e28821b0cd4255810c859f0da41ae422d83ea0b3c76f804f045208b411185a10b8d28662fa8a1897f7022c043808d1bcd2fe626c84bc97e7284c25c43df808e0f7a255c5e709562fca209c1db08252fce2548034859f3d440fa804f045214d416741138bc2044a5f5c107222208a25ebc34b0c12465203bc88b248e01da172c2e506c92ebe0498d42898b131442c4bad87060d9c1ae4b9b87ae404a50bcfd1134608441098a1696ff3c2477f8eb280ef00e406c807685230b8c108829096db177c2f1857695d7137425a47938b021e4a371c6e307492b1e2fb8d08958b0f1c25a4abf8be6161c30b4ab9925a161c4604ab1869e05a2392c89f0e4904a6018801f02512aae3ea82da954348cc91b4a95952a1a6254cc613069d2a5634288588d673e0c3594a8581a641ba089c1130ef52a067a591368583084c92942bd85820af474e4a5fa37a13d20ccc34f0f5d042e0858198943317dc2f88aea9427047c092803490c3066c430429581de0a524dec19b1c5516c601e85b082e307040b849a186de3bd24cfc2612529264e0f3927c91f30dbc6e748999132195a1c5c0c9071522de12d913890db110c436477f89c21dfa256c5d5095922ce14b8fa4915b034c94048a985ee4152452c4c31a7d17fe31785fe90ff167c43f489f81ca3932186c39506192266835905e87170e2c91f487f86da432a43dc5151f8d0c1e183907a90df162c78f486d88f21a923edc43d0545038607087da876713cc1d9486b80b23e9a430c0d5038d21660d1928a90af0a14946485380ae0f241f94845837244721d5c3ab0c59199e06b8666804f108401344ad8bb6178c256483185aa094240fc4e121b503ce0798ab09033138c7ca456d8b1215b2407c6db063d20362c78603080214b4404c2390ad51b3e2e386cf0fe34a142bc47e38b66343a3e0c59f05ee1a4c86547bb8c0e39fc8eb91fb05ae34a23c9c52d1e6d19961b786648eff04943b5c3e9097115b630184010ad91da6249852b0a890d0e1b7910106851d9626e90cc8eab43c479890128a4714b4928429588fa0a52079c0f309ba2a52079c0f30a52076c47c443389a210ca079ca9511f203cc2868aaa81e703cc290848f09221d548e6851f1f6a437c2518f1724190ab629685810acd0a262c482391d8d03ce27f859d0b3e2ae450987550a462a840798ac509222a141ee82ad20b6171424b8abf20ea16042008f1d1dd242948318ded217a0a2474b42ad89b62a52079caa1158e167c509859d157203cc1568a8509b22a52156c4cf158e2a842fd83dd133e0ab2079c5fb0b3a2ae42cf8a130922171454283dd09a2162c156876b1dd639b410880dd01e5148e2918aab0a122a5447c90f10946437c0c191db09f51d562858aaa8e9b407c7ff434186da0d020b3cf5102cd1d0e1b5817b1fd91c961b482ae8d4b149c352471b84a20b541ae470f86d605ec826470389b63d7a371c6e3063d07fe0ff8ede84db1aac13646c98e4a494235fc21709263ebc35acb7f0a8d1aa625191448d4706fc28e4693844a))))) (q (q (q (ReplayFast.packedGroup 6 0x47608e81d687d7093476f909e8613000402f859d1272091e1f384e10a2d075e5c8858713a50476000805f0a6a09242ce91a50c1e48941f5848d001a091c18481d7023a2a6404b411d823a3d3a124c60f0b6e09242bb43eb888208b48eb430980be00049388938848f000402f92710b3a46941f585350c1e003418485eb087e475c12384ab170514f62ce8ec520f2154a29dc4af0bcd145e925800d0aa2178429c8aa08003017c00091cd081224a2208c00d0aae154c1f6899e881f14e450944098b2216144f840018c26017c8e6859d1b2a489402e85350c1e0034000924b2282091c351400180ba14d430785eb001a487c1f883cb09da0f1c8eb822d22221d4c000832702d50e6e306839b18250fce2f6812303b6137425e836b1df63e440cb43e989c2437c61590f080bf017c037849100be0cd682e833513dd0f6606585bc866b161c5ed406f90de01bc4378b6913890cc60b4816d009a3bda14dd097251107964c2899882ab02dc914413986da1f0209bc39b073230da089c5ed0946179a02fc335026e017c0068491091a125414d407f82ae12f202fc335158a04dc03f85b70b6a13840068495052a1d547fc909b0226091c2b7805f06520fa40b68169073a3d441ec8a12822704dc0068335158a01fc2db8c37037216d424a909b09c204e41f4924108121dec08f811282730cd456284e10eaa124421e91c5174101fe0f28139036613842f6860f001a0fcc198832902da05a40aa807f023e1dec2ba43f389c200342bb85790bc214f429d843d1541079627081e5001a30da0f2c60f001a09241f98576826f0cd4562800d0cae04dc20885b50b6e07940df840f0a2e49da208c657001a10441248517848e13842488c370a2e06ec25184fb21e2437c3bf811f1ecd04de19a8ac50ed604da61cc8c90b1a257a5d0cba112bd1dae2db84e1001a30dc3aa84590272103c93b82470ade0fa41ce876b0d450fa6270807f07d21132207c40f00be4a9c2f2877f104504de19a8ac509c2183c0068c39066a2b1409b824709c20034207843d142612f261cc3f30ae904de307800d0aee2db42f083450efe04dc3bd4c2d803e115a3b5c3e107b1044e2f0876b02251a8e2f6839d138d079628e851f019e139c0f28c2c882310445b684910d4530de2468495019d2b1619a89a18922274c2c68b8e9087167c2e3429b853607041cc80ce8d47183c32b86a30689105631585c6871f0e3c1c880ce866b0c144d085b3082a168c19a80ad0bda183c006884309fe145c15a84a3099e0fcc2f34843934216cc20a85a3066a02b42f6860f1086133c7438c3906e6128c0f9833c87e714f41f94ab38a2e14740dd84fa93430cd44d0847b0c1e2acc28e829b183d268619a80ad134230e423b901293430cd4056860f158a15d429d845713412b167b589a1a02630e2421c0ad066a268461c43f38bc214ec50984b6866b02b426e80ad07e630dc19a85b308290cd605683f3158a30dc2db85b5108600343178c3b0bca0c9c19a8c350cca02dc0da90be987717b430781f30946410c28f85f3183d2b163079141158a490261bc60f0aea41b4562c4a515890fce2f0853b186a0fcc25a4843801a14a461b85b703a6210a61bc48f1d9614a4307800d186e09240e980ce98732d642c8858b13dd30ce2bc8577090a49a2056cc33015930de2bc85770a7641b220ac4150b22162c4ff4c35a3da12da619c5910b162752618c86b097510462da84110af11d36251874c985f070406743d586fa0f52616c5290a1a0e9a615c3e1142530a61c980c28e9b17b43a64387870e033a612c11522e603ca611c4dd21c130860f08292868707848b383432569307e18281bf037607bc1a24b5b96b60ce69268338983708447d14b67860219aa5adcb5b06722d9c0308b5c96c30b4c04b4b5b96b62d8419c8c19012e306a60cc5ed1df52d865b08b5b86722d6c2f68efb17fe018460c8a7c96b70ce40308b5a97ff0dac5ff4c1d94fe4b1c4e14c1b91d6306696388c096d3161c5b446198a5e186260bc7210e5a4952609c5110c852df65be899498173c5c8b14bff8246076c26e81971f2212f25f9c4a309c92df610b898093433c5c80943af875e03ca41cc2fb107118ee17d82f303aa1fdc31d80ce8fdb170c32241cd8706349414989a116fa07343f68baf8fee19025bec3831a4a0a4c4d081cd0fee46045a0c47b0c8920e61d887f70c750ce65a0883912460ce459f410d8422341c171872b0d5e305a000c00102192dd60008c0a96df00045d74ac780022ffa255c0010955044e0008112954300045f9486b800221aa509c00114252a660008aa0852b000414a4845800221121a1c00106850c26000830885070004141477b80021dea19fc001067d299e0008fe88267000409941ed800207b24e3c0011f7d267e000902c91570004933489d80024a3a428c001201d213600091ce909700048db42ef80020bba423c0011cb9210e00092629077000478947f780021fda39bc0010e6d075e00081d6906b0004533434980020d22192c0010649208e0008f1a902f00048d54803800244c23f3c00122391f5e0008df28f7b0004455478b800242d20efc00103bd1e16000889c8ccb000485d4655800242ba2f9c0012101122e000908487c7000481d43b180023e32067c001019d0e9e000848a806b000401a439d8002) (q (ReplayFast.packedGroup 6 0x6442fb827b0042185c00a92c304121024912892912c214cc38a83db128e17dc30b875f0e6616a429992c30eb23ebc8b9804506021d5c36b86ff02561004201856b086e08e419d877d0c8d06468e6801580420ff400a819106eb2a2c2688a7909222a3a0c8c5f70c2e1d647d786130cfe45cc5c781150092286c49d40498efe2d0a00ac3fd009223b40108015127501261fe81911522064402483fd092217dc01086170eb2124c2e08a788323184c02485f70042185c3ac8faf22e6045450d81db06d606440cb910b1341012602483fd171d01261fe8021151e00562fb87232592012430b87590e76430429787570dae3ebc1809173041a363493a8015093a127c829409d8246286c04e400982460da48d68009142504ae1ba812b06410ff62fb80210c2e1d647d78c1907fa1cdc1f987170b4e0fcc25047378bee008430b87591f5e1cdc52789ef22322aba39bc5f70a5e30047a943fd8c260d3c010891d1832008404b83fd18024b0c55743fd8bee0ff439145a7822a169a38bc4dd0bee008430b875909263fbc33f83db21e2124453e84d10e6d12868cf8954866b182c185c3350bcd0486299880881cf137425e830b01ce048213dc4a10042246c13d8613069e1c5c48b49a989ce3c1238bc59d0e2e245448e84d11231247626e8f0484f709ec25089168617137425b816f02d6129c0e9813a84f7246c25080210bee137413d8115097a0f6c7f7891c84f717dc30b87591f5e45cc4744009861609ec1b180090a09246e48d84a1a39a12824d0c34f24291d961b58a00894300844d08a070c26286c25083f3147512862fb8a070c26286c3b286150eb2124c7d784a08ecb027451d9027135102760ed8371032e02743b284dd236212f24d4c9a91629286e0ed84e71562442c0c8818f0a5206fc6e0801b0275281e2fb81150246477c5374a0183b6048c26e881f032212f488583ed240647f24d0c9a1162526a62e08b06934317dc01089a91e7e268474a49a99352048c8ee8b2b13f705ec3c7c4a320121e3a4d4c0210bee18543ac849313522c2c2e08b30935338644d0d1c507b6124c8d78517166122e656e8a61258e269233fc5f70c2e1d647d7917325861d5c36b830124ea011430b87590e7614bc8608fef041a1d4407c83c30cfe447a3e5c9fb223229623c6c2131b45169e8b988f4894312844dc8a27223229d2250d16f1f9a1e341088a06802b0124860852f0bee0c048b9820d1b1a49d41e180f909420052201c5330b4e100c2b345a98a6616a43e5485795ce4a7c50d47378b822a7238ac7591f5e1d5c2e78f8887230e4460f41dd86da0772037c06f14010fa60698856866b177c19a4333a2ca0fa2134c2691155042e199810a8d9f03f4939464780c63f8a258cd250e6d102e01d8646861b03241864359834e1c520c3c0dd030d072623881c8866b17941ac914c848f179c1e684b124c9075e5a584d1170104768e280ad82463d444c94021823a02b4010859f048e02b424881d7066910261f39220871317942ef91c316d9075e08e802105a60474010859f015a49bc2488c388043102408e80ad001a1254246802103b220d43534021823a22e400080ad0922184c1a781d7246617ac248859f000214d46ca922508163d4401083890d9e170c0f987af13a51b3e2cf80010d9d22e64d080ac8f830db48754409881202b2208c3d709f10ad62ec8020823b02b445c82b50f821674006859707ce10442f0811d133d1f0605684910f81233e7918f3108990ad60568491056a0cd245cc0ad092230e4056893907ce48842cb85390b3a104411147c1856a075a3a9cf51244118662ce85eb1f150ad60568491012e0ad22c2c4e121e10ad605682b524e210262488938856b0ad445c858d11bd0ad605682b50b1a12444af42b5856a232c46788bb0c32230a15ac001117902b615a858507e6102405690f28b0b10240568ab888130ad42c283f3015a10222c2c5850b2202b4466464385ee07322dbc5db0ea50ad690d80ad856a306405642b5856a02b432192251b2a167400691cd000224a436785b7124e2e6c28686648c8702b432183f3056a24ac15a858d1181190e15a858b812e24a21acc50b06b2190a15ac0ad183202b4000858b0b3a365491289a90d9e16d42db91db2186167492580011b2a489436785a307da003445591cd0b223fac52f82090b22000485987c1056a3a1c27f837320260d9417281af23e5297e26888c49353162c4d484d1239a251a4d4c58b244a08248e68a5f0b2200044d44a5f80f623ca4e2cc05044526c685981808b17162c4d883f3015926c604b858b8b161644465486f8d9a1b5c7c247c1936201ec4d140ad8f823c8405647c19eb202b23bfc4d116f11dae1da83b703a20ec219fc6a30c1a0e6c19f453b8bd6153c29d47538bc2142c52f802480b3015402c81968e4b14d48eb83c722811a8e1cc85bb238d017e1f2805e8613354427f927a82433d440b7405f8a6a0fb4351400180021244000805f0b3a0034184924b082204849198587873a15be50992608823006c1f685870821048602f91cd061215bc0908ab88b0f492c2f5800d0aa217842ed8c308adf1674925860f1b2a489429a903886130c2490d453d8e4a155a184c05f0b3a0f2c2f585351e4a14f2090c5910b0a233208ec12109750006184800100be047428bc3e72389) (ReplayFast.packedGroup 6 0x47441c84ef133520e610180170e6e000480687590926215c24888391329215e08e84ef800213ba08eca0f000240343ac849310ae047441c8a0890af23544bd48398b8203ca39bc0170002080c2f1873702f2260c0008179128d1cde5058001107213be8068759092613bc0794621926a230a101c2030bc6005c52e8abd13fe083c00083471d11080e00b82030c1e400c8814203802e080c31089a116c1080e2f180170406000480687571e961d6439d8faf119623d48ad82ff06ce1cda310c5e312764adc5c242039472080c527811d11bd080e0008a57145e2964806875f0e6617c471d8a42802f008400b85e310ae080c48d891d130d080e2f1801710ae080c52a929f14d6188407942038bc6005c10188e310ae40343ac849323220f6c0bc8a5114fe471447948e38bc6005c42b8c010b92283a42bc9ef10ae40343ac8faf18022abc6d18af68407005c2f18203123640344ea875913061afc4cd42038bc6238c00bc2030bc6239c00b891a91cf276441cc9d5130605e44cb42038406271c4d484dd1072239c4c986bf11f9264e3ac899291cf137441c88e6938f080c2f18857957a2c0c42b8a5c9353080c2f18b9f147a4a7c54b49938c2e4a7c53542039326005e71e80170405268626e88389327178c80687590926264c4d081790922294453c49a1a01a1d647d78add22322a424c9ca39128f4b1c5054935a58e23b248ec1791335246e4c789ff253e268a48bd2c71549241696388f280ff3d4403f48d5a58e2352101c1e70bda0d9c101483982460d0c41c89928527076414948e3971e4b1c54748b984262d9a41cd25b02ae490a407cfd11511202600e824e8f6b17ac8b284a321e20c1c02f4719a2ca128c4e345e3a44a07a22aacf7916dd0d268b4850b069107a68e681e889f317ac2f3840f096d100e5db8b6483d307a48c291a70a7214dc20184f912a6284c86e44f987da267c1f58952880714dc29c85e1230a15ba1f5c17f023d0cf61f5893883d324e419e81e907d70a7c49b433d92721244010859d067a15542f085371e720faa19ec33d0b3a00842f58373126e3cc4316835309f213fc3cf8942867b0cf491043eb88061c6219ed1a70bc617ac2ed90a100a207a42ce921f00420fac201833d1012230a38cc80f12850df620087190f6a357a14dc1e106de0a6a1a0c34706fa0d023f6c8390a221fb20f4d087002907560ea81e890af083c961416b82de05ac0d8813a901f46a43ab8f4b126e24fc49e921d09e920262ce853907d648b23dbc1d30f6e06fc0b342a581260034047827f04a60a923e5c47d16811ba63748db08f6b1c646b782551b1d0a3614691ff242d1dfe60b916e8243167c09042a78c0208e42c182a71a0d0cd625185b706690a2620082888ef716a45a447658c72404a39bc967221225a2391cf0b084a3c3238bcf6f1c891c5678c84211e21159e296856721f6151a31ac5fd0c6a203c3b842ada1f60ab2344c4390ec218522d4c3dd1739128679a85a91db50d466db83510f6a128208dc0f50236433a195cf1906561a22374cd2d063635da356c6ad0aba157c78046ad9d56156c75a467f8cfe35bc2ad8d788d3f44fc3f841e983d21fda33fc55d0d590a1e7388de1050e3a72308ca53174d16a62ca8f3a840b08148b745a79b96361c2ca8dd289430d446a74413a1521e6a19dcf331e4e165476b427ba0ea44b474741259e023ad42af8f08823f128c3c783c909f5039e889877b138d02765ad8a8880c309843234015802a0184487809d00c2005457891ef15c1027600a8af900c302740308015120502768e6809c80c3104c00a809d0eca184c26e890721e2018450c80210c2e1d647d7919f07ca128c08f9165024a00d48ea8611022a489419d8209062a09ea04ec09d002a2b7404e80150826242c8f78aee813b104c00a8021013a039c3ac8493235e0f6c45c84dd21e212f40918906813b22e430984dd013a12842fa890489433fbc1ed90f1120d127e0cf8fd6882700542098adb12122bb409191dd13f5104e00a802115b624240918ae50bea2bb486f90dd099e0f6c9648af681cf185c2fa885714c5005600a849f01e617dc01083011a1204542098613239a039c49f441388260054079849f094225a4010929f11c5128618080210bee342408a86170eb23ebc0ed8ecd0f96008494f8a4c893f0054209809712c5104e00a8413127e127c2fb80210c2e1d647d7801501e645cc08a8413233e256224fc413002a258a209c49f0b4e00542fb80210c2e1d647d78c2508261d9425045a78bee008430b8759093e00547d78c250826184c04e84a1802a05ec5c4449f802a0b4c5c944378d6e35a21bac5330b4a49420c8c59f22f9048634f87bd2542033a022ca7909a22a2a00ac121008a00540c8837504f71d9424888ef09a223aa0c8ca8f153629fc28b88f2824309ec01080450322048424884039246134449a427b804200540228191024217dc30b87591f5e45cc08a861301cd04862fb86170eb23ebc8b981151272133c86f8952808b01140c888ed0042064413d8045002a4b0c10492250c260d3c4d485f70c2e1d7c399893d118604841fec935127a1004491427b832224e4022c04509ba0084309827a8677137413dc34f1e090116022819111e5011600a85f70042185c3ac8faf0c2645cc08a804501cf1ba41a780e6808b))) (q (q (ReplayFast.packedGroup 6 0x30c5cb83730f3e13fc86980ff1a951d16354801517291c760108b948deb18246a446a9946e43a449c430986123f9a2e8c19f0cd908c64b8823117c11396267834a84632b041188bd306e61bd459e87970186179458284e506ee2fc2118cbd30e3a0dac8758be70ba21d145f8823117461aa43b8423197a62e8c1188d2a8e8b2f4c5f98ba28e3b2e8c2f690e712e11bd637a857117451bd64b88be113422e8a36fc8a50df21bc426b468f88f630ba2bac68f224915a64c68567143a41dc50a456793fa287452d45478bfa0c7c6c48fa0859f0b8c1078e3084e714d430391411a52033416b8f751cfd08de88c82e31f3508ce53d82330ed22d3a119c2cf0a822d6c5ab877716a214b45a985a5137e084c2c185470efe08142b387210e5609c4449871d0d5e1bd437e83750ad2194c3318ad1046e08cc881827316120b8c14888ad04dd0b3e3ce876916b62d5c5a785750b462d4c3a28b550be2008436786df0c2e0dcc3ac873b24aa09c418282ce8f3b1da45ad8b57169e15d42d18a2d14f6085c3ce8ad117ca2c2408e8fcf16a91e763ce89be82f300040bc479d94f61da43ce405f8c1e17ac02f830521411f4e01092c28ed317ac2ce90c7124915d64df876914f615d43cecb4f16a614bc1098b5b16ae1e2c92f8b548f17008470d45758ed2183c29a8d95250a15d23b4ca7b107a1da44558d950b3a48945ab805d04121e2c36589c50fe11e2e5688b091d1a38c23b4cb4f0d9e2d543a2c60716222d3239bc4e320b5120e55189a31586100412f421f8442087c01a434983f20d92197c59d0659097e12f832f1b8609746b7432f84ce096c763425f9dd2363c12f8ea2865b3b7479c42b59d760ad4133825f1d410ad66c5825d1ad50a862ce8edd08ae489c241864483e70b5c19781f3064e0ad2149c069011a11ac338417780421b3c307812307e60b4c0bb84cf21be0a820bbc3af0a820a4c60081e509460cb40bb8349142d0a4e07992c705250ebe2e483ae8d9f047400a432186422df2326cbd315e608e44f54227812e0dac875822703b60162310c41706a117fe8bf851e8bf7085c84a45b7824649fa2c6c05507f337041fc41d783ae2ea22c3c6810de6133423887d3002506ce0d981b51c1d0a36171828c8b0b170c44e45499fea0c52298ceab08e23ac2118c4ff04610e7626e8587073a0f9425a45059fb2436428f44f996d61414930440f8b3a165c40f924b081d12b63078d95244a1c9402e9004890f17ec72787731c75116e25190f1186a0f9441184f887b312b47de85508643084c1088a0883cb07944c2821114190c4e514840114450a4e0798217131508d66c0845a846317fc31b41d581920f620b5c34f02d50476010811c839b12142438644827300cc72b411d853e150408e853d05ee07540e6411d8a8204742f6881b0a79047614f854905ee0024149820906e604745cb85f1201a1b7c3cf87590eae11d42498faf0dae45bc4f980f315c20c0490c83131f463d4c2a69275064208d4118804701ea14c42d7874510ca193208ec54905ee0a7c14980090a820dbc0c881e100b204e404d811c8a93150429ec2250011117e1ed8548867b14b47c44279915209e443f4335930a1722185d0fd15021c8214fc021053e01ac10485c8853f0a7c47e88ed11e617b403582091f4623dc19a88f0853f17c40358209004240347a987590a5e124c7d780f3121e153418983db022a24fc86e895880d70c2c2f1895f0616178c29e80011276255414f896912da40343ab8f4b00d624ec4aa84a30bda1e747278967060e3c942b7430b867a14f42c2839310721834000830b07ea471c4ac86cf0c2e168c297845f1f610cf629e833d0b0b14f418280010c4216342db85850d9f25641fa8fee8b0b002c0008585000225dc4b7900d0c1e1d643b481128b6f14f4000929f07b60f7460c88db11ba345c46b458d800223f447988f1201a128c3ac84930b1a002c2a288f70a56183c089458d87b60f748bc88ea8b0b3e047f7430b8bda128c2db830a8a7b002400a4523860a044a277c3dd1689102e20a83830c8a14941dc42a78a5a0a9a1eac5830a450e3660a861c820b04145f5436d80ca1b3a101c5a10a79005e217840a8013002410180170b3e0bdc8ac88f905260e343fb86ca802f080c00b80968543245c4f141d5a2b21b2c2dc81d50d4e125c4234279870609e43538db30f961e2a101c203002e20e2101c5e312be005e00b800883bb12445ad4017870634943f6838306ce079c1dc4009804200242f18203002e2f7c96389f6802f0a8400b916703c222a473986a706b60772150c0170ae2080c4a141dd86da0774864883508f64ad2101c01704060bdc2cf81d90d4e0dcc80586de8407005c00482030ae20a82101c2030bc6257a101c203002d0a8696388c2840745640f386a7092e047624788348013047455a811d0bc62af44d1858d002e03cc55e81e7040629ac7f783db07ba2a5c54491790b0a2fe42f284a50011080e1a383d4823b008400b811d201a1d7c1b6859f05ee03cc80582a0823b005c2b885e31521005e00b8203023a13bc000929f258e263a277c11d156a047400b820309de268408e88fc89df2a5c000929f1479047610180170e6e047442b84ef16c1215e2778839920a2322277c00102f240343ac8493258e12444c085c11315047639b80170406) (ReplayFast.packedGroup 6 0x10c01b813d1d863964725813f1ad200f406c80790cbe1a6c430877e8203014c7548043006e42346f080b9006e010c8468de107f6010475785990206388c26381010a62149472c81512546392a0a8ca9510c1040e0208eaf00a63aa420f8043027e35a445686590de6229475888790b61040602180411d5e014c754841f098e41fc37c8f710de2216426b8e4b00d6040c3d340c783723a9a029c0411d5e010c2cc8037250a3aac034889f1bc2021c0298ead08d6031c0a88d69115a034c32386590cbe130c263869b1d62388c23d8525037e396438b88611c960244067838f0562174475340c7a50a3aac0208eaf084e03ea029d2851d5601047578f511ad2109c7a88d690086227c6f092851d5622b432f869b0de201047578043250e134c71184c3020204f4758829d1c96218472c40418082014c06390231d51031e0638de1017201040298f6a818f00dc021908c8083014c02180411d5212cc35940418b32149c72c85211d6205646b480d91d56108c01e807900821962029c4e70b31010e64a80431bc200dc02980c681f73d446b4404381f6392c0c481831cb211646b480431d5208fc75784b3088e0b7a11fc09101a600dc9428eab084e22b432d865f1f921a6c0e38889033e3ac4753847b108a122c0a1ce9d07d23a7a07dc1831cb211646b480431d52218434c8ffb0d0a22b420e80fb014a3aba07dc599096614849328eb102860f1c7118eab01f6004a0c1c5990306392c11f81a30a4a149c7588eaf098a15d4341445980863aa40a8c03702b2112409f81510e950b7e87583ee8087010c06980d505be35a2021c59900863abc22c8e2302b235a42938e591a1a1a643cfcffb0e73198475944598f3e010e0218e2308b21ce42d8ce4b085a22b432f869b10c204f472c44598086388c0c18e5908c23ab409f8d690b623ac4202c4f308b1010e02184c71d5610142cc47db83b63962202c4611d5a04b62488f6a8087166409686f900863aac2308f231d5904b67b8869b10b2343472581831cb1010e1df841f00863254452840511263ac405784731d5a149475a8e591c12170c74f8285025a3a723e9cb250b062c8a3cfc1431d5d1e7623d800d00ca00dc06c819d0cc21964346866d0562033c0dd91271c95027e6b4807d115a1ebc3e4809f1bc104be24480ce80231bcc3408405002204ba2ccc59901fd1dfe8468de08eef0c0443791728e971d2c0b64739827e35a22ccc7391d5216647568037024642343b4c4611bc1166601b84770932166439c84cf21e2116239cc0370fb61da422484b31d6600847af87390b861ebc09188d08ed300dc3ed84b3093211f439cceb31ebe15e435680210461191e21383368b43109c2638337a06622b2170d2851d550b7e0a88e58852f26f4725423f827a388a0e2c2972185042e7ea926a81cb0534711403781e203940758e9f1bc235a401b88b7150900de0758d69006e0714942810a838b35a4755813388523aca085cea901a310bc75940a588623aca01bc0a501d600dc46780f101d61ebc0788e9f01ca37840758d690cb63f2401b80a501a20fa474e40ef853a392a068c0bb1ff23cc46a290f11d52451c2d090e4806f03946f08ead006e3aac068843d02e100de0528eaf0cb21bcc01b8eb501d635a403180e51bc2021c0778e5901e23a7c23588932506061c26185591d4e419c75840d181d635a40788e9f116e125c4e140a5806e3ad40758d6901de39640728de101e23a7c084810b1bf602940998ead01a23ac46a0817188c23aa2099c0f11d3e03946f080ef1cb203ac6b480371d6a04240858dfb03520292068c0ef1cb200dc75a810901a203ac6b4865f0d361964031823f038a03c474f80eb1ad203946f082e105be1ce2085c65b1f92371c6f183e91ce20a048628e9c821306840cf8eb102e23a9a052ceab0cbe1a6c01b8eb501d635a403180ef1cb203946f080f11d3e0344052853102e240dc75340a58cb2021c0c38ea702e23ac4020c5870286388a01bc0eb1ad203946f0803701a20294020919d00f20104755847302663ac40788e9f057203ac6b4806301ca378404380ef1cb2034432c81090cda066c725404180823abc0528ea901ca3784221810a826703bc72c81a101ca37840758d6908ea03c474f80a51d52018c7018ffb21563aca085cf6b01731184756404181a203c407580e51bc203bc72c80a51d5235a401b842d03d6010432d8fc91d3e02e41f480991d3a0a0486141098cb63f2432c80f11d3e03ac6b4806301ca378404380ef1cb204240c38ea707d20d6c74e410988e611bc75591bf1d59010632d8fc900823a7a052c0f11d3e0ae40758d6900c603946f08037010e03bc72c80d1192a4a1475584730c8e3abc21381eb0cb2196c0c3866d1f923a9c0d0819b033a3ac47258e23014a01060208e70814b03ac077816f021203ac07780b701660294085833702660f340fd8f6d16ea13c49174647a50a3aac23980f11d3e0ae40758d6901ca378401b808701a21da445b86468ed303bc72c81a1033e066c0ce8eb11d4e392c711852122160e4c0aa4745988218b2146ce651a0d09c61b5830502f6030c1b1837304e20a3238ed19b1a0d03fe07f8281012e24e2354c001253d03fe07f8a37127243a45ca8b8312724adc08e8adb171e178c10487d3151d03fe49c86a90e3a2e545c187451852)) (q (ReplayFast.packedGroup 6 0x3aac2308de1004e025625e84451065003e0098ead011a010c75780711d4e067c162803d1ad2003c3b48027883a1ada007c0131d5a02340218eaf00e23a9c0cf82c5007a35a402083db001e035406e8de11d3e012c6dd8eb3012a1bbc37980271d5611147ae8e710aae12f43c8409580263ab41e080411bf60f7c2a190831ce1003e0098ead011a067c162803d1ad201046fd86710cde42dc33e86530d2a11846f0804b24b60a04083911f1d3e003c07181cb1d3900f6031842d01b23f0401e40718086070c020816f00e23aa475880131d5a025475a857d0ed1026607b8e4a812b01c475881c1006e11ec3f380431d3a0afc0098ead0b2a01047578ea91d6610ac04a8eab088a12f45a34095804e156c37d407181f6010c7578071084e0b82038c0d9008237ec01c8eb1038200dc23d87e703d6196c7e480711bc2026414381a71d6501c632c86b1038200dc23d87e71d3a004c0478f910be61a3c1409199056209da028c2ed030e1b0a021ceb1008600dc4144043888e004c75680431d5611ac034808d006e3aa423d844b1ad23acc06c8dd10cc200343568659021219b415880cf037e1e747114043806e121429090248027004c72c8051035201c2009c0411bf602ac754804700a200dc64a80431bc211dc43686a51d56107422580691ad23acc00982b101423ad470886ad004e11cc3d08dd1014e0252050c4770b7e1db405040959ad21bdc37e86710cc6036c03e8e9f21061efa009c05108ee1a9420e886d1d5602ac7548095008237ec01b82831076412475885311c96388c26680f70206004a021c0510156010c0af80950285010e0438051008237ec0a48e2301ea087475881ab10760ac40968eab0a6213347f280d3008504b60d480508253004c26681038d161bf483f40ab80a2060c23b844702e1014602080511bc204b402580ab02063aa422081a4815704a47588eaf1d56130c29880411bf602ac72580f706b104b60948eb100a23784757844f192a35a409680db01b23a7c72c8f2321063aac2138135031a423a09ac4c3113e01ac36f8ea8825349e47548103808237ec0558e4b01ee3abc88f86790d1a040c72c8173014e068c4388e23028a35a2081c0411bf602ac72580f7223e19f40a840ab8206010486f803700a237840558005202e01ac4a0811b86d238ba055c0511bc2101475884771d5e061472c8457077a0f241e78ea91d56107c26180aa8207101475884771d5e47247be845d1d523aac1de841f0cb901460818e5900a23ac408d84051c95046e0818e59008237ec07b819b02a219f434b813c82073abc04a811b1ad204a47558427115a040c08d844f035e3ac42798f648253113c08d81af1d6235a41e782750311046e09a804102b23aac75781451c46107c7598eab077e01046fd8069007e021c01b80f5098e04a475881b50ca2474412280af0d5a433c08d906916de1a0c34583031d3a1a7438981f107be19ac26a41299c4a3dcc4524051889e06bc0208eaf01aa06840e380510d323aa437b88a5025106be6b480d3025b04b475641ad808237ec0d881b7052e3962096c0411bf635a401c803708ee04b424c841d00f219643798f311d5e3aa44528f231d5504b623b8d6923b63abc0208dfb00723aa421680790cb21bcc452812d1d55069e07d88ad0e92196437981a71d3e170c75a8f311d5a06b4755843d078e11e49078f5a835b0f1412041a785020174142901d1d3906961e48d0b1ef9062604a88ad0436040e0818e4a830710fc7b5417180e21a9472c4103808237ec07b8102828701046fd8e4b1ad2034c07b8ea90b263abc0d4919d115a040e32c865b0d1a3f240b98037034e06947588ea70902205c3eb81428203388c05181c302e2388c020928502d23aac4208318818f00dc1518ee306f1028e0ce80411bf6035408540719d5611dc01b8c9500e2031c6b4844b1082126475881031bc2012c05190e70551031e0388eab01b2040432c865f0de61a6c06340a1985a0282063c03703063aa475980271d6a170c084813f1d3e299c08380c683070f2410d87f51d61040606c80411bf600e4755813300f101c60208dfb1c9603dc0cd869703863aac0388d6901b2392c0cd81c680e3392c23b8041006e112c42084991d6204046f0804b00e2028209ec0411bf603dc757813d223e35a40acc0511d5105460208dfb01ee066c3488172827f0b3416c8e9f020e3a9a028c3c900a2112422a413d808237ec06c88890b263ac4754888d1d56109c4de4129826a3aaa083c0dd206d040e23b8095008237ec01b803f0206396429381af158e0ac408380a7035a3a9c16887d71d3a3a7c14280991d5e19a437b88a50251041e757808708ee025408380d71d3e07b43eb8eb51d4e18c40e481299e623aa2083c4c308e201a468c4103810e11c403480411bf600dc0d080d51fae071c158869914ce1a140db8e23099a433a080c0411bf603dc0d381011d5e149c72c869710c104060208dfb01ee11c4261835881df229491e911e81cb130c26680e51d5d014e0df81b51c46343472c404382be35a2020c0ef1d5611e40808f7501de3aac029804100860f4425a8128820312442cc403d807a07aa077c0531d5201047578043083e040425a81070206388c26392870e1a1bcc34085871126216475880ef1d59040e0808053008243c47548eaf083e) (ReplayFast.packedGroup 6 0xd8a023c1930ae637fa021c0d501ae3982020c0211fdd00fe1c9830505c900f629a855121621eea01cc94f080224c201bc2e306ee465a018c25303fe00c401b8dd304c23a6a01bc26704c6358a018ceed1b2e099474140278062005e77f812480273db42a9400f801e00f4754400f802210740208dfb006235a401c800f1cb2004c7568c9507823acc00b8e71006e196c456807d013e37843d78055004d00de0208dfb006235a40098ead07823acc00b8e71001e396401b8fcb08c2378480b81850132447a008c011007e3dd400f803d1d52004c7568c9508c20fe46f0403f88f2004201ed285002100c67a88ea900263ab400884450d6e1da2008c00f1cb200440a2800f1cb235a40188eab084e00f47574031808237ec01c803f0062004c7568eab078a01a40078e59011a325419b88930c9e378437e8fcb030a198c725807d1f3a03dc06d864b022e3a7c105876d1ce201546dd403f8062003c72c801100263ab47558037028a35a40a48eaf0c8e109c6f088930df21bc426a901700d500c60078e591d560104018803f1d5e130c75880431eca437c49c40439d5600fc75784c31d62003c2928e58807f003c72c803d82920042018c00f1cb200440a48eab001e396400881b1002600c48b8910b09f63abc2618eb1001e3d9472c4031801e396400881b100623aac75784c31d6200f46b48427007e36440218de1011e3f4c1cc86548087003c72c80110362004c7568eab078a11ac01b88ad08f63f4c32c88170c7a1bb48cc8450807f3aac75784c31d62003c72c801103623d947e98dbf0d46195201ec00f0fb500c60078e59028a00460208dfb1c4603d40098ead1d5611ac0078e59192a00c475484611bc200448ce81291d6206d42928fd3231e163473892211d661f242a1802113f900460208dfb01ea004c756846b001e396402580e102be392c75781a3083e131c88f80110cf100c67118eab001e396401b80311bc200f46b4844900863ac40d5803e80871494771403f801e396401e8d6902be3abc26380411bf6004c75690cf0d161bf40538892807b004c756803d0b423aba01ec0131d5a003c72c84470a4e031c09983368063388c0098ead1d5611ac0078e59008237ec64a889f1f22061472581a300623a7c7a88d690072036c01e8eaf088e1a9423e90e90af23acc8e6806e807b109c263807900221962018c89f00ae009e6dd876c801f003c0d080131d5a01046fd80311d52011c01f8027007a107422584431ad23aac06c80791ff60a4a01ec03f00623aa40098ead001e11b40d0808d00863784029803d1ad2018c3cf867080a7036421b404380623aa400980b8807b009c0098ead0d6e37840a68100804f3abc0188ea9008237ec00780431c9600f40298071004e08ca01ec0131d5a02340188ea9001e11b40d0803f007a35a41e0841d088a19747554071992a130c8858eab08f241b420c83d11e49010e07b911f0f8a222a01fc00f006e010c01f8d6900e202545348eaa812b03940074071888a112c75584c31d5d00fe05482b1008237ec0188ea9008e004c756800f08da00fc04a841d00f2196405080711d55028620e80411bf600dc22184791d5e3acc712800d1c4606b4067409580623aa4068803100e60ac40208ea9001e070c01b80951d5611e4836802d019e06b40b24095808237ec02380a900f219640098ead08da0fec038cdd10b0e388c0388e9f0b861ab47594043815200c475480431ad202540688232812b01046fd80311d52011c0098ead001e11b420e80790cb2197c37986f120fe3aac22184d31d5d010e0098ead00623aa41e0800f00861074222844b1d56197475740438086388c0388e9f056200c475480411bf6028407b8e4b012206dc39f8eab0466107c04a40a18086388c0388e9f01423a7415f82aa8143010c71180711d3e0ac40188ea9001e01046fd80930b863ad41628ea7037a1cfc75580ef012b05347574071806e0adc15982b91d4e3a7475a809320b1010e0188ea9008237ec007926b007e35a40518de10d6e01046fd80f500263ab4236841d088a04a4755403f9ee2197c05480310e723aa2018c0311ea235a4759842905c100c600781a1008237ec07d803903d63ff408c400f80263ab4758800f08d63aac018888d1d5100c6758804300263ab4007846b1d5611bc75a803f008237ec0188d69007207ac32f869b015e11a401b84611bc226f40478e4b037604fc06740319d62010c0098ead001e11ac755803f008211148388053037e41d483686230062472c7598b49000204ea029c041038605a201fceaf083a41c40138ea8801f010c757800f014a35a401f8f511d5100fe0218eaf001e009e2158eb2801f003c75a80711d4e067c75880131d5a02340208dfb006e009c6b4803901b207ac050865f057a1a6c0298b6e804f003c75a80711d4e010c75881c3008200dc0138095007e0af45b781bf02d102560218eb100d23aac020888d0129009e06e8026807f003c75a80711d4e067c0098ead011a19b434a8107004f170c74f400f80e23a9c0cf80131d5a02340208dfb058a003c75480271bc200fc06a80ab01f6028603180a08157003c75480431d5e3ac44468eab014f109475940a19f8207aa013c00f1d5232547c890e7113d003e0388ea7058a067c0218eaf00263ab4046804107b600f46b4800f00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x257c43585ef0081041607f84cf240e03fc26781070806433409184a5094e12f41ed806107ea01040828109976602f2083c0ff0a2e47145e383f507b601045e141058bc6087c04b41038946437442984fa820324ec1fe893d12060a9c46c40fb85e216ec2e340f7860249641bb91f104aa151a07ac0f3004245ba077c0210c2d039e296878d0426160c8bb40e5814245ba071c58305c6084438e40e1851a485a030d18301fd00ee01d806080ff058c03f40d98bda1c6206ac3710241034e301812a815b02b42db40d1869a13a41a14047918203241b580d1138641846fe81db008d0326460899501a608244e580210191034e4e489cb0042178c5ad80bd139a14bc2f88f531fde451c2f690e7064103262e480c881a3270400d89c2819302f48e688c0818f000480640bd968624ac1f98b60808f011c0bd8175200d02e692680fe815f2eac57d40ab8b4a03ca052c0ff014a0b4c47940a9871a03fa053c3910a31029604b88f281430824035409f87ba163c1098d010f19010e82d859d1b2a1eec21f83c7008501b682d805d89c603fa021c27323f500de7d7878c803721ec00d91690f09009666d842319a5006e28580250bba0f5c27a401187aa43ec8fb400589220cbc008859d013e13d4285859d0bd6001400f924b1cf23bec7dd40058bd63bec00d8011065e167404f84f500ba148424b80370a123dd427d910b239a0014491835124ca059a01bc6730ea500168e680050022167404f8dbf065e13d42868665056214842848f7500ba13ec88584ff0bd618b400d84b7096a30d41b3835506ae0d4c0bf81151ea22fec4cf80351c8a4a5c2a985e703ea0d3c10485ef20b601b42e385a3006e245449988eb17ca240201bc0a1014a010c48f88e1006e2432052c8bf11762f9445e404384be1ecc3cd82b50b120ffc021849e8143120c18a86d312e6234c48989510e6615b2036c00505ba170c03680a112e6234c489828912a102860508921123e14cc2d280a511d222fc47f8589254902964bf83130b120cea050d1f1121e243445e8ec10b121694243833b0942169c3238df080db245449991f1120101762f58efb0b3a004404f805d244a07e4888405d8b3a004404f91cd00ba0cb427a84ff00da182411888d112ea24c44bc894f0b12121a036c59d0022027c6df832d09ea148422d806d239a01744a0406d802216747ca8ec90a4201b204fc4a3079501768e685e30022167402e85510a6e17846ca809f1e7213d424884970a4219cc310892280bb178c02e809f0bd6124490f80a4813f00442518aeb002212442f1901f0946459410480210bd6167431683db023e153c1b3835502fe00542f380e70bde185c8cf87590ebe04547d786ff062a23ac47b843311dd0266015801922f6088a01ec5a506ea1dcc773402d8b3a176c91a40118022473426e8936802f43d42a940118022006c29440118022005c2ce802d200e143c3de87850b8d00b601681c10036004435380d0805b17ac00881c121ce006c3538511037e02dc919802d002e167424885c703aa14841018d95044219cc0b6834f0f6e0e7408287a6805b004400d803d200e00b40e086a6807b144404f402d8022005c2ce9007019600b40ea80c70b8d00b62ce85eb244a365482d860716ee463401e82210e4a136c19390a080230044203802d0b3a00442a58505200e07542e34011802216742f590c712b500b604c8491005a006c2ce85eb0b8e02bc8034099805a40a40dd904303aa0a6c008852120b6256a016c0170a2202ac20585bb0cc900462f18017002213fc2ce8099005a410c80380c9019607040df84910a4219cc05081d5014e171a050c4910bc63eec010801b1b2a12b402e8d2907e2483c2e1832b08262c3c4e684d113c100b62ce807904d2143c28880ab092e00b204cc017002a02642ce85e300f2005c82185050b8e401c2f981bb069100b63fb8383019e343c5554017a2da124406080bd0a3e02a41348019005600b489e8223002d00b605480a10b3a00b42e340a1818202f428f80a9005602cc00c80a10c7a33dc11140a9818202f428f809f840e46e2008c011017a030428f809f0a4246e204fc01101520d8400880a9005b16742f5862d0532027a00bc0bf0056093401680c11eea02cc00c80830bc622bc43b87df06fa213a008c5a30152029c05c80c7091e125c068902b091e124428f8269013208c483a834f002e0042068c5eb211e0da47ec40c78b3a17ac4288521211e401c87182991fb102e605485eb0b3a0bcc248801b07c602be29081bf21320cc2053c4910bc616742f58707015e3f642f1859d0916473405340af85e6178c7ae801b0b3a17ac1f1852121323dba055c50f0a220ec2054c5a30f45026628886a30cc9006e29385250b3a17ac24880990152006c14a90c70f29006e2ce85eb21d602a41d6801b1d96171c14c91228153074c0ed859d0922026400d85eb1df6029e03c89b10691029677d82228037167400d84e921c5028e2fc919681431fdc04fc5e31109006e2ce85250a4e124400d80998eaa01b6196806c803716740ed809903a6124427c8181003639e204cc5e301321494208409983b6256a04ac6ad16fd01f67748ec71c7e39ac78a8d731b8501e60fb8e1680e328144c8897d042e26aa02bca1713fe29741078abc80ab488c1b240538ad23212025c6290bb2) (ReplayFast.packedGroup 6 0x6c49c4089a2da17741db83b501da022404682f30542028432284fd0b722b1a050c51310050236044801b0c161834050800f0c0a02bc00d860d0c1604740454089876a0edc8b6863b0111022e5ed89ef04722bda044c08909fe19148b685b90ed50226305860d0142003c302864d076e182c30680a10116278c0078239023a2bdc2ce808881171814306860b0462047430590eb17b50226007860b0bb6154404581cd012a18e4044408b9ec6146c044cf070abe3bf2043cbed00362f72042c227190d002e2c18f4c8013021c096875910ca0214043808900120e7c00a80210926022c1ed800b0a8a1e84295860f0a462202045c08d15d6022a046c08709462202045c88f010f02140448021010e4302042c0851142001444740858112008404280878e7a1d6c0944085811200241cf8015018e1e84307808d011602142cd852b10fa0c14089885e810b0224004839f002a183c010808d010e022c2f58535244a09241828085046a3b640e28dee810b167429a80171b2a48942f5808900120e7c00a860f00420214046808b060a0f342558f3903ee3b62063c08d011614cc2cd40098112047c0048021018e04d4772881c818f022401080ef023e048408e8125018e04bc45a40ef801202240908133023a20742fb811f01dd04ce08f81210112031c09a8133102a04be3f1812e826b022408f80c700020024090813d114d04ce1048213042e022408f80c702421f8413c87ac8013047c0448085027604cc004811f026a221a09dc0090f8d04d604485f1027504be6a387a08013047c04480090002031c09f88150fc2226c002812f0426049445a40098112002400287cd028617dc2f881348287047c09dc0ef011100260448121023a002408f80bd103a17dc09d85910fa104fe0448001023e048409ec7e3008246cc3d0412f8112047c000813b0bea21ca004c11f0112002409780c70f9a006c3f0412f80120484044811d025e1f4209dc617011104be044813b0bc500260908089025e0c5c08e8009027a04ee010813a827b02240908009044a15c442f412f825e04840448009026a000409d8341044904ee04680870bd612542ce8f8b202e0cbc6f74135823e04840448085023a208440e813391562afc3d0412f8112047c010900c823f04843ac9087025e1aec043808b026615c409a880b0fe6047c14741358e761aec043808b21821fec69c8d13051d04ce39d885f2182022408e92b70f4904be044812f0266047443e4133811a021c88188b3044a04e479c8c27103504be0048088824304bc099882b02422002099c2090bc60222097c089105a0084092882b239a1e22096c089004204a6020861a824b45bc87690c08243084c3dc411f841e1f42044c11f011204847d68786824302243c181210f1204943c0877d0602021c04582e3041e0a2a092c3691c5e047e3d480898112047c09486b90e5a00140924129811204a43fe811f024220bc04380051146468c3ee412981123064434411f912a022608f90e9024212442748089100220143f28087000a202c82d87a10a5a160414887b0811313a41b58129000a022404383ef0fd6217c41b8855042e0f740bd8e491b42375a094c129000a04b4605887c825b15046058087011634e435e871f107e29443e34129a40e1fba090c121025204ae27490d082531ea4095812902420dbc1c0837f10361764192412b8ffa22c4408812102560014451412b810e022c68f4129902204840f086a70242308416e808701161ff43ee820f05160bfc3cb888280bb01748684125914643044584121912a1e6408fd0e9012d046605281190d52047208cc0150d52029208bc385070d0426116800e820f40841574105836a04ba072c4850e8d036625a80fe814320c468283b480b717cc1dc40498012001411240458c1a0da4895839322423cbc0dd85550c810106082805b008212440224041820a016c30980d9014217c4084810500b612440248041258e451a06cc4910c210286084805b020a028400d8b9f152e4b1c4ec40a18142016e08283f300b5028608284910d81016e050805b004203642fa86170eb2124c072895881b3028447792c71189028602d894500b613443ca892712aa103c49b405b80b6028449784d11299028602d80d90a5e041c050878a820f041400d84cf0042184c0eb90df21e204541ed85cb1c72010206cc05b020a006c06c8005017a13445dd40d9899e016c06c90df022a128c0108107002a031c3ac87571f5e1cec7a58309022e1ed408f4117822e02f42688bb8822f178c104831511ed041e082805b01b217b401081e71c7a13fc1b3908f214d036608280050091016e082801b099e008408385f5022e17b48b290df094643c408a805b07b60f841f3806b07d621ac2ed80d90232010408fc8f500d60824961890b1cce031a08cc06b0412008407985c912d103664b6829f008203640058bee822f041408b80051275045e082801b022d041e082801b099e041c0848b79022f01ac49f8943041214bc3c54109800a0412083c5ed22ca437c25190f100b60f6c1f083e700d60fac01a886b03f617bc4a4829f008203640058bbc820b04144a9810501fe133c010916521be43c408a83db020e100c052862515a6172c08485e308b608242f78548820f03fc87883db0946437c8b285ed07c20f9c4b1806b07d6)) (q (ReplayFast.packedGroup 6 0x18ac02580a9016e15045ad8051146603bc56b8301101e012c2f48b730a5e201c5a583db04663fcc24d84b5099e136c1a5892881df3eb40254051808e02dc19080ed0096162c07784db20b6011c2a08b5b009608cc0628ec90246182402840ef81da28ac4918031167e0b8c7188271159d03b6315804b1c5e012c868862b2382133c05e812701090356315804b0b0602a205bc62b1c5e012a054d1c101790216025892309b624a2025c04b0152008405b80bd0d9e04a43ac8493010a03d40798209235e046c1f9806a810b012c05b8085017903260208126816f0014054c0a9017a473449440a9983a012a042d2c70191012e5ae8a87015228c449880b7017a085c04b817b01aa1dec1f780ed010a012a076d0c703b62f1206ac5ed09ca302a05bd1cd126102a62cf893106e23ed45a4409b9e42005a02cc0ff01da02a4094875901de1a8c1cd80b724ba00141b880d521ce064400181df019e016404d869281df0004002801b151a2e1435f8a3481db006c49b40b781fe006c3028b8b0c1a02a6021801481130e0c6d98d2503c62ebc1c180a906ce0222054c3831a4a078c0ec81e71b6602a42ef8bad07161f2c06740a9870634941b391e90c820c34082404380861f04054407b91e201ec48340a9802e010e29e859f05ee1b2c07d838309624784077884a805b010c87c8f2124760d34016861e811b19fc0464043800a3c840219093000a02a2021cfad00863c8400b859d0b8e001428380b7081e03fa05bcf21002e16742e3847d000a42442de403f85a6003a01ac03516f60b4c4a54035807e2ee45228a9f042e03b44ef803504662ed48c380b6806b00d459289df05c62a7c01a8b2509d63eb48dc8ae91c622f02076ca9f007e2ee40ac8230806b00d404ad0d109d2017201aca9f006a2ee404a8231006a2ee408e81290eb2124c000916f177902de04f8ae8812b084c4ef403f929600de0028096806b00145da403181fe26cc0028b150062084c537403180622c6c01b8ac902521d642498005162a00d458b857f21f900de0188b1b000a2c5401a8b17117229ba018c03109222c1a018c005162a26cc01a803f230e2c5c564823914de084c3008583050214b4412803101da00dc58e80750d561b64397826b1f32494415c837b0b56048201fc005162a2884537803f163600d458b89b31a0e1cac36a9119230e2b2201fcb15144200d458b8c1b136500d601f8b1b01fe001458a8a6f1632005401081290eb2124c01a916e807f274407f4035842626ca018c52d0b12180401b86d90e5e3e648f29250804700144644017800a004e07f800f801e10248af840f001f008c007859d000a17ac9258e8b0166005c251809521ba0fb41f5899f002600d200bc0230b3a001474580eb0b8e16cc2d18017001e17ac01f91a70bc6178401889ea807f167403c8023000a3a2c07580b7001e005c84385eb216607e4078854f0a76091c01f816a81e3167401190b3000a3a2c05985510bc2406c4cf4023801e001401185c301e2190431f81c105961a3c8b28518812b492c5098539234e2dd42a840179032003e843860d002a176c2ce8553002e182c302860d069e1f54326800e802f176c2cb860b0b3a492c20b8553002e154430290870c1a0054118916507d600d40fa834f1e721d9404a415f86d605ec0ca874282b34b1c4ef4129800204a20a8c22500d5014648a8933125a240407b8f770992095a004c00900a105360049068805f0024017403b801200ea0a4c0091fad05160048242828700241b6413f80123f6a09ec009245504ee0048674826b00247f24133801219da097c0091f85048600482ea823f0d9c0fc835c82370f7453c4119a1aa2aa2022c0451f72046c89e8584808b3ee408d862f008a150408c8581023e29cc506822503ca04bc4cc411f8c5e011408c858102423ee408d81e5023e1cac36a8133136e289488c8fad159904ce08d81e50c5e011408c8581024215041128e81083a09ec74b840113b60b8c51f411982422aa408c8fb9023615045978a4b042e08944f3812f85c63a0208cc62f008a0464090c6051f2a048410391b482430494090412d842e45dc6d14125881a46d2090c3970c5e011408c811b03ca150411281b31f72107413d8e551d023a5c74883a1165e100458f411fa2de2f445268d0713d104662c7858113cd044e30291b50b6630ca063c4db21a101160508045018e2d6c9228491179103be6d991e0818f031c5ae91b909c62cfa063c005018e00147cf8bc8818f18145e44045808a03bc30c80c712a503be0638953004208a408e89e515de3b9455383010eb23ebc8ad86431491031e00281dc815f00144aa40a7954e00145524045808a029c5ad800516b1029e0578015072618340028f2b091a029a057c0150c1a0e4c05886a31e560e4405783a7178502be05880af141a0cfc08c40af80020cd2022c0af09220112057cb5b000a0116022801481432f2c050849116bd02864f680a117b216440578bcf25322ab2057d1cd12b9028605084e31719028682d80af01422bd2057c9ed015e2f3c5ea8aad006e1cbc06340ed8472162401b821304d9031e4068bb0815f2f544f6841d0b3a3eb47788af517620f6414440a1a30e2f2a046cd771b8615946e94089a2da174c04483b9011a428c322408d8a2614541d840898112054c0b090df03b2) (ReplayFast.packedGroup 6 0x3d2202ecf21008b011400a405b81ba04ba022c53d007f000c40d403d800a01ba01bc037005a011401e8b2d007a01144db8031007e00f40228acd006e016c271925714e6416c24d8257165d0116022805d006d011601b80d100b500fe01b8e41007a00dc8c38b2a807b00f401f80a6807b00f401b803f14ca461c040403d80da00dc02280a1010a00f401f80f2810b021401f8aa8810b00dc4e88081807e029201ec583007901b64cc803f810201b401b803f008a02840f2804f17ca38c492c8f7701ba068423a82b900ca0522036c0371f5a016c01b803f008a2bb456c92570bca0dac6fe848f0bfd013e18083770da100fe01b802d00b602a45e1403780b601b401b80a100b200fc169809917fe2f0a01bc03700da0054036805b025200043ac875709261cec7a58085009e0a04057916f02f20dac1829109151a05dc08c40af809e0a0402d8097000a02a61f98b84809f02040368a47000a013c5244085810a0266001806d00b601041a5408580b647345e640818006439c02d407788a2119a027c1290eb2124c000854103ca45bc02780f4806f01dc3e0803700b501de0018efb0a7a01b602d8b8b07e62f22031c3770d9a3ebc7a586e52416375202dc953000a255447888c700b6256c4a984e920b6255c4a9918701ce241a02dc93712a6016c14f812900021d64035820911e23ebc24991f5061e04542e6845f24fd016e057895280a7000c77d405182520052027ca4d02f22f32025c059002a0e4c79591c70c1a0e442dc806b009614640018efb0e99012e058833e80771b8438881330276019c18e402581ba00260d0812e8007038401d8003001200940b1814b19ca315c4248ce88077002401280510bd6012c2e9800302ba058c294822d007617542f485ed088a15ec1188b8f0b06274a001c009004a189c31480510bd6089402790ad02ae000c083814b01be45540ae822d0096174c2ec85f3068a016a028c04b0012112c028804b004a00240a587671025014602584450011012e00486b7001200940ab804b007618a42f485ed032e2502025c02502ba002201dc0250012057401d84890bda0164001862900a202640258d7c80a300ec028811500a6016c01280090102052c24485d30bb217cc1a2822d05ae033c0dd91a100d5016e0048081004a052c0b180030c5217a4558916d00b5014e010804700a60094004816319c9014e26889ce80a3009400486290c4e055c0108744807701b4012800902c614a2012c0251982000c65780090bda274c95c825d02123212012c5eb0bd217b4248804719820fbc65b80210b5100262f68051001200ec012400980120214012c009008e17ac2f485ed0fb2301c02085a8801300240298c0c8013002401d802500a641c466740538012148443a40258bda17ac2f480470b520164004803b004a12142eb8f6b0a422aca01dc0470bd617b41f783a9001217a429084ec8067159411840098bd617b40548053008e002401983ef075100962f585ed07de009402340338012014c02380a9250a009605e80b68013014c2f585ed07de034c02980d5015200242f685eb008e10bc21180030c4e00942e38cdb228e096c1308c9f240a323a012c003196500262f485ed09da0094004846d1e463332004c16118ee00942478497000632c4031803319aa334c00682670012331416c80cf0372319c03b815b187900ce0d080031962036c2f582b9007600cc6434025804a011a06ac053015233a402385eb0bda10bc06a40e18006189c2e340d380a602a42f585ed01a503561f78cd081a70fbc023885b196d02a660780d317ee02a44248c0c8153303c0698bf7035602a420e8443088e302460384cd08e241fc37c8f71219e1fe45fa40a98bd217b427680a90bda17a42f583ef180e1dec02c8047099e0fec06a8a1900421a2206ac00102521d8421c40a98bd617b4248804707de02a460840d3980617b40a781470a5203fa042c479008e419405e404b8c5217a48a8806b0f5500ce09c8f748007170c0198053008e17ac2f4800300de3044074875d0106334c00f841719b6107c3f48ce4800700cc02985eb0bd2114c0258c110042000c112856917f9012e0748a688067034c04280530bd617542e9906d1dc211e401980030b8615dc16490110e8214f402540d380a6011c2f585ed07de009603980a9004902f6218842d19a502de667842f19c902a6054867b181102a62108429180d02160478019012600ac7038360809718a41a3804b05ea0bbc08b81d1076d01b62f680fe80a717b4028c49101fd012e2f585e9044a014a023c04b00a204ac0428047161a2d14054806d0096014402384db016e17742f78609096e2b5408a837722e61b347d78f4b0dca18dc1d284ff184502de0258ec900a102a6023804b010a0ce45b8406d808e0214541405180a201b4025409d86ee1b64372876f1f0a034c1d18dd51dce0b0c06e8501029101465b18047808e014402585e91df641841b588d6808f0274028804b008e41841b588ea808f011c025802d017a341c39586d522b60bfc0288e1d20c20dac480891501c2038c1b9822f0de90276023804b013a00b405e409d80a2012c073810d1c3a29b2028c051009600b404e80f3010a2a0c2d2853301da29b42cf8a09017a011c19080d5040a118c14840858096416c2f4802d017a133c1a5808480a3))) (q (q (ReplayFast.packedGroup 6 0x6e05a80c300360112013c4a900f5006601a8fad0056009c00c8fad006a00ac0138f5f02ae3d4402986b702ba01247ca85dd097200b40988100809303ac7d680350056009c7af81571ea23e542ee84b9010600742ef805300d5009e0c580eb0896058c0418809004d00d682d8163231900ae0158035092227c201ac0eb00563d44041804d13e213a487f815d009100ae0c5809500a63eb47a8802d01d6004c01a849124b6011c041867309d2007402684bd00aa0174015806116662bf41bb8be880c3011c2c784ef04223a4a02ecf950bbe00b48918415209a0d6c13f858f1731015650f8a11013e295a024c4bd127a3b345c3402b80563c6478a841f1e1d00d607f84e300fe3d7a00ccf9509223d4400c402b8e4610ac38a40179216232c11c896680270124058801300a600ac30686a3002e0e4c1828f2f03de025c1c8805d09e202ba015c013009200ac44882508057004c0248f410bbe00ac315871a8057004c0248ef0802702c405c8013016221ec05b40198bba0362009c0b1002602fc06685bb11220e547cb85db01fe191428c8003212200640298597005616ec1ca86451f2e1a8c05882c700aa0894064834f07660eea015c0b101fe16ec1ca82db04fa0cca009c053002500661c1808923c21f2c1d840138032004c01585850162025c01a8253119101760c08111021e0172015c0b1012e02d200cc0b1002630dc0758ee301fe2e6c01b40138162006400986490135006679083690321004e049809100e61d0400c802b01620a94009822a8023160c008405d8a7e0172028c5830095012632b83830b6601443d1884300c200ac00c822b001a0304059808f0126014430580b1093209fc7cf804880c3182c0928061112230da030c061008e46340648001044a02c4744858f012e0202030c6570c1646d42d9806100ea0d3c1948c3280c304dc922834e80a302c40308657091646d2000c00100a100e60008038819f000411840c9800215a2061c00112b502f60008940816f00045e440b58002259204dc001112d020600088d080b30004472404b800227d2024c0010ffd011600089788087000447d404180022442001c05300022f8c00280010082089402880f317c6124400140418002280a011c581008d00860fe824f1062484a000c001239a010c01180011e42178c7dd80ff0042254a011c005000100863c7817d1fa62e6a000c0530002054200ac0b5006d000601b8021000240343ab8f4b00a605ec29e80150092030a000c05300860084011800114ba00dc0208bbb0bea18543b186eb008a000406192b706e6485c59c404986e63ecc20840458a7a0052021c05900860b4c04b805907e6010e04d80430095008e024804500450126022800111950116022804906d6000401b89d505760c1442e4049800a012400089ef008a029409487591f5e178c1048315022a057c4f1404980023c844f740458092005400080450f8227ba022c0050089012600a808100922322040c015239a14f2035c8c30e1e00da000c081000200ce251803680031b3c04080bd00d6048c05b8081017a01ac0948759092600042a084bb096e0f6c8d780f3042627cc01b817b006502f610480b7800201041d74099a1ba00da040c6cf0132167c04080b7041200042e488ec816f0264050806a815b13d401b40a987b60f740238d17006d0266064854102a1021e02385910b1208c400680050b3a226404291cd0af216d48ed80470b2244547e9901312b502161f2869e80eb18148c681130cae46d42d982d506520214054874f090a0262028c051006d01ce1c1882680a325ac043807300a22cda039c07317b900ce26c84a3220e00ca039c0ad173901464fe8abb00a6296c2b382e31c622c04138896a8067040c0c74003808e163c10983dd0a9a1ca43808003087610d439586af04de00cc7428d5d02ae1adc0a58df702ba376c70f8e5101ae131c0ce810a8067011c2c7821307ba15343948701000610ec267872b0daa15041f78315022a00be86f80368007150410980470b1e0f742a68051016e1cac393875f084e186c05e80030d5e09ac1178e931d020fbc27185c31d3615e40194003817a084c023858f07ba02dc03a807300a2150416e8e891d26094c1f79063095e12cc0018df91d360ae42398161029e137472a8e21212206741258317005d02f602380b7084e084c2c78e98816f011c109858f07ba3a5c028d2851d2500d60168224801f2c845388051006a27440074051805a003e48c8b2900a2003c3ac8493008e473459185c1164d003e0288b290252003a028cb29016e1d6402840b7965202f401891c507b602dc5918021092646bc59340bd965202dc591829f02521d647d7849314e2008403582090d6902de48c8517006100d64da8b23042600d405b8b290cd60c0456581290eb2124c00540b78fa600d45918037016e00c426d90f107b60fda05bc11521de00c2058c01b006d000e00181f2815f000c12c40a980060e22053c0030ef1028600190e68133000c1e9408580064a6a040c003218d01ee0018f2480f3000c183406f8006218a036c003211d017600185e6801f011400280ff008a017400791cd000a01b49128d950412457c859884d03ea01043f885b523b612640aa901300f501b6022859d00ba003c0f4801500da01e40028e8b023e000c1d5406d85f6) (ReplayFast.packedGroup 6 0x295a00dc007001e006601f8059014d003e56f803301362432003c055000e1694007802b135e160c57f400f800e16944d780070b4a003c2488af8801f1564770802b000e003c035809100a617741128071096e01dc039400f800e240c2d185591dc200ac010836b07de003c00c800300da097a00cc5a3008e000c046400f9e3a159475f400d8116006403140078156006c003855d0aca003400f803109361564007802507b647dc39586d522e6045403584b6804b126c2e784bb096a1b3401b808b1e9602a471f831b09923e8200fc52d060217e419e86a10d9a0f6c8b98115013200c2006c0070472019c00f801b0a5a0c042d585ad0bf20ddc0129035015a016c37287510992009a003c01f00360c042d585ad00520ddc7c28069001a1b6436d85831f5e1b9c6d18007074500a6018801b0052008c29683010bf2156400780410ad61cbc39a87510402126c19184c1015201ac7964029803614b418085f9005200bc01880950bba022c25a83db0d4100be0078031011600bc03a8037007a3cb42608e3e807b132c25f8e4280531564018808b012a177401e84b4803f006c1808e53042e1b4c36687270dae0cf42fd90fd09360f6c2ae80231f0a007c018401b8b4a0144015801b060216ac2d685f90052019c2b0823b010a40d40448f8f0e62368c8b98215015e47c426481ab01fa433c8398682815f006c2fc85ad0b5600a40448f8f1b46085403385610476021481a83010e6203f48b982e7015e0bf40d584c9026902be0ce8143028902262d685ab0036019c1bb86e70ee20e941d18dd505ce06840a4408586ee0c0436c82010db63ebc3a887750dce368c8b980f91baa0e941d1821503420b9c09e813f0e161274281402986ee0c040148f85001a151c36d81a10dce0e8c17387cf0291006e18085a50b46006c0288377177e1b6c37383a305ba00ac4218a5880a300ac044401b803600ac042401b8036014202dc3a500b60e8a00dc377060216ac2d685f900561f3c0128f85206a158405684c90ea2006a056c2fd00b647c2013c301001e0ddc2d585ad0bf202b401385830aba0c7c3e18024804f003c2fc8377015a14b418085ab0b5a01a403382390476009481a80af1c6247c41d1821903561b942498faf0ea20c4407c8026815f16ac00785f906ee02b42d6806900ce08e4012903500b60bf40d58301074a1b947d783110a5a1d4407c804f0926086411d8027804e0f0c2a2405b833a016a012c2010db61dd43738637074a00941d140698a5a0c041bb85f9001a0c7c2a381a10db21b7436d8faf0e661b9c3c6856b074601a402d40ad8a5a0c04729812d0d9a15747bf4009801200ba01bc141006d01de0ab80368013054c01b40078a5a02b4106821901ba02bc10b8377060217f40048067000e01a493a86350db21b742d287090e660ba4333856b0d8a150c38280768013037400480ac815f068418085fd08ea3b9c3b787711f5e1d4436d9173206a050c34c8d0c815b14b41bb83010bfa49646ea85471ed23e4c17e820d042e08643b7823d033a03747d7917302861b1a031c001089901860308062814f01ac07f4037806e01ac05380fe81533dac83a80ac8033106c28d84a50969000e00c8002814f43fc001409f818a000a04ecec90005026e92b8002812f3e7c00140958c3a000a049cdfd000501360268dcc81233e54001408f8c12000a045c4df000502260268b34810f013459d4085809a26e2018c04d0061020e0268a7681030134599407f809a26ea03dc04d167101e626d8002801f0134007406580260192025c0cb0176033423d804a80eb000c01984b507c2416c072847f000901ce74c8d6100923a5a035c4e30005019600188d3226a2762030c4e90005017e7998f3b0092374a02ec737000501664e8800280ab3eb4001402d800600b44ea405180562772026c0950005012e5338004807f416c00140379ebe000a015c02d0005007e27084b4800b00cc0564003800a000a00ec2390c69003618085fd0dc5001605380a106d600ac00285e5006e00e4913801f0d0e453a002c02b06d60d7c1b1904d05a200743438193039e0c92000c0010e6e00f2000c003000212445b04001800a0004021804b07e60202002c005239a0202002c005007a49c484892251ea200fc00680850af2170c026400d87da00f400681f500be34a2026c5352482066201fc03d24e248941f6803f044607d4043403d809a033c01e805507ce01440004055809a033c01e80450095013601e804d226a23242c18960809b015422390d1237600b4026803d00b2004c5ef4059862e2cc4052808b0eee045425b4055807a015402c802313e1016601689ee80ab00b4022804317b501365eb803d226a242201ec491007a1c0c0638ec9018a182489a815323e601340028055004601144d54055935a010c57e404d89fe152c002804d00460114465404d809a2ccc55b8be901ee27e2026c0431199011e21180468093109c02340458b12011a021c58f008d01062008046806f13dc01b403989f600da01ac17d006d00ae0bd8036804f01940a6401b86ee1b9404e83a48007030c05e80b51832016400280010946459400d80810422010c05480030082009c03c856e800700140008301100e000a00dc0b5000a02d424880cf0002006c01585a5000500ae02380cf003617e43c980390559)) (q (ReplayFast.packedGroup 4 0xc1401080970045008600380150615007e02a89028037000400180650026039c02a8ae28007000400189968023001c11c83770021000e000800300562a42008cee70c6a1dc42e686c8800700040098a9700aa150400180010036006408d8a930022298200dc4910149002600080fe800b00c4000c05d000a1244002802b013e01e401984b50002418c70a4001800a007c04f8077013a023c01b800900f200cc25a8001250a14a4039801b00be2904026825300fa0cac0248d2d0dd2131c4d3401b800a00ac04e808f0162014c00d401f8056027c03b8079006612d40009285013a023c05885c500de08942e1807300be006e0018056800b00cc002806b00ee12da002c01b000a11fc00f808b089a0f8479c401f8036001400f8033004201ac25a402180563af200fc0331e6212ea00dc04b0066006c01c847f0026055424c808b23b6113200dc03500261472004c06b00110036109802517c9000e00c801b000e000c029801e8007014c003801b0042009c0418301000e168c00182c1010d000e0218491091a000c00680fe804f001c0128a1105f21b9424986bb234603cc1088465225100961bb800706021e3410980f70d9a013c71884750dae068415c80dd1f0a00ec12e82c10b5d00864ce807f1312394c03089f0803f2adc4fc8081059e) (ReplayFast.packedGroup 3 0xac00c8003000a001c000801300120154005800d001d00060008b98801700044eb400980022e92003c001006200ac02a800300121564005801712160c04003801312d9001e003856280170284000800b001200ac49d400b80aa002c0328009000600ac0098a5d00f62c0c11c8237008a12445ef400b8002001c00180310022002c18083770039004600080090059002e00480010062001c0158a3915ba0b8c1828015014500260008031003600842c18011003e006c00380030bf2008400580090e423d2c31984ff01250086000801b0006230c01080a110cd008600088c30062001c5f289a5011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27267 : (runProg 6 (evenMask 217) (s27267,get4 s27267 0) p27267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5185 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5982,Z1773,Z1773⟩,⟨(R u57 Z3033 57),Z7121,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4635 u45 45) u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1076,(R Z5357 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6350,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3422,(R Z7520 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z4954 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5497,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,Z6727,Z2418,Z2418⟩,⟨Z3658,(R Z7753 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z647,(R Z5061 u84 84),Z647,Z647⟩,⟨(R u93 Z1582 93),(R (R Z5760 u42 42) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2669,Z6823,Z2669,Z2669⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4367,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,(R Z5237 u42 42),Z909,Z909⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨(R Z3120 u128 128),(R Z7213 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4679 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1119,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1119,Z1119⟩,⟨(R (R Z2105 u42 42) u45 45),Z6446,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3500,Z7579,Z3500,Z3500⟩⟩,⟨⟨Z473,(R (R Z4987 u14 14) u117 117),Z473,Z473⟩,⟨(R Z1364 u28 28),(R (R Z5618 u48 48) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2485 104),Z6755,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3775,Z7814,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5086 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z5779 u42 42) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z6844 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4486 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5278 u48 48) u107 107),Z940,Z940⟩,⟨Z1848,(R Z6162 u116 116),Z1848,Z1848⟩,⟨(R (R Z3259 u125 125) u128 128),Z7287,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4909 u14 14) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5410 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2193,(R (R Z6562 u28 28) u116 116),Z2193,Z2193⟩,⟨Z3534,Z7612,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5019 u14 14) u42 42),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,(R (R Z5665 u42 42) u48 48),Z1391,Z1391⟩,⟨Z2560,Z6780,Z2560,Z2560⟩,Z3809⟩,⟨⟨(R u71 Z751 71),(R (R Z5130 u45 45) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5810 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2908 120),Z6866,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4150 u42 42) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4568 u42 42),Z88,Z88⟩,⟨Z982,(R (R Z5317 u42 42) u90 90),Z982,Z982⟩,⟨(R u38 Z1931 38),Z6246,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3357,(R Z7442 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z362 71),(R Z4932 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1187,(R (R Z5469 u42 42) u117 117),Z1187,Z1187⟩,⟨(R u76 Z2283 76),(R Z6666 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3613,(R (R Z7695 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5037 u14 14) u48 48),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5687 u48 48),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2626,(R Z6804 u116 116),Z2626,Z2626⟩,Z3863⟩,⟨⟨Z800,(R (R Z5164 u84 84) u107 107),Z800,Z800⟩,⟨Z1740,(R Z5845 u48 48),Z1740,Z1740⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4286 u48 48) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5196 u90 90),Z864,Z864⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u121 Z3048 121),Z7154,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4650 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5362 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z6374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3428,(R (R Z7529 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4959 u14 14) u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5589 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2429,(R Z6738 u28 28),Z2429,Z2429⟩,⟨Z3672,(R (R Z7768 u28 28) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z684,(R Z5068 u84 84),Z684,Z684⟩,⟨Z1586,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1586,Z1586⟩,⟨Z2676,(R Z6829 u28 28),Z2676,Z2676⟩,(R Z4071 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4442 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5242,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,Z6086,Z1828,Z1828⟩,⟨(R u126 Z3206 126),Z7240,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4694 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R (R Z5392 u45 45) u90 90),Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z6478,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4995 u14 14) u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1372,(R Z5623 u107 107),Z1372,Z1372⟩,⟨(R (R Z2503 u110 110) u128 128),Z6760,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3782,Z7822,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5095 u48 48) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R Z5788 u42 42),Z1633,Z1633⟩,⟨Z2838,Z6848,Z2838,Z2838⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R Z5286 u45 45),Z961,Z961⟩,⟨(R u104 Z1857 104),Z6186,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3318,Z7312,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5433 u42 42),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,(R Z6594 u116 116),Z2202,Z2202⟩,⟨Z3548,(R Z7621 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5023 u14 14) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1427,(R Z5670 u42 42),Z1427,Z1427⟩,⟨(R Z2584 u58 58),Z6785,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3824⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5134 u84 84) u117 117),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1692 65),(R (R Z5821 u45 45) u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2939 57),Z6871,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4160 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4583 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z991 u28 28),(R Z5321 u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,⟨Z3375,Z7470,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4939 u14 14) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u56 56),(R Z5476 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2287 76),(R Z6702 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3617,(R Z7716 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5043 u14 14) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5693,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2635,(R Z6808 u28 28),Z2635,Z2635⟩,Z3875⟩,⟨⟨Z804,(R (R (R Z5168 u45 45) u84 84) u117 117),Z804,Z804⟩,⟨Z1753,Z5856,Z1753,Z1753⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R Z5203 u90 90),Z877,Z877⟩,⟨Z1797,(R Z6022 u116 116),Z1797,Z1797⟩,⟨(R Z3069 u107 107),(R Z7170 u116 116),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4660 u48 48) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5376 u42 42) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6398,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3445,(R Z7537 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R Z4964 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5609 u42 42) u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2437,Z6745,Z2437,Z2437⟩,⟨Z3729,Z7778,Z3729,Z3729⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5073 u84 84) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u93 Z1591 93),(R (R Z5769 u42 42) u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2686,Z6833,Z2686,Z2686⟩,(R (R Z4084 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z5256,Z919,Z919⟩,⟨Z1838,Z6110,Z1838,Z1838⟩,⟨Z3231,(R Z7254 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),(R Z4715 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1129,Z1129⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z518 u12 12),(R Z5000 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,(R Z5632 u48 48),Z1378,Z1378⟩,⟨(R u57 Z2515 57),Z6766,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3787,(R Z7830 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z736 71),(R Z5101 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R (R Z5795 u45 45) u107 107),Z1643,Z1643⟩,⟨(R Z2850 u56 56),(R Z6854 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R (R Z5294 u48 48) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1897 u45 45),Z6206,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3324,Z7403,Z3324,Z3324⟩⟩,⟨⟨Z334,(R (R Z4919 u14 14) u84 84),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5445 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,Z6618,Z2250,Z2250⟩,⟨Z3566,(R Z7632 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5028 u14 14) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1475 93),(R Z5675 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2607 u116 116),Z6790,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3835⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5149 u42 42) u45 45) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u45 45) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6880,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4594 u48 48) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5343 u90 90) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6302,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1212 120),(R (R Z5484 u45 45) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z6716,Z2334,Z2334⟩,⟨Z3633,(R (R Z7739 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R Z5049 u14 14),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨(R u126 Z1546 126),Z5701,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z6812,Z2657,Z2657⟩,Z3883⟩,⟨⟨(R u1 Z817 1),(R (R Z5173 u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u102 102),Z5868,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3019 57),(R Z7036 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4334 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z5212 u42 42),Z884,Z884⟩,⟨(R Z1816 u107 107),Z6046,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7200 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4670 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1113,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1113,Z1113⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6422,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3471,(R Z7562 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R Z4982 u14 14) u107 107),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1355,(R (R Z5613 u42 42) u117 117),Z1355,Z1355⟩,⟨(R Z2449 u107 107),Z6750,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3754,(R Z7792 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z705,(R (R (R Z5080 u45 45) u84 84) u90 90),Z705,Z705⟩,⟨Z1597,(R Z5774 u42 42),Z1597,Z1597⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4095 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4476 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R Z5271 u42 42),Z926,Z926⟩,⟨(R Z1843 u40 40),(R Z6130 u28 28),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3254,(R Z7270 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4904 u14 14) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6542 u28 28),Z2186,Z2186⟩,⟨Z3527,Z7602,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,Z5642,Z1387,Z1387⟩,⟨(R u121 Z2542 121),Z6772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3801,(R Z7849 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z745 71),(R Z5121 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),(R Z5802 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u120 Z2859 120),Z6860,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4562 u42 42) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R Z5299 u117 117),Z974,Z974⟩,⟨(R (R Z1921 u102 102) u117 117),Z6230,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3351,(R Z7413 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4927 u14 14) u42 42),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5465 u42 42) u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2279,Z6642,Z2279,Z2279⟩,⟨Z3574,(R Z7676 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1485 93),(R (R Z5680 u45 45) u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,Z3859⟩,⟨⟨(R u76 Z796 76),(R (R Z5156 u42 42) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,(R Z5837 u45 45),Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4618 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1051 93),(R (R Z5353 u42 42) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6322,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3412,(R Z7502 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4948 u14 14) u90 90) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),(R (R Z5490 u48 48) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6720,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3647,(R (R Z7746 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u93 Z631 93),(R Z5056 u14 14),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1571,(R (R Z5755 u42 42) u107 107),Z1571,Z1571⟩,⟨(R Z2662 u116 116),Z6817,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3947 u48 48)⟩,⟨⟨(R u65 Z845 65),(R Z5178 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u102 102),Z5966,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3029 57),(R Z7093 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5188 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5990 u28 28),Z1782,Z1782⟩,⟨(R u57 Z3034 57),Z7124,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4643 u45 45),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z5358 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6354,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3424,Z7521,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4956 u14 14) u42 42),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5498,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6729 u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3661,(R Z7763 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z679,(R (R Z5063 u42 42) u84 84),Z679,Z679⟩,⟨(R u93 Z1583 93),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2670,Z6825,Z2670,Z2670⟩,(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5238 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z6070,Z1822,Z1822⟩,⟨(R Z3121 u116 116),(R Z7217 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),Z4687,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1121,(R (R Z5389 u90 90) u107 107),Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R Z6454 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4992 u14 14) u42 42),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R Z5619 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,⟨Z3776,(R Z7815 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5087 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5781 u42 42),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z6845 u28 28),Z2825,Z2825⟩,(R Z4104 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5279 u107 107),Z941,Z941⟩,⟨(R u104 Z1849 104),Z6174,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7288 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5411 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z6566 u28 28),Z2194,Z2194⟩,⟨Z3545,Z7614,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5020 u14 14) u42 42),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,(R Z5666 u42 42),Z1392,Z1392⟩,⟨Z2576,Z6781,Z2576,Z2576⟩,Z3818⟩,⟨⟨Z758,(R (R Z5131 u48 48) u84 84),Z758,Z758⟩,⟨(R u1 Z1668 1),(R (R Z5817 u45 45) u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6867 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4153 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4571 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,(R (R Z5318 u90 90) u107 107),Z983,Z983⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6254 u28 28),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3359,(R Z7446 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4933 u14 14) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5472 u42 42),Z1193,Z1193⟩,⟨(R u76 Z2284 76),Z6670,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3614,(R Z7703 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5688 u48 48),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2629,Z6805,Z2629,Z2629⟩,Z3864⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5165 u45 45) u48 48) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1741,(R (R Z5848 u48 48) u117 117),Z1741,Z1741⟩,⟨(R u121 Z2962 121),Z6964,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4188 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4291 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z866,(R (R Z5198 u42 42) u90 90),Z866,Z866⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨(R u121 Z3055 121),Z7155,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4654 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5373 u42 42) u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2061 104),Z6378,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),(R Z4960 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5591 u48 48),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2430,Z6740,Z2430,Z2430⟩,⟨Z3703,Z7769,Z3703,Z3703⟩⟩,⟨⟨Z689,(R (R Z5069 u84 84) u117 117),Z689,Z689⟩,⟨Z1588,(R (R Z5766 u42 42) u45 45),Z1588,Z1588⟩,⟨Z2680,Z6830,Z2680,Z2680⟩,(R Z4074 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4447,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5248 u42 42),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1832,Z6090,Z1832,Z1832⟩,⟨(R u126 Z3208 126),(R Z7246 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4695 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R (R (R Z5393 u45 45) u90 90) u117 117),Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R Z6486 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3509,(R Z7590 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z512,(R Z4996 u14 14),Z512,Z512⟩,⟨Z1373,(R (R Z5625 u45 45) u48 48),Z1373,Z1373⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3783,Z7827,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z723 7),(R Z5096 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1634,Z1634⟩,⟨Z2842,Z6849,Z2842,Z2842⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4498 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5287 u45 45),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1862 104),(R Z6194 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4915 u14 14) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5434 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z6602,Z2204,Z2204⟩,⟨Z3550,Z7622,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5024 u14 14) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R Z5671 u42 42),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6786,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R u76 Z785 76),(R Z5136 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),(R (R Z5822 u45 45) u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2941 57),(R Z6872 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4584 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),(R Z5326 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),(R Z6286 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,(R Z7472 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4940 u14 14) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1206 u56 56),(R Z5480 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2288 76),(R Z6710 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3619,(R Z7728 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z596 76),(R Z5045 u14 14),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5696,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2637,Z6809,Z2637,Z2637⟩,Z3880⟩,⟨⟨Z808,(R (R Z5170 u45 45) u84 84),Z808,Z808⟩,⟨Z1754,(R Z5858 u117 117),Z1754,Z1754⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4215 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R (R Z5204 u90 90) u117 117),Z879,Z879⟩,⟨(R Z1813 u107 107),Z6026,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4666 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z5377 u42 42) u90 90),Z1103,Z1103⟩,⟨(R u104 Z2074 104),Z6402,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3446,(R Z7544 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z436,(R Z4965 u14 14),Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5610 u42 42) u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2441,(R Z6746 u116 116),Z2441,Z2441⟩,⟨Z3732,Z7779,Z3732,Z3732⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5075 u84 84) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1592 93),(R (R (R Z5770 u42 42) u48 48) u117 117),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2689 u56 56),Z6835,(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4473 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z5257,Z921,Z921⟩,⟨(R Z1839 u40 40),Z6114,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5401 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z6526 u116 116),Z2177,Z2177⟩,⟨Z3519,(R (R Z7595 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z519,(R Z5001 u14 14),Z519,Z519⟩,⟨Z1379,Z5638,Z1379,Z1379⟩,⟨(R u57 Z2518 57),Z6767,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R Z7832 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5117 u42 42) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R (R Z5796 u48 48) u107 107),Z1649,Z1649⟩,⟨(R u120 Z2856 120),Z6856,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4554 u42 42) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5296 u48 48),Z969,Z969⟩,⟨Z1908,Z6218,Z1908,Z1908⟩,⟨Z3326,Z7404,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4920 u14 14) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5447 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z6622 u116 116),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3568,(R Z7641 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1476 93),(R (R Z5676 u107 107) u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2608 u116 116),(R Z6791 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3837⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),(R Z5830 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R Z6883 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4599 u107 107),Z141,Z141⟩,⟨(R Z1044 u29 29),(R (R Z5344 u45 45) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),(R Z6310 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R (R Z4945 u14 14) u48 48) u90 90),Z387,Z387⟩,⟨(R u120 Z1217 120),(R Z5486 u45 45),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2336,Z6717,Z2336,Z2336⟩,⟨Z3642,(R Z7741 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5050 u14 14),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1553,(R Z5704 u117 117),Z1553,Z1553⟩,⟨Z2658,Z6814,Z2658,Z2658⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),Z5954,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3020 57),Z7046,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4342 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z5213 u107 107),Z885,Z885⟩,⟨(R Z1817 u107 107),Z6050,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R Z4671 u48 48),Z287,Z287⟩,⟨Z1114,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1114,Z1114⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z3472,(R Z7566 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4984 u14 14) u48 48),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1358,(R Z5615 u42 42),Z1358,Z1358⟩,⟨(R Z2450 u107 107),Z6751,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3756,Z7799,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R (R Z5775 u42 42) u117 117),Z1598,Z1598⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4096 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R (R Z5273 u42 42) u117 117),Z932,Z932⟩,⟨(R Z1844 u40 40),Z6134,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3256,Z7274,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5406 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u110 110),(R Z6546 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3528,(R Z7603 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5015 u14 14) u42 42),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R Z5643 u117 117),Z1388,Z1388⟩,⟨(R u121 Z2547 121),Z6773,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7851 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z746 71),(R Z5122 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u128 128),(R Z5806 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2860 120),(R Z6861 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4564 u42 42) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5301,Z976,Z976⟩,⟨(R (R Z1922 u102 102) u117 117),Z6234,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3352,Z7416,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4929 u14 14) u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5466 u42 42) u48 48),Z1177,Z1177⟩,⟨Z2280,(R Z6646 u116 116),Z2280,Z2280⟩,⟨Z3575,(R Z7683 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5034 u14 14) u45 45),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1487 93),(R Z5681 u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2619,(R Z6796 u28 28),Z2619,Z2619⟩,Z3860⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R Z5838 u48 48),Z1712,Z1712⟩,⟨(R u121 Z2955 121),Z6951,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4624 u45 45) u48 48),Z164,Z164⟩,⟨(R u93 Z1054 93),(R (R Z5354 u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6334,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3413,(R Z7510 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4950 u14 14) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),(R Z5492 u48 48),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6722,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3649,(R Z7750 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z5057 u84 84) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1572,(R (R Z5756 u42 42) u107 107),Z1572,Z1572⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5179 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u57 Z3030 57),(R Z7097 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5193 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨(R u121 Z3045 121),Z7145,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z194,(R Z4644 u45 45),Z194,Z194⟩,⟨Z1079,(R (R Z5359 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z6362 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3425,(R Z7523 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4957 u14 14) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5501,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2426 u48 48),Z6731,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3663,(R (R Z7764 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z680,(R (R Z5065 u45 45) u84 84),Z680,Z680⟩,⟨Z1584,(R (R Z5762 u42 42) u45 45),Z1584,Z1584⟩,⟨Z2674,Z6826,Z2674,Z2674⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4429 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5239 u45 45),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1826,Z6074,Z1826,Z1826⟩,⟨(R (R Z3123 u116 116) u128 128),Z7218,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),Z4688,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1123,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3503,(R Z7586 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4993 u14 14) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1366 u28 28),(R Z5620 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u104 Z2489 104),Z6757,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3778,Z7819,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5092 u42 42) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5782 u42 42),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2836,(R (R Z6846 u28 28) u116 116),Z2836,Z2836⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R Z5280 u107 107),Z943,Z943⟩,⟨(R u104 Z1851 104),Z6178,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7290 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6570,Z2196,Z2196⟩,⟨Z3546,Z7615,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,(R Z5667 u42 42),Z1393,Z1393⟩,⟨(R (R Z2581 u54 54) u58 58),Z6782,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3821⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5132 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5818 u45 45) u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6868,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4575 u42 42) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R (R Z5319 u45 45) u90 90),Z986,Z986⟩,⟨(R u46 (R u38 Z1942 38) 46),Z6258,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3372,Z7464,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4935 u14 14),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1194,(R (R Z5474 u48 48) u107 107),Z1194,Z1194⟩,⟨Z2285,(R Z6694 u116 116),Z2285,Z2285⟩,⟨Z3615,Z7708,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5040 u14 14) u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5689 u48 48) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2632,Z6806,Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u76 Z802 76),(R (R Z5166 u45 45) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1746,(R (R Z5849 u48 48) u117 117),Z1746,Z1746⟩,⟨(R u121 Z2963 121),(R Z6969 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4292 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5200 u45 45) u90 90),Z873,Z873⟩,⟨Z1791,Z6014,Z1791,Z1791⟩,⟨(R u121 Z3057 121),(R Z7156 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4658 u48 48) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5374 u42 42) u45 45) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6386,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3441,Z7532,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z428 65),(R Z4961 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5593,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2431,Z6741,Z2431,Z2431⟩,⟨Z3725,Z7772,Z3725,Z3725⟩⟩,⟨⟨Z692,(R Z5071 u84 84),Z692,Z692⟩,⟨Z1589,(R (R Z5767 u42 42) u45 45),Z1589,Z1589⟩,⟨Z2681,Z6831,Z2681,Z2681⟩,(R Z4076 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4455 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5249 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z6094 u116 116),Z1833,Z1833⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7250 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4696 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5396 u45 45) u90 90),Z1127,Z1127⟩,⟨(R Z2131 u107 107),Z6490,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z514 u12 12),(R Z4997 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,(R Z5626 u45 45),Z1375,Z1375⟩,⟨(R u57 Z2509 57),(R Z6762 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3784,(R Z7828 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z725 7),(R Z5097 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R (R Z5790 u45 45) u107 107),Z1635,Z1635⟩,⟨Z2843,Z6850,Z2843,Z2843⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z5288 u45 45) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1868 u116 116),Z6198,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4916 u14 14) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5435 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨Z3563,Z7627,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),(R (R Z5673 u48 48) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6787,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z787,(R Z5137 u84 84),Z787,Z787⟩,⟨(R u65 Z1695 65),(R (R Z5824 u45 45) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2946 57),Z6878,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4590 u45 45) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u28 28),(R Z5340 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1992 7),Z6294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,(R Z7484 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4942 u14 14) u42 42) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R (R Z5481 u45 45) u48 48),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2289 u107 107),Z6714,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3620,(R Z7732 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z597 76),(R Z5046 u14 14),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1541 126),Z5697,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2638,Z6810,Z2638,Z2638⟩,Z3881⟩,⟨⟨Z811,(R (R Z5171 u45 45) u84 84),Z811,Z811⟩,⟨Z1758,Z5862,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7020 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R Z5206 u90 90),Z881,Z881⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨(R (R Z3092 u58 58) u64 64),Z7185,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4667 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R (R Z5378 u42 42) u90 90) u117 117),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6410 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3469,Z7548,Z3469,Z3469⟩⟩,⟨⟨Z440,(R Z4979 u14 14),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5611 u42 42),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2443,Z6748,Z2443,Z2443⟩,⟨Z3752,(R Z7780 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5076 u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1594 93),(R (R Z5772 u42 42) u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2735,(R Z6837 u116 116),Z2735,Z2735⟩,(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u42 42),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R Z5269 u42 42) u45 45),Z922,Z922⟩,⟨(R Z1841 u40 40),Z6118,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7262,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4719 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z5402 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),(R Z6534 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1381,(R Z5639 u117 117),Z1381,Z1381⟩,⟨(R u121 Z2535 121),Z6768,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3792,(R Z7838 u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5118 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u128 128),(R (R Z5797 u48 48) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2857 120),Z6857,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4559 u42 42) u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R Z5297 u48 48),Z971,Z971⟩,⟨(R Z1919 u102 102),Z6222,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3333,(R Z7409 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4921 u14 14) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5449,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6626,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3570,Z7663,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5030 u14 14) u45 45),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1479 93),(R Z5678 u107 107),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2611,Z6793,Z2611,Z2611⟩,Z3854⟩,⟨⟨Z794,(R (R Z5151 u42 42) u84 84),Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5831 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),Z6909,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4602 u107 107),Z160,Z160⟩,⟨Z1046,(R Z5346 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6314,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,(R Z7499 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4946 u14 14) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5487 u45 45),Z1222,Z1222⟩,⟨(R (R Z2342 u110 110) u125 125),Z6718,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3644,(R Z7744 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5052 u14 14) u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1559,(R (R (R Z5753 u42 42) u45 45) u107 107),Z1559,Z1559⟩,⟨(R Z2660 u116 116),Z6815,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3886⟩,⟨⟨(R u65 Z840 65),(R (R Z5176 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5958,Z1762,Z1762⟩,⟨(R u57 Z3021 57),Z7049,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4347,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,Z5216,Z887,Z887⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R (R Z3118 u116 116) u128 128),Z7206,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z290,Z4675,Z290,Z290⟩,⟨Z1116,(R (R Z5384 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u57 Z2097 57),Z6434,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3489,(R Z7568 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z467 76),(R Z4985 u14 14),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1362 u28 28),(R Z5616 u42 42),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2452 u107 107),Z6752,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3757,(R Z7801 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5083 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z5777 u42 42),Z1604,Z1604⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4480 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z5276 u42 42),Z935,Z935⟩,⟨(R u104 Z1845 104),Z6138,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3257,Z7275,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4906 u14 14) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5407 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u110 110),(R Z6554 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3530,Z7608,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5016 u14 14) u42 42),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,Z5645,Z1389,Z1389⟩,⟨(R u121 Z2548 121),Z6776,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩,⟨⟨(R u71 Z748 71),(R (R Z5128 u42 42) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R Z5807 u107 107) u117 117),Z1659,Z1659⟩,⟨(R Z2877 u117 117),Z6863,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4566 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z5302,Z977,Z977⟩,⟨(R Z1923 u117 117),Z6238,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3353,(R Z7421 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4930 u14 14) u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5467 u42 42),Z1182,Z1182⟩,⟨(R u76 Z2281 76),Z6650,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3577,(R Z7690 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5035 u14 14) u45 45),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5685 u45 45),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2620,Z6798,Z2620,Z2620⟩,Z3861⟩,⟨⟨Z798,(R (R Z5159 u84 84) u107 107),Z798,Z798⟩,⟨(R u38 Z1724 38),(R Z5841 u48 48),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2956 121),(R Z6957 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4627 u45 45),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1060 93),(R (R Z5355 u45 45) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6338,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4951 u14 14) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),Z5494,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2347 u125 125),Z6723,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3651,(R Z7751 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z641 93),(R Z5058 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1580 93),(R (R (R Z5757 u42 42) u107 107) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2664 u116 116),(R Z6819 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4051 u14 14) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u57 Z3031 57),Z7100,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4278 u90 90) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R Z5195 u90 90),Z859,Z859⟩,⟨Z1788,Z5998,Z1788,Z1788⟩,⟨(R u121 Z3046 121),(R Z7150 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4647 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5361 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6370,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3427,(R Z7525 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4958 u14 14) u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5588 u42 42),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2427 u45 45),Z6733,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3666,(R (R Z7766 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z683,(R (R Z5066 u48 48) u84 84),Z683,Z683⟩,⟨Z1585,(R (R Z5763 u42 42) u45 45),Z1585,Z1585⟩,⟨Z2675,(R Z6827 u116 116),Z2675,Z2675⟩,(R Z4063 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4434 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z5241,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z6078,Z1827,Z1827⟩,⟨(R u126 Z3204 126),Z7224,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4691,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R (R Z5391 u45 45) u90 90),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z6466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z484,(R (R Z4994 u14 14) u45 45),Z484,Z484⟩,⟨Z1369,(R (R Z5621 u107 107) u117 117),Z1369,Z1369⟩,⟨(R u104 Z2498 104),Z6758,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3780,(R Z7821 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5093 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5784 u42 42) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2837,(R Z6847 u28 28),Z2837,Z2837⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4494,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R (R Z5285 u45 45) u48 48),Z958,Z958⟩,⟨(R u104 Z1855 104),Z6182,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3317,(R Z7292 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5414 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨Z3547,(R Z7616 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5022 u14 14) u48 48) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),(R (R Z5668 u42 42) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6784,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R Z5133 u84 84),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u65 Z1689 65),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6870,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4159 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4582 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,(R (R Z5320 u48 48) u90 90),Z989,Z989⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),Z6262,(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z365 71),(R Z4936 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5475 u107 107),Z1196,Z1196⟩,⟨(R u76 Z2286 76),Z6698,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3616,Z7714,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z594 76),(R Z5042 u14 14),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5691 u48 48),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2634,Z6807,Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u76 Z803 76),(R (R Z5167 u45 45) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨(R (R u121 Z2964 121) u125 125),Z6976,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4296 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R (R Z5201 u48 48) u90 90),Z875,Z875⟩,⟨Z1794,Z6018,Z1794,Z1794⟩,⟨(R u121 Z3059 121),(R Z7168 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4659 u48 48) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5375 u42 42) u48 48) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6394 u116 116),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3443,Z7536,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4962 u14 14) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5608 u42 42) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2435,Z6744,Z2435,Z2435⟩,⟨Z3727,(R Z7774 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R Z700 u110 110),(R Z5072 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u93 Z1590 93),(R (R Z5768 u42 42) u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2682,Z6832,Z2682,Z2682⟩,(R (R Z4082 u14 14) u42 42)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5252,Z917,Z917⟩,⟨Z1834,Z6098,Z1834,Z1834⟩,⟨Z3211,(R Z7253 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z315 7),Z4704,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,(R (R Z5397 u48 48) u90 90),Z1128,Z1128⟩,⟨Z2164,(R Z6494 u28 28),Z2164,Z2164⟩,⟨Z3515,(R Z7593 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4998 u14 14) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1376,(R Z5627 u45 45),Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z6763,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3786,Z7829,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5098 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R (R Z5791 u45 45) u107 107),Z1638,Z1638⟩,⟨(R Z2848 u56 56),Z6853,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R Z5292 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨Z3323,Z7373,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5444 u42 42),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨Z3564,(R Z7628 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5027 u14 14) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5674 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2596,Z6789,Z2596,Z2596⟩,Z3833⟩,⟨⟨Z788,(R (R (R Z5148 u42 42) u84 84) u107 107),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z5827 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R Z6879 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4592 u45 45) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z996 u28 28),(R (R Z5342 u42 42) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1993 7),Z6298,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z7490,Z3384,Z3384⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1210,(R Z5482 u45 45),Z1210,Z1210⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3632,(R Z7734 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5047 u14 14) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1542 126),Z5700,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,Z6811,Z2652,Z2652⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R (R Z5172 u48 48) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u102 102),(R Z5865 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z3018,(R Z7025 u116 116),Z3018,Z3018⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z5207 u90 90),Z882,Z882⟩,⟨(R Z1815 u107 107),Z6042,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7195,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z247,(R Z4668 u48 48),Z247,Z247⟩,⟨Z1108,(R (R Z5381 u42 42) u90 90),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6418,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3470,(R Z7550 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4981 u14 14) u42 42),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1341,(R Z5612 u42 42),Z1341,Z1341⟩,⟨(R Z2448 u107 107),Z6749,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3753,Z7791,Z3753,Z3753⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5078 u42 42) u84 84) u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1595 93),(R (R Z5773 u42 42) u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6838,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4094 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4475 u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5270 u42 42) u48 48),Z924,Z924⟩,⟨Z1842,Z6122,Z1842,Z1842⟩,⟨(R (R Z3234 u61 61) u64 64),Z7268,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4732,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5403 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),(R Z6538 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3525,Z7598,Z3525,Z3525⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5013 u14 14) u42 42) u45 45),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1386,Z5641,Z1386,Z1386⟩,⟨(R u121 Z2541 121),Z6770,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3800,(R Z7842 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5119 u45 45) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),(R (R (R Z5798 u48 48) u107 107) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2858 120),Z6859,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4560 u42 42) u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z5298,Z973,Z973⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6226 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3339,Z7412,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z337 7),(R Z4925 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5453,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6638,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3572,(R Z7671 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5031 u14 14) u45 45),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1481 93),(R Z5679 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2612 u116 116),Z6794,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3858⟩,⟨⟨(R u76 Z795 76),(R (R Z5152 u42 42) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R (R Z5834 u45 45) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),Z6924,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4616 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1047 u29 29),(R Z5347 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6318,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4947 u14 14) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),(R Z5488 u48 48),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6719,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3645,(R Z7745 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z629,(R (R Z5053 u14 14) u117 117),Z629,Z629⟩,⟨Z1560,(R (R (R Z5754 u42 42) u48 48) u107 107),Z1560,Z1560⟩,⟨(R Z2661 u116 116),(R Z6816 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3935 u42 42)⟩,⟨⟨(R u65 Z843 65),(R (R Z5177 u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u102 102),Z5962,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3022 57),Z7087,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5217,Z897,Z897⟩,⟨Z1820,(R Z6062 u28 28),Z1820,Z1820⟩,⟨(R (R Z3119 u116 116) u128 128),Z7207,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z294,Z4676,Z294,Z294⟩,⟨Z1118,(R (R Z5385 u90 90) u107 107),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6442 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z470 76),(R Z4986 u14 14),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),(R (R Z5617 u45 45) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2453 u107 107),Z6753,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3763,(R Z7813 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5778 u42 42),Z1606,Z1606⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6842 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4483 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z5277 u45 45) u107 107),Z938,Z938⟩,⟨Z1846,Z6154,Z1846,Z1846⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4908 u14 14) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,(R Z6558 u28 28),Z2191,Z2191⟩,⟨Z3531,(R Z7610 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,(R (R Z5664 u42 42) u45 45),Z1390,Z1390⟩,⟨(R Z2556 u117 117),Z6779,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3806⟩,⟨⟨(R u71 Z749 71),(R (R Z5129 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5809 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6865,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4567 u42 42),Z87,Z87⟩,⟨Z980,Z5305,Z980,Z980⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6242,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3355,Z7437,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R Z4931 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5468 u42 42),Z1184,Z1184⟩,⟨Z2282,Z6658,Z2282,Z2282⟩,⟨Z3579,(R Z7693 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5036 u14 14) u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5686 u45 45),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2623,Z6799,Z2623,Z2623⟩,Z3862⟩,⟨⟨Z799,(R (R Z5160 u84 84) u107 107),Z799,Z799⟩,⟨(R Z1736 u42 42),(R Z5842 u48 48),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2957 121),Z6960,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4632 u45 45),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1072 u117 117),(R (R Z5356 u48 48) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R Z6342 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z404 1),(R Z4953 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,(R Z5495 u117 117),Z1235,Z1235⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,⟨Z3656,(R (R Z7752 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z644 93),(R Z5060 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),(R (R Z5759 u42 42) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2668,Z6822,Z2668,Z2668⟩,(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5182 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5978,Z1771,Z1771⟩,⟨(R u57 Z3032 57),Z7103,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27267 ok27267)
