import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201686040) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 15435874368) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 9371954895824997842998) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 87966836064278) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 1144008871808172043) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 1144014369366392872) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 8265060189303468556360) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 891813892429758502) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233365) (lf 10201071640) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309487) (lf 7527172396562072010796) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051105) (lf 9371981942711529554020) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 12013887651) (lf 12214255656) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1117002666804314164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 7305577262904345001996) (lf 2040039) (lf 2040039)) (lf 3227993))) (node (node (node (lf 1597579) (lf 1138752) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 8265042167208377647162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 122052099571734) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 139646432870411) (lf 1695919) (lf 1695919)) (node (lf 855785096552530086) (lf 954875276826345512) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733373595) (lf 8486511190180933402696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 882809992917844030) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 774702702281457688) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 9371900847131911159852) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589668512) (lf 1103512760522489876) (lf 140752589668512) (lf 140752589668512)) (lf 3359035)) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278210) (lf 1026940568519524404) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7315497005) (lf 7305649320498383061004) (lf 7315497005) (lf 7315497005)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150593969139103825978) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 855785095008075808) (lf 1007707) (lf 1007707))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 1144037459110920232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 9371954907919625748556) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 891817185730150462) (lf 3408153) (lf 3408153))) (node (node (lf 14966595743) (lf 6863008534118911098904) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 954863182198259764) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 134700912476192) (lf 59930162520133) (lf 59930162520133)) (lf 3195205)) (node (node (lf 127005875298467) (lf 15033172020) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 8043618185729653817398) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 81369229344788) (lf 17114718439) (lf 17114718439)) (lf 3342703))) (node (node (node (lf 106507) (lf 116553870016523) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 1144008871808172072) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 1144026463994478656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529118) (lf 792723699739787300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 1026937272601968724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855786745484361882) (lf 819749694476828716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 8412724223781565628506) (lf 123710025195727) (lf 123710025195727)) (lf 3260711)) (node (node (lf 1008894837821472912) (lf 9150485864056349065240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 1144016568389681204) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 134702925807678) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293515)) (node (node (lf 11745468587) (lf 12482773050) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9150485880549023481910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 747678907372978196) (lf 1007667) (lf 1007667)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 1138728) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 116561655005256) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 9372062982216054931510) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 90165859352598) (lf 958517) (lf 958517))) (node (node (lf 647175) (lf 112155286732811) (lf 647175) (lf 647175)) (node (lf 1387172460461588500) (lf 981886979388424232) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426767385) (lf 9371864833728054919240) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260675) (lf 999900283486847014) (lf 3260675) (lf 3260675))) (node (node (lf 10805780629) (lf 119856968712216) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866527) (lf 9150485875051465343020) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332555800609) (lf 134702523580428) (lf 53332555800609) (lf 53332555800609)) (lf 3375413)) (node (node (lf 29139809902627) (lf 13690830888) (lf 29139809902627) (lf 29139809902627)) (node (lf 56629748359235) (lf 1008918473160097844) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040009) (lf 8191020978444014092300) (lf 2040009) (lf 2040009)) (lf 3440987))) (node (node (node (lf 873787397950750852) (lf 13690830855) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632368042000) (lf 9371846811632964010042) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783927) (lf 909828290133966874) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 954863182198259723) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287311014) (lf 1144026463994478632) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999920078253867210) (lf 9150611991234194735176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 104465953390654) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 8264916047727113371672) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 9150566939844758159404) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 134703328296982) (lf 6913024067) (lf 6913024067)) (lf 3522875)) (node (node (lf 125355399856260) (lf 123156845821996) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1026943867054456884) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 828753600296828940) (lf 69826438291503) (lf 69826438291503)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 15436177510) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 51132995625029) (lf 9371981919621785370682) (lf 51132995625029) (lf 51132995625029)) (node (lf 958573) (lf 101165807829024) (lf 958573) (lf 958573))) (node (node (lf 5570224147) (lf 112159514787904) (lf 5570224147) (lf 5570224147)) (node (lf 105016045559979) (lf 819749693805723692) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 9371981929517390020684) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 999910174259544138) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 837753097870065688) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 1035927976698888244) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382426148) (lf 134701180911652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162439)) (node (node (lf 126456052375714) (lf 17046683700) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698520779) (lf 9371783759039157452854) (lf 14698520779) (lf 14698520779)) (node (lf 140203773452495) (lf 828750302298767380) (lf 140203773452495) (lf 140203773452495)) (lf 3424627))) (node (node (node (lf 1155211) (lf 139646432772107) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 112155286732840) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 1144030862041055296) (lf 16577716423) (lf 16577716423)) (node (lf 141304358887615) (lf 101166076330020) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 116558434312338) (lf 1008926172627337306) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 8486529214475047567450) (lf 15101321375) (lf 15101321375)) (lf 3424553)) (node (node (lf 1335331) (lf 9150503878454858579992) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 119852807749684) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007367) (lf 16442392656) (lf 15504007367) (lf 15504007367)) (lf 3178833)) (node (node (lf 11745452195) (lf 119859250413626) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 9150503894947532996662) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 882806691967041556) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 425995) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 126457259802696) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 981886979388473402) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 96762929217558) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 119856096297012) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 123151745286184) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 8486457146985404858440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 882796791798988838) (lf 3514795) (lf 3514795))) (node (node (lf 101165808427156) (lf 136349643374616) (lf 101165808427156) (lf 101165808427156)) (node (lf 1144019321196298414) (lf 8265060173910305767468) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12986944728738332016672) (lf 1103469879568367636) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3506485)) (node (node (lf 29139809902597) (lf 15301640232) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736546106405347334) (lf 1144026463994478644) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040681643) (lf 6051225687487578062860) (lf 16040681643) (lf 16040681643)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 14227767307) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 8265096210403906191418) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 738678305187987488) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 1144030862041055272) (lf 16644513974) (lf 16644513974)) (node (lf 999919527894007962) (lf 8412670172889455689804) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 108863999901766) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 900803493190074392) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 9371954890327439704108) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1103489671180615706) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 56628003282983) (lf 139649520484396) (lf 56628003282983) (lf 56628003282983)) (node (lf 1477229061658452036) (lf 1117018059967332404) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1958119) (lf 855785093665898508) (lf 1958119) (lf 1958119)) (lf 3424615))) (node (node (node (lf 13490135173) (lf 17046683659) (lf 13490135173) (lf 13490135173)) (node (lf 35737416622121) (lf 819749693805658152) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632900) (lf 1026930672914726976) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105565) (lf 8191210140623480274976) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 954873077803057163) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 954857684640104492) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 8412724220483030745172) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 53330676293649) (lf 954846689523925016) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 900822184887795764) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 134701315194918) (lf 15369789637) (lf 15369789637)) (lf 3293511)) (node (node (lf 1333091880732508196) (lf 112162400469046) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 981884780365217846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105521) (lf 828752501322055700) (lf 2105521) (lf 2105521)) (lf 3375481))) (node (node (node (lf 9887652990688889487364) (lf 900814488306286603) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 125351036878888) (lf 3691405331) (lf 3691405331)) (node (lf 16510501062) (lf 1026943867054456896) (lf 16510501062) (lf 16510501062)) (node (lf 1153061708849987774) (lf 891802891542118436) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84022336846697872777953286) (lf 1035951068926492768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 9150422824656682041388) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587355) (lf 9372063002007264231514) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 136347495432244) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 5903624713299868942348) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 8486457137089800208438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 891794095449096212) (lf 2007219) (lf 2007219)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 12214951990) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 119860458373196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523156041) (lf 1116994970222854202) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 107757508788246) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 125351036878859) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 954873077803057192) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 8412697192288196706376) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 855785096081817648) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 900803493189976088) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371806279240076607646) (lf 8265096202707324796972) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140752589668572) (lf 134702523645972) (lf 140752589668572) (lf 140752589668572)) (lf 3424567)) (node (node (lf 55528894275589) (lf 11543150636) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893181639) (lf 1035944469373550644) (lf 13893181639) (lf 13893181639)) (node (lf 15973564586) (lf 828750301761896460) (lf 15973564586) (lf 15973564586)) (lf 3408225))) (node (node (node (lf 1220741) (lf 14630871130) (lf 1220741) (lf 1220741)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8265123232001670463546) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 747685504442744864) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1319057) (lf 954865384912748602) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 1117012562409111592) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 8486484170782192386124) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7305793463174249873470) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 1026904284635496472) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 9372062976718496792620) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1103478676466827296) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 88858040197222780681601030) (lf 13422362676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 1144050653250650164) (lf 1646789) (lf 1646789)) (node (lf 17114718439) (lf 101164465717260) (lf 17114718439) (lf 17114718439)) (lf 3244397))) (node (node (node (lf 13422952580) (lf 102258474024971) (lf 13422952580) (lf 13422952580)) (node (lf 91880723694654925561987088) (lf 981879282806915112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400518164) (lf 981896874993221696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1810621) (lf 828753601907441700) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122323) (lf 1144024264971190283) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 1035922479140732972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451407) (lf 9150611997831264501844) (lf 69825364451407) (lf 69825364451407)) (lf 3195173)) (node (node (lf 87046201075363972919787536) (lf 7822320290746845429784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 1008908577555300404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457353)) (node (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1144014369366474806) (lf 59928551710789) (lf 59928551710789)) (node (lf 974931) (lf 738671708655091732) (lf 974931) (lf 974931)) (lf 3473785))) (node (node (node (lf 95117487743109) (lf 981879282806915079) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 100059853537320) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1117019159478976576) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067233) (lf 828759099599880230) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 981879282807078956) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587295) (lf 9150621011627589025888) (lf 17114587295) (lf 17114587295)) (lf 3391789)) (node (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 981894675969933364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 6493920523659648335884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)) (node (node (lf 59926672416781) (lf 14227767360) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 8412697182392592056374) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1071938082557263892) (lf 1859795) (lf 1859795)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 83567178874887) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 16643981376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 9371972910223507357750) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 999887084514967574) (lf 991349) (lf 991349))) (node (node (lf 918813498284261508) (lf 100059182432267) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387172460461703204) (lf 102258876825640) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 8412634141893413404744) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454868) (lf 109961363914776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911309471) (lf 7822320301741961707564) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 1103463281961631756) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 15235113123) (lf 12482723880) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1144024264971190324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 7453151215494289850380) (lf 1892553) (lf 1892553)) (lf 3342681))) (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 139651667968076) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 8412616119798322495546) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7453223280784909303834) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837191354318986) (lf 837769590141796363) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651925158) (lf 981896874993221672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 9150593976835685220424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535))) (node (node (lf 981886983952621706) (lf 7379472332187444281368) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4765294659) (lf 8265123224305089069100) (lf 4765294659) (lf 4765294659)) (node (lf 140752589652128) (lf 134700912082966) (lf 140752589652128) (lf 140752589652128)) (lf 3391803)) (node (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 1035947767908483124) (lf 1646665) (lf 1646665)) (node (lf 1639370194458083372) (lf 7453223273088327909388) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 9371954898024021098554) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 882806692772347936) (lf 1007675) (lf 1007675))) (node (node (lf 1812111379) (lf 1116994970222804999) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 1117018059967332392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853205) (lf 8486529206778466173004) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 104459510874174) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 819738699360550936) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 981884780365135924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520101) (lf 134700912541728) (lf 59930162520101) (lf 59930162520101)) (lf 3227973)) (node (node (lf 127005875364007) (lf 15301640244) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 8264979114614571089974) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 6051225691885624573972) (lf 16040911055) (lf 16040911055)) (lf 3482023))) (node (node (node (lf 221195) (lf 116557561364520) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 100059182432296) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1008922871206674496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 792723700276658212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108257235091) (lf 1035944471856726100) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 7822239236948668891180) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862875) (lf 8486511200076538052698) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 123156108132504) (lf 9371846792941266337816) (lf 123156108132504) (lf 123156108132504)) (node (lf 125907840311491) (lf 109955995140148) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667)) (node (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 9371846809433940754486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 11543085063) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 119860189937736) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 900822184887844922) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 101166210138134) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 1116994970222805032) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 8043735289215570313288) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 1071957877524906022) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 123155503644696) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200551833775) (lf 9371846803936382615596) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 134699570298892) (lf 53332287299617) (lf 53332287299617)) (lf 3391797)) (node (node (lf 55528894275619) (lf 14227767336) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151028807) (lf 1026932871938015284) (lf 56630151028807) (lf 56630151028807)) (node (lf 136354878750920) (lf 8781316788803793485836) (lf 136354878750920) (lf 136354878750920)) (lf 3490139))) (node (node (node (lf 1089541) (lf 13690830859) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 7822338323837052616762) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 84668301574170) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 981884780365135883) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 1008922871206674472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999920078253867162) (lf 9150620998433449492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 8412490000317058220056) (lf 2214846491) (lf 2214846491)) (node (lf 5570617411) (lf 8412724198492798189612) (lf 5570617411) (lf 5570617411)) (node (lf 6913024035) (lf 16442327062) (lf 6913024035) (lf 6913024035)) (lf 3309887)) (node (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1035951066443415604) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493358686254) (lf 747674509326467084) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3539301))) (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995624981) (lf 9372062984415078187066) (lf 51132995624981) (lf 51132995624981)) (node (lf 893021) (lf 101165807894560) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 125353654517824) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 94562295382060) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 9372062994310682837068) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 35736342749209) (lf 7379535382582227583000) (lf 35736342749209) (lf 35736342749209)) (node (lf 55530236715075) (lf 1116992771199516724) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 134701180977188) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211591)) (node (node (lf 126456052433063) (lf 102266795671606) (lf 126456052433063) (lf 126456052433063)) (node (lf 13893198019) (lf 900819985864589366) (lf 13893198019) (lf 13893198019)) (node (lf 2105583) (lf 720657309608706068) (lf 2105583) (lf 2105583)) (lf 3473779))) (node (node (node (lf 1269899) (lf 94561490010123) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 116553870114856) (lf 3557187603) (lf 3557187603)) (node (lf 135254830104774) (lf 1026940568519524416) (lf 135254830104774) (lf 135254830104774)) (node (lf 140203773386943) (lf 7305793448880598712356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954846693886673028) (lf 1026940568519524363) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 9371765739143089799212) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862863) (lf 9150612001129799385178) (lf 140202833862863) (lf 140202833862863)) (lf 3457321)) (node (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 123151745286196) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 134705073340504) (lf 16040911047) (lf 16040911047)) (lf 3211601)) (node (node (lf 12550791339) (lf 123157785346106) (lf 12550791339) (lf 12550791339)) (node (lf 120960038027460) (lf 9371864823832450269238) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023669) (lf 7305793440084505690132) (lf 2023669) (lf 2023669)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 136352864600136) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1008908577555349562) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 104465953177622) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 123151745187847) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 125351036977192) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 9150539933640156676168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 891803991590617126) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298398) (lf 9150503889449974857772) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 12986944727638820388896) (lf 1103472078591655956) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522869)) (node (node (lf 55528894308389) (lf 15435874344) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 981901273039798324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15235375275) (lf 6272586616372495335436) (lf 15235375275) (lf 15235375275)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 14228217940) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 8412670162993851039802) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 738678305724858400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187981) (lf 1144014369366392843) (lf 1187981) (lf 1187981)) (node (lf 136351858475160) (lf 1008926169741606952) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810525) (lf 8486457149184428113996) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 111063023091786) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 954846689523826712) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 134700509888538) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 56628540153895) (lf 12214255668) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 1144039658134208564) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 882806691430170636) (lf 2089199) (lf 2089199)) (lf 3457383))) (node (node (node (lf 13490135185) (lf 17046790270) (lf 13490135185) (lf 13490135185)) (node (lf 35737416605737) (lf 837764092583575592) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 1117002666804314176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105533) (lf 7305793446681575456800) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 1008916274136809483) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 981879282806980652) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 9150593983432754987092) (lf 69825498701915) (lf 69825498701915)) (lf 3244321)) (node (node (lf 10625612834976808763408) (lf 1116976278525181976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042054213) (lf 918836583665713204) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789605) (lf 134701583630378) (lf 15369789605) (lf 15369789605)) (lf 3342663)) (node (node (lf 162730472685604) (lf 116560447045686) (lf 162730472685604) (lf 162730472685604)) (node (lf 1679437) (lf 1008906378532094006) (lf 1679437) (lf 1679437)) (node (lf 17181819056) (lf 7305649324896429572116) (lf 17181819056) (lf 17181819056)) (lf 3408249))) (node (node (node (lf 9887797105876965343236) (lf 918828887084204043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 136347495333928) (lf 3959840803) (lf 3959840803)) (node (lf 16510599366) (lf 1117015860944044096) (lf 16510599366) (lf 16510599366)) (node (lf 1153061708313116862) (lf 891802892078989348) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10256524826167014998022) (lf 1117015862219309152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 9371783753541599313964) (lf 69823350956079) (lf 69823350956079)) (node (lf 14967070879) (lf 8486529217773582450784) (lf 14967070879) (lf 14967070879)) (lf 3244331)) (node (node (lf 11208532131) (lf 9371900836136794882072) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 139646432968756) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 6051198665889813790732) (lf 127008828350631) (lf 127008828350631)) (lf 3342673)) (node (node (lf 26941055131685) (lf 139650460008506) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960037978252) (lf 9150539923744552026166) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023651) (lf 891794095985967124) (lf 2023651) (lf 2023651)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 12482723851) (lf 1597573) (lf 1597573)) (node (lf 846773498580123788) (lf 123158993305676) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412361) (lf 7527172404258653405242) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 108857020432406) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 125353654517812) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1008916274136809512) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 9150566955237920948296) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 909828291610361904) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 954846689523728408) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 8412670155297269645356) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 1103489670777962516) (lf 123709958095008) (lf 123709958095008)) (lf 3473719)) (node (node (lf 88253503491431971867082756) (lf 100067101294636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503794375) (lf 1117009263874179124) (lf 15503794375) (lf 15503794375)) (node (lf 15168258218) (lf 720652911562194956) (lf 15168258218) (lf 15168258218)) (lf 3440993))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (node (lf 1794259) (lf 8412697184591615311930) (lf 1794259) (lf 1794259)) (node (lf 17249018041) (lf 747685504979615776) (lf 17249018041) (lf 17249018041))) (node (node (lf 1450129) (lf 981886979388424203) (lf 1450129) (lf 1450129)) (node (lf 34638576115739) (lf 1144034160575987752) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 9150566957436944203852) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 882809985938522174) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 1035911484024455192) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 837769590141796404) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 101165808132128) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 13690830900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 837769590544482358) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 891789697939456012) (lf 16040911023) (lf 16040911023)) (lf 3342701))) (node (node (node (lf 13423018116) (lf 9328656424) (lf 13423018116) (lf 13423018116)) (node (lf 11215841098488869093392) (lf 1008900880973791272) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1008918473160097856) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753864720572) (lf 747687703466000420) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 46732801155093) (lf 981896874993221643) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 1116987273641361452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913153249393756454942) (lf 9371972926716181774420) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227941)) (node (node (lf 123705863954585) (lf 8265042148516679974936) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681079912863791333380) (lf 1026922976333217844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 134703463465030) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 90067113590792198824411146) (lf 126456051843126) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7822320307239519846454) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 8191093040436098662420) (lf 974899) (lf 974899)) (lf 3506553))) (node (node (node (lf 112709673787525) (lf 981879282806915083) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824099) (lf 954863182198259752) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1144050653250650176) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105593) (lf 792724799788285990) (lf 2105593) (lf 2105593))) (node (node (lf 18143619768341) (lf 10200973336) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672815) (lf 1008900880973955116) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161129118) (lf 9371981940512506298464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440941)) (node (node (lf 11476983971) (lf 9372062965723380514840) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1008916274136809524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 828743704692031500) (lf 1892581) (lf 1892581)) (lf 3473749)) (node (node (lf 11068262641749675245580) (lf 14630469696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 8486484158687564480566) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 101165807435798) (lf 1859763) (lf 1859763)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 327687) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 17046683712) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 9150620988537844842550) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 891802890870751254) (lf 958565) (lf 958565))) (node (node (lf 918828891447050372) (lf 102258474123275) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461703188) (lf 900822184887795752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287234073) (lf 8486421118188385828936) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 101166210482214) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323049494) (lf 112160387203096) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 140200551866551) (lf 8265042159511796252716) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 1103469879031496716) (lf 53332690018337) (lf 53332690018337)) (lf 3244337)) (node (node (lf 8338730055520019054755) (lf 524328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 954875276826345524) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 666609716033650700) (lf 2040037) (lf 2040037)) (lf 3359067))) (node (node (node (lf 1597587) (lf 13422362635) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 8486403096093294919738) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783975) (lf 828753601236353050) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 900819985864507403) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311026) (lf 1026932871938015272) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245066907) (lf 9371954905720602493000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 7822194189957278826520) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033730115) (lf 8412697176895033917484) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 134701180551190) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 1117012562409111604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 738667310608580620) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 9371972912422530613306) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 891813892027105312) (lf 1007725) (lf 1007725))) (node (node (lf 5570207763) (lf 1144016568389681163) (lf 5570207763) (lf 5570207763)) (node (lf 11585104749883086422042) (lf 1144039658134208552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 9150611993433217990732) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 999903577189777470) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 9150404799263056248856) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1008906378532012084) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 1103503965234642976) (lf 59930162274341) (lf 59930162274341)) (lf 3260741)) (node (node (lf 100067236438178) (lf 15435874356) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 8412553067204515938358) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 7453178241490100633620) (lf 16040911023) (lf 16040911023)) (lf 3359091))) (node (node (node (lf 352267) (lf 119852807553035) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 102258474123304) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653250196) (lf 1026937269984591936) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544902398014) (lf 855785095276511268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108257235077) (lf 1144030862041055243) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685099180) (lf 8043600165833586163756) (lf 12685099180) (lf 12685099180)) (node (lf 15101321423) (lf 9150593986731289870426) (lf 15101321423) (lf 15101321423)) (lf 3375401)) (node (node (lf 123156108132496) (lf 7822338305145354944536) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182403) (lf 112155286831156) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 134703328460868) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391821)) (node (node (lf 11611234467) (lf 112162668904506) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 7822338321638029361206) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 7305703368091958116372) (lf 811059) (lf 811059)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 11543085067) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 918836583665762362) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 855775192826560534) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 116557561364532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 1144016568389681192) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8265096218100487585864) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 855775194034716710) (lf 3318163) (lf 3318163))) (node (node (lf 12416393365) (lf 125354526933016) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 7822338316140471222316) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 134699570364428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 29140078370853) (lf 14630469672) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027628456416746422278) (lf 1035940071326974004) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040878283) (lf 891789696731103244) (lf 16040878283) (lf 16040878283)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 13691347020) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8265060181606887161914) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 828752502127362080) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 981884783653765174) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 1026937269984591912) (lf 136901614297241) (lf 136901614297241)) (node (lf 999920078253801626) (lf 9371981927318366765128) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 107764488208452) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 9371720692151699734552) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 8486511174787770613804) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 16442392598) (lf 15504023779) (lf 15504023779)) (lf 3326271)) (node (node (lf 125355869642884) (lf 126455380754476) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101460473106039095364) (lf 1117015860944044084) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1648386740299874350) (lf 7305703363693911605260) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3359079))) (node (node (node (lf 319495) (lf 16643981323) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 954873077803057216) (lf 51133264076821) (lf 51133264076821)) (node (lf 1711434936395595868) (lf 855771895499833376) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013707411) (lf 918844280247222279) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 900814488306352172) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329612) (lf 8412697198885266473044) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3326235)) (node (node (lf 53330676293663) (lf 7822257240352062128152) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 1144014369366392884) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 134702523793446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 1035927981531652258) (lf 12214337590) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698537163) (lf 918834384642506806) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 720657310145576980) (lf 1958065) (lf 1958065)) (lf 3506547))) (node (node (node (lf 1400971) (lf 819749693805658123) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 119852807651368) (lf 3959873587) (lf 3959873587)) (node (lf 14899888326) (lf 1035947767908483136) (lf 14899888326) (lf 14899888326)) (node (lf 1153061708850118878) (lf 882795692287361060) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 116558232961156) (lf 1144034160575987723) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244511) (lf 837764092986343468) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862815) (lf 9371972930014716657754) (lf 140202833862815) (lf 140202833862815)) (lf 3522857)) (node (node (lf 2885984291) (lf 8412670144302153367576) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 125351036977204) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 666609712141336588) (lf 16040911015) (lf 16040911015)) (lf 3244369)) (node (node (lf 12550758563) (lf 125356808634426) (lf 12550758563) (lf 12550758563)) (node (lf 112713499443340) (lf 8265096208204882935862) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007267) (lf 7453367392674450538516) (lf 2007267) (lf 2007267)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 12214255623) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 139651399532616) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1026922976333267002) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 12348751894) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 123151745187851) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 139646432968744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 9371900862525073948744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 91265371340838) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 774702701744554008) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019321196232862) (lf 9371864818334892130348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025212065) (lf 1103473178103300116) (lf 123710025212065) (lf 123710025212065)) (lf 3359031)) (node (node (lf 55528088969221) (lf 16643981352) (lf 55528088969221) (lf 55528088969221)) (node (lf 113812943986883) (lf 1008922871206674484) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973761226) (lf 828747003226963980) (lf 15973761226) (lf 15973761226)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 14630469639) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9150539925943575281722) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 828753601639006240) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715085) (lf 918836583665713163) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475160) (lf 1026940568519524392) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321755) (lf 9150539935839179931724) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 111063023157322) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 981868287690702872) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9371972904725949218860) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1103472079396962336) (lf 1892579) (lf 1892579)) (lf 3440961)) (node (node (lf 56628540137507) (lf 12482723892) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 1117019159478976564) (lf 13490512069) (lf 13490512069)) (node (lf 1958095) (lf 909828289194442764) (lf 1958095) (lf 1958095)) (lf 3539303))) (node (node (node (lf 10201727108) (lf 3489988619) (lf 10201727108) (lf 10201727108)) (node (lf 35737416605713) (lf 94562295316520) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 1144024264971190336) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007261) (lf 891800692518862880) (lf 2007261) (lf 2007261))) (node (node (lf 945853788618653843) (lf 1026930675532202056) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911211163) (lf 1008900880973856812) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 9371954912317672259668) (lf 69825498701903) (lf 69825498701903)) (lf 3277089)) (node (node (lf 10625756950164884619280) (lf 1143997876692058136) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 954865381221548084) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 134701986283568) (lf 125909316706469) (lf 125909316706469)) (lf 3408201)) (node (node (lf 162730942472230) (lf 119858981978166) (lf 162730942472230) (lf 162730942472230)) (node (lf 44535388921925) (lf 1026920777310011446) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 7453223277486374420500) (lf 1007735) (lf 1007735)) (lf 3424633))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640038919) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 139646432870440) (lf 12550856883) (lf 12550856883)) (node (lf 135254830104774) (lf 1144037459110920256) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249067257) (lf 90165859713060) (lf 17249067257) (lf 17249067257))) (node (node (lf 10256632915856673923078) (lf 1144039658134208523) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956063) (lf 918828887084367916) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612367) (lf 9150612004428334268512) (lf 140202699612367) (lf 140202699612367)) (lf 3260715)) (node (node (lf 11476967587) (lf 8412724187497681911832) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 918844280247222324) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 6124985642184786214924) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 26941055082509) (lf 13422362688) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 909808493958610964) (lf 2023635) (lf 2023635)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 12483387450) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 125358016593996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 7822320309438543102010) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 108857557303318) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 126450682724359) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1026930672914726952) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350219) (lf 9371927884122838220872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260685) (lf 101166881636400) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 981868287690604568) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 8486457131592242069548) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 134700107169812) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 1144030862041055284) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 6272631652368769122316) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 1613957) (lf 15033171979) (lf 1613957) (lf 1613957)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 8486484160886587736122) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284664) (lf 7305703374689027883040) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879587985) (lf 1008908577555300359) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1026943867054456872) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 8412724216084984234060) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 882809986475393086) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 1116976278525083672) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 100059853537332) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 134702523744288) (lf 1859747) (lf 1859747)) (lf 3457347)) (node (node (lf 88859811120685952419553286) (lf 14227767348) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 7379535399074901999670) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 76971720179724) (lf 17114718415) (lf 17114718415)) (lf 3285391))) (node (node (node (lf 13423018128) (lf 112155286634507) (lf 13423018128) (lf 13423018128)) (node (lf 11879702701) (lf 1035922479140667432) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 1035940071326974016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 7453250307880231714852) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122309) (lf 1026932871938015243) (lf 46732801122309) (lf 46732801122309)) (node (lf 855787295844155546) (lf 1144008871808237612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913288357932668928030) (lf 9371981933915436531796) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162407)) (node (node (lf 123705863905425) (lf 8412616101106624823320) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342723) (lf 1035930175722176564) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365607) (lf 16443179088) (lf 61029808365607) (lf 61029808365607)) (lf 3195211)) (node (node (lf 10994466657705893576714) (lf 136351656640566) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162629) (lf 8265042165009354391606) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715)) (lf 3539321))) (node (node (node (lf 112711552868493) (lf 1008900880973791243) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 981884780365135912) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 7822338331533634011208) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018081) (lf 855785095410728998) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346069) (lf 100065759117336) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672799) (lf 1026915279751872556) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 9372063005305799114848) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 1026930672914726964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 7010429357724455305228) (lf 16711999717) (lf 16711999717)) (lf 3490133)) (node (node (lf 11068532859376786292772) (lf 15033172032) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 8486511180285328752694) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 891800691847462934) (lf 1728691) (lf 1728691)) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 327691) (lf 286727) (lf 286727)) (node (lf 103915728511147) (lf 112163608428616) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 9371981917422762115126) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 90165322481686) (lf 958549) (lf 958549))) (node (node (lf 139271) (lf 9328656436) (lf 139271) (lf 139271)) (node (lf 11363716796102272647188) (lf 954865381221548072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769369) (lf 9150503904843137646664) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 101166210547750) (lf 3252619) (lf 3252619))) (node (node (lf 1261056276323049492) (lf 116558433779736) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 140200551866543) (lf 8412616112101741101100) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 1103472078054785036) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 1351717) (lf 13422362664) (lf 1351717) (lf 1351717)) (node (lf 43435608825923) (lf 981896874993221684) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876169) (lf 666609716570521612) (lf 1876169) (lf 1876169)) (lf 3391835))) (node (node (node (lf 1597603) (lf 13422911560) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 9150485882748046737466) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089207) (lf 7453250302382673575962) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 918834384642424843) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 1117004865827602472) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 104465953325118) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 8043555118842196099096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644342851) (lf 8486484153190006341676) (lf 6644342851) (lf 6644342851)) (node (lf 6913040483) (lf 16443179030) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1144034160575987764) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 8781388846397831544844) (lf 69826438291535) (lf 69826438291535)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 139653278580836) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 9150620990736868098106) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007709) (lf 909828290536620064) (lf 1007709) (lf 1007709))) (node (node (lf 1812127763) (lf 109955995140103) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559987) (lf 1144050653250650152) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305045) (lf 9371972922318135263308) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 999903577189843006) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 9371765728147973521432) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 1026920777309929524) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604257418382426180) (lf 134702523777060) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342661)) (node (node (lf 126455515504802) (lf 16643981364) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758980291) (lf 9150422830154240180278) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 6051252713483388846100) (lf 17114718415) (lf 17114718415)) (lf 3391859))) (node (node (node (lf 614411) (lf 125351036780551) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 4295393320) (lf 3959857203) (lf 3959857203)) (node (lf 14967005383) (lf 1117009263874179136) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544365527102) (lf 882806693040783396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83572884127876) (lf 1144030862913814612) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 8412535047308448284716) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9371954915616207143002) (lf 17114603743) (lf 17114603743)) (lf 3408169)) (node (node (lf 123156108083344) (lf 8265060162915189489688) (lf 123156108083344) (lf 123156108083344)) (node (lf 117111747322053) (lf 116553870213172) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012120989734) (lf 1103512763743715396) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3490125)) (node (node (lf 12550774955) (lf 116560715481146) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 792714903646765076) (lf 679987) (lf 679987)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 425991) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 125357748158536) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 954865381221597242) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 96762392346646) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 119852807651339) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 116553870213160) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 8412670170690432434248) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 855775194571587622) (lf 3449251) (lf 3449251))) (node (node (lf 12416458905) (lf 126454038577176) (lf 12416458905) (lf 12416458905)) (node (lf 860289795624386718) (lf 8043699245025388494892) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600517664) (lf 134700106694676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473717)) (node (node (lf 55528357437477) (lf 15033172008) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878251) (lf 76971182833676) (lf 16040878251) (lf 16040878251)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 14227767303) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 139652204838996) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 9150503897146556252218) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 7305649331493499338784) (lf 2023607) (lf 2023607))) (node (node (lf 5436088337) (lf 1008906378532012043) (lf 5436088337) (lf 5436088337)) (node (lf 12416630936) (lf 1117009263874179112) (lf 12416630936) (lf 12416630936)) (node (lf 990912328639266970) (lf 9372062992111659581512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 107764488273988) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 837753097467363352) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 9150593961442522431532) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 134702523695130) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 1477229061658452038) (lf 1144037459110920244) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 13503584176538181550126) (lf 792710505600253964) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408231))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 94561490010152) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1008916274136809536) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 855771896036704288) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 918844284475113544) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 918828887084269612) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 9371927890719907987540) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 53330676293657) (lf 9371783742546483036184) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 102258876825652) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382180388) (lf 101166210834470) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3260743)) (node (node (lf 26940786663461) (lf 109963377180726) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504387) (lf 954863182198341686) (lf 14698504387) (lf 14698504387)) (node (lf 17248936113) (lf 6493992585651732906004) (lf 17248936113) (lf 17248936113)) (lf 3252619))) (node (node (node (lf 1663115) (lf 837764092583575563) (lf 1663115) (lf 1663115)) (node (lf 3691405347) (lf 123151745187880) (lf 3691405347) (lf 3691405347)) (node (lf 16510599378) (lf 1117012562409111616) (lf 16510599378) (lf 16510599378)) (node (lf 1153061708850118846) (lf 882795692824231972) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 116558434312324) (lf 1026943867054456843) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956091) (lf 8043618180232095678508) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 9371981937213971415130) (lf 14967070927) (lf 14967070927)) (lf 3162411)) (node (node (lf 6644080675) (lf 8486457120597125791768) (lf 6644080675) (lf 6644080675)) (node (lf 117111478853765) (lf 126450682822708) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 5682263784414951669772) (lf 16577781959) (lf 16577781959)) (lf 3260753)) (node (node (lf 6862972516324592599178) (lf 126456320278586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960038027404) (lf 8412670160794827784246) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007251) (lf 882786896194338836) (lf 2007251) (lf 2007251)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 846773498580123812) (lf 116561923440716) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1071978770998051014) (lf 1035930175722225722) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 891820483057057814) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 125351036878855) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503480342) (lf 918844280247222312) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357895706) (lf 8265123239698251857992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 999900283755282474) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845061103626) (lf 83566373699608) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019320927797406) (lf 8043735273822407524396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 141302345490593) (lf 1103478675661520916) (lf 141302345490593) (lf 141302345490593)) (lf 3408183)) (node (node (lf 55528894341157) (lf 17046683688) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512067) (lf 1026937269984591924) (lf 13490512067) (lf 13490512067)) (node (lf 15973761194) (lf 7453178237092054122508) (lf 15973761194) (lf 15973761194)) (lf 3375457))) (node (node (node (lf 1155205) (lf 14630469643) (lf 1155205) (lf 1155205)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9371900854828492554298) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 7305658338692754096160) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456909) (lf 954865381221548043) (lf 11879456909) (lf 11879456909)) (node (lf 16644513944) (lf 1035947767908483112) (lf 16644513944) (lf 16644513944)) (node (lf 6241869909) (lf 8412697194487219961932) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 12348751952) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 1008889885857579032) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9371981911925203976236) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1103473178908606496) (lf 15504007363) (lf 15504007363)) (lf 3506497)) (node (node (lf 56628540203047) (lf 524340) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646791) (lf 1144040757645852724) (lf 1646791) (lf 1646791)) (node (lf 1958063) (lf 101164465651724) (lf 1958063) (lf 1958063)) (lf 3195245))) (node (node (node (lf 109961364504708) (lf 9328558120) (lf 109961364504708) (lf 109961364504708)) (node (lf 35737416572945) (lf 954857684640038952) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726246480931749908) (lf 954875276826345536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 891800693055733792) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1026915279751774252) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 8486529211176512684116) (lf 69825498701855) (lf 69825498701855)) (lf 3326241)) (node (node (lf 10625756967207516225552) (lf 7527172385566955733016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 981886979388424244) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 134702926594110) (lf 15369543845) (lf 15369543845)) (lf 3424585)) (node (node (lf 162730942472228) (lf 123157516910646) (lf 162730942472228) (lf 162730942472228)) (node (lf 44535388921869) (lf 1116992771199598646) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 738671708118220820) (lf 974947) (lf 974947)) (lf 3449251))) (node (node (node (lf 9887797121270329483274) (lf 954857684640038923) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 837769590141796392) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1144039658134208576) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105599) (lf 828755801064947750) (lf 2105599) (lf 2105599))) (node (node (lf 10256632915856606773254) (lf 10200875032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 954857684640202796) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 9371972933313251541088) (lf 17114587343) (lf 17114587343)) (lf 3326251)) (node (node (lf 12013838499) (lf 8486511163792654336024) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 954873077803057204) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 6272559594774731063308) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)) (node (node (lf 59926672416805) (lf 13690830912) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465227) (lf 8265123229802647207990) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 81369766690836) (lf 2023603) (lf 2023603)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 524299) (lf 1335435) (lf 1335435)) (node (lf 846773498580074636) (lf 126457528238156) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 8043681238323460374586) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 5906235414) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 136348770959412) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 1035937872303685672) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350171) (lf 8412724213885960978504) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 882802289357127728) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 1026904284635398168) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 9150539918246993887276) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 134700107235348) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522871)) (node (node (lf 125905692565667) (lf 11543248940) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1008926169741606964) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 7010501415318493364236) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 9371927876426256826426) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 792721501253402656) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 1008908577555300363) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 1117015860944044072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 9150593979034708475980) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 891817185193279550) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1143997876691959832) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 918834384642424884) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1103489671583268896) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 14630469684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 7822257256844736544822) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718383) (lf 891794094777614356) (lf 17114718383) (lf 17114718383)) (lf 3309935))) (node (node (node (lf 1138699) (lf 116553870016519) (lf 1138699) (lf 1138699)) (node (lf 11879686289) (lf 1116987273641295912) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 1117004865827602496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 828759099465662500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836929063844724740) (lf 1026937269984591883) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846779546229620890) (lf 6863008545114027376684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321435) (lf 9372062998708729348180) (lf 15101321435) (lf 15101321435)) (lf 3227943)) (node (node (lf 88521290481808) (lf 8486403077401597247512) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111478853827) (lf 1116994970222805044) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 16443179096) (lf 61029808136231) (lf 61029808136231)) (lf 3244363)) (node (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 8412616117599299239990) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 7305658332095684329492) (lf 1007699) (lf 1007699)) (lf 3187075))) (node (node (node (lf 112711552835717) (lf 1026915279751708683) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598262853778) (lf 1026920777309929512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972287513) (lf 8043699260418551283784) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105569) (lf 882806693175001126) (lf 2105569) (lf 2105569))) (node (node (lf 48930482233367) (lf 102264782405656) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 1144008871808335916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690051161) (lf 9150621013826612281444) (lf 53332690051161) (lf 53332690051161)) (lf 3522861)) (node (node (lf 15235080355) (lf 426024) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 1035937872303685684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 7231790286609372577804) (lf 15504023753) (lf 15504023753)) (lf 3539285)) (node (node (lf 11068532859376786292748) (lf 15301640256) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214727) (lf 9150593966940080570422) (lf 5302214727) (lf 5302214727)) (node (lf 1108019663920054450) (lf 87966299193366) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 10200743947))))))
set_option maxRecDepth 524288 in
private def p31865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc3a347938f261efa3c8c7bd0f211b563de86d48e7b1f8439e47418fc21d0236cc7e10db119363f7864c8f9b1fb432647cb8fca19323e2c7eb0c991eee3f4864c8bd31f342f447b98f9617a23dbc7c50bd1168e3dd85a28e7b1edc2d146898f72168a197c73d065d004e34480128d0b1a1400946818d02004a7f1c12b1fc53f96059803700a93e563048f949eb318847ac4f2580da3c921e8c06f07a10216034808483df01b40f74ee380da3b8a22fc60f08bd020e0348082810301a404045598c1a1562232c60f08c91186307846088bb183c22e44638c1e118a31ec60b0c793b560358ed4824301ac090411f80d6047a092c06b02493bce01d8ef29fc7018c06181169fc314ec01446fd8e1e1f0c37e4fdf8cfe146278bc4fb0deb10ec25746738cee19ca365c6f50d951cae3c9872a8ec71cbc3b146e380763c5a345c0130d161b8a7eec0c101f603c27edc1410a313f662b681c68d4f0e6c238408d811a1a9c3de879109b53f5e01d80589fab02d40af4fd3806e160c02c4fd18d4e02327e7c03b1df13f361db80589f0f3e1c03a4fc393960bc44f046b38f7a1aca0a9c31b02a51a860468fc30d411d763f0875c9f9701b411b80a29f93097c0514fc78472028a7e2c0b50a453f0e3ef876908451aae355808c9f83197c17f4fb78a0e3eda7dfc6a1011906b60d681ba8f8f1f9c3e385e894ef0bbc53b4fbd85de277a7b5c507084d05660468f6b02b13dee35c86c88d07004c0468f7b0d051d0e3e787428ea71cbc3a94f879f0e02327ddc041041a3ee60ba81a28d471a8c0464eef811a3bbc2104fb7811a109c777ceef0d410af67d2832083b70af40ed4fb584760c527d9c06503b53e763018f9c9f63094c1904faf85de0c727d6c41b0a193eae3fa87238fce1c8a7d4c6b90da51bd63de86f49f4f1dcc397869e9f4b1f5439a468b8f261a2a7d1c6351f4319343e987e70fc93e7e38786eb8f861baa31bc603085a120425b86368d231a443be4f9d8c2618d27cdc7f50f0f1f9c3c34f99899e11ba3eac7d70fa91aa6354808c8eef1f9c3bb4f978c12099c1424f9584ce0a0a7c9c26d05ee0b027c1c0b51f051fc63f987f11ea53d6e30182671eb53e4620a84fa9f0302cc7c04f698122025c7b44f8d8c12099c7c646f183ba02347bd86f08ddf1f7c37746df8f9e1b7a7c7c0b902bd03ce02580f28d0f012c3434f8d85063cec16047218fe61c827b6c60905063d4431a47038de21c0c12d4f0d80723c3234cc7e10d313b967b6825a8d2b17a43268ee50f89199634a86649f17180c34a8f529f131f843784f878d421f7c34b4f8180d23e02352c6a501191d363e7874c8d1b1a3412d425980e2096434c87038fc21c0a7c2cf8501191c1e383808c8d731f3c35c4f858d721f3c35247078d4e3c240784687811a1a9434386b901ed1a3634687069f0701a47b446b58fbe1ad27c0c03701013dd60258f749eff1ef43654f7d848a0a9a363c7e10d8d1d263ef87489ef71f843514f798d9e05527b5cf6b0d9d3dde04882609eeb031c7b9c08d0d4a1a1c35c80f28d771aec3de86e09ee31b44357c7e10d5d3dbe34686e2835b1b8c046868d0d5106960d280190359048e03581229edb02343808f6b8fbe1a827b4c03f01013d9e048809306313d9630986631ec73b643194f618036009c0d146958fe21a543f1c7e30c99049e03581269ebf0e142384edb8c263b6a189c4110a310c46189809d06213d7633b85b90cdd1c7e307836709961172349c6930e3d3d6e16087210d2a1f4431a4f3b9e761c827acc60f0c793d5e0be817f0bfd18de229877d0c6e1a4634887da9eab18543194f538c263cfa796cf2d0e413d463e9870b8fce1c2a347c7d50d1e1cd418e4f4f849a0c727a6c79d0d221cdc18f4f4b9e0200a20d3c1750082069a7a4c61b0cc93d1e0a7831e9e8b0c7c1498f438e621c563f987149e8314343bb87e70f313cfe31f86648e1b1c3418f868f0e693cf63f88f3b8fe61c2279cc2851e071934781870c8f931f242f447798fae1de279bc61f0cdd1b0e34886c29e6b01140d34f338f161e7c3934f318eea1e163f987849e5f1e14796c7f30fa13cae05e82609e531a3c38c82929e4f1f5c3864f25848207ba791c4cb06e20faa790c4c507920faa78fc50d0f371f543eb879a9e3b186c17882909e37005c012837a9e3305dc0ba82de9e2f02ec02a4eed86723bb278ac0e7004606a236ec25b0dba1f7c3804f1385c60b7a788c091012a13ec31384709e1f18ac1d04f0d8172042402b4f0b8e9e3c263de86ba8adf0e842b4856f0bfd22e603682df11713c1e302854f1e0b19343d28f038fae1fa2780c17702f217fa236c62b08da102c1d04eff882a028a77ec4c907dd3bee2f985f908dd3be605c810f00a91e3e3ef878e82cf13241f9416382ce02440b14ef78c16187c31e4ef5813a0592779c0bb00b13bc61dc80589ddf1f7c3b44eed80de102c1e8447388e617d42364eeb8c9a0c743f287e70e653ba630b84870c6d3b9e249864d0f0a3b963f987e29dc705ec0f74ee18c0618d42a487d30f471f9c3d141fd83fa193437e87c30fd53b7e264865a9dbb12d424a4edb8c6a198c76cc7d11daf1fcc3f84ed581a60482769c603090618e2768c6030c2e18da767c437087200a2766c64304da0ba415f41cd82f608fc0e64ecb83660742319c6030c65) (ReplayFast.packedGroup 6 0x40ca885c14305aa047a884c6190cc5441e05e9105827e028a881c0bd2203050405150ff846e081487ec17503dd43ee3f887d088d310f4234833d0bfd43e61eb83d51afd43de157863c852f104c336428f851e176c14b50f58266031c08b50f384760c3a878c79d0f993fde01a8ff6a1df01b412080a2a1db03040638d6ea1d71ccc18f4f7380963dca364c1331ed61b2408b50e98cf219b2873c4e70621439629b862d0bfd438e03e821aa1c3088c0b681f303b9437e0508095038e006402c438388160e0a7c2c12d1f0a03d286ec14305aa090418750db9e4e1cd286cc2f71da23b6479f50d79dae198286ac5270a91434e39787a0a1a31e743fd50cf898e196a866c4c708b903be065811e81d303bc00b80e8a1970d1422850c984820c5a863c43508b90e0e19c83a0850f0a1c2f2854c86f30de400d8382a18b19ec32d50c384ca43063898282a17f1df43e650bd89a612d428750bb898610d422f50b99dae42ba85bc63f0f3d42d63bb87a30a8e178c22843e3897e0d541f150b3886a118a858c2ef0585429e26286130a5e0f2425490a70b2942be2d28660a15b18bc23a50ab88661182854c67f0a45429e2d284cf0cc1429613282f10525428e219845ea1430dc42ac509f8792411284ec7251e4e3e5a84dc62f054942660f38f12a12f14bc2ca509585ce0b6a849c4c5079212a2848c7990a19423e317846ea11b098c142508b89a6125a844c77d0fb618ca843c06300ce417c2168789210b1de422950838c2618ca840c241062941fe3e98632a0fb053c2895079a0f20a1283dc5330a6200a283cc5db0c6541de21d84aaa0eb09747e4507385c6196a82fc4b720bd41c62df80a2a0df3e9418f506d85ce0c7a835c1e70b2d41a60f382d8a0cf16cc337506584ce0b12831cfa10c6541863c487d50c65417e2168498a0bb01a405a80a2a0b7005c0d150598cb20faa82bc4c5095d4156021808280e300b402580a700e21f5c34bc6b50d2d414e29a8594a0a302a41ed80310fd9413e01b8082a09b13bc825c43b095114862528ed48a371484328851aa09302ec778c03d1de1411e09b828d01e1411621d84c109be12a2821c0cb027a047a03ac0ab00620f7c03a46bd823e048c06984a88d1b1a3435e504183e63d927f0c53d1fc140fe05e815ea07b18a4336503b867a0cec2ff50398866117281bc7b70f12124a81ac42d092540ce1d983a0a0630fec3ad502f8c4e19e42738670a05b3d0c18e502b8b8e19b2814c0bb1fe5409e2da8598a04b16cc2cc4ff380723fca811c3fd0d4140860a3830ea03f132c32d501d862e09d416f4eff828e3bfa009c1550daa004a80dc5350b351c7e219871ea033142c210501786460e3280ac5b50145404e2ad83a08da3055403986990da13bfe1248efea02314bc2cd500f8d621a6a806c6af01c1402e13382bea0133e5479d82bea00f0f7c03950058996117a801c02703514006141870b0e660c727ffc50b02a93ff678081a89ff703cc78480128007000c1c64ff99f5203ca7bcc75b1ef11c0e05887029fef113c0704ff5815a1c0a7f9c10d00a93dee0798f7b02313fa67f4830e9fe33c040d54fef88263fb619883a09fd70c4418786271fd309243364fe78c4e19b27eec133018e03ca7dfc1a302f2166a334c2490cd20c527c9c76908413e363358249062d1c0e11187029f173c142a64f8786620dfa7b5c6b901e53d96111816d0e071c0c0ee4f5b8c9a1ce418f4335866e0cd42ff4f49849219a418b4ef78cea3bda78ac6790c4e139c3364edd85223b6e38a8708917302e408487f3807201523f7c7cd0f3a143212cc225039e02a401781f504b11b863708f0901ed0aa631782aa85430a842fb82a884b3018412c47ed80c23e1a0d6c04d0359199631f86648fd7185c7ad446d88da11ba0edc06503b51fa61fd8f6a8fcf18fc7c547e58c7e3b6a3f0c06b11711f7e0228f148faf04b47ee47cf8c863e323e5c6431f251f2602281a28f8718fc7b247c18c7e3d2224dc6410935125e320849689271904249454b8c0a152a2a6c6050a99045e0318116837301340dc407580c201d20eec06503b904660318118871f013c1c7407180c201c21dfc067077d0e36027838c8727013c1c94391809e0e420dfc04d037d06ee02681ba837b01340de40f7809603da07ac04b01e903c602580f0877b019c1de407380c201ca03bc06100ed0a1e3048286850b182414242898c120a2222ac60708a91166303845888af181c22b44538c0e114a141c609050518d630186348cc318fc33042bf8c860afa24cc6410931125632084948f7f190476e42c58c860b12161c64305850b0632182c08c73180c31c44518c0e1142331c63f0cc5199e31f86668a9f18142a745478c0a151a2a4c6050a911ede3eb87c88f631f5c3d847578fae1d5a38cc7d70e311ba63eb86e88f4b1f5c3d2479f8fce1f2a3b2c7e70ec91be63f386f88d0b1f3c34247818f9e1e0236dc7cf0db51ac63e786b08eb71f7c7df46818fbe1a0239dc7df0eb51ce639d87388e531cec39447138e761c4a37fc73b0dfd1bb639d86ec8d8b1cec362479d8f3e1e723c5c79f0f151df63cf877c8ecf1e7c3b3432f8f860cba3d9c7c30f651d663e187588f4f1f0c3d347ad8fe61eda397c7f30f59168e39785a28f7b1cbc3e047958e5e1e523c1c72f0f051dce39787728e8f)) (q (ReplayFast.packedGroup 6 0x4a1e31f861320c53e867d08638a50b184c30b8b4ca507350c2838d6aa5030ac46af527f88ee11e45c0527d8faa420a49ec47908f624f23b0c4030ec1465e2439196a1b3186c86c47eb8c861faa90fc0a7243d46d605c91b4a4f710ec84743e186a20f8293cc0bd02c9454e09e9152a29b12dc8a64767898a1d9a8c4c60f2311401e0559006a20f08ec883512b8cf244aa364c0c70d91422e25a908a83b708b40ed47e9815e1fa23f2c6030fc90a660be8298877b0fdc1de5239828a48e290cc145243148be05b922ea4ef0bc43e04f8d828e3e32843c4b7210d3f4e0598fd28faf012c3eb4fcd81763f32774c6031dd1034e0a280d2a4eb19f489152738cee462a8cdc037233514860a285209e6f19d479b4ee3847e3b8a938c58311b149be031806520c949b620a8243014549ae2fb82d8a4d3065c10052678f4a1522932c4df0a31498e21a90cca4c3063c2cf90d4a4bf08e40e5525d831e167c0e990d524b71e8c37352598046005c0d442998532072292bc173039149562fe82a6a4a710540a3866b09f54946313843b09e211aa927c4f120ed493633c8670a49701140765249896e12fc50c5247898e117a54bc62f054d12961aa8353152d034e06984a48d771aec07a524582d608c40dc504f8166413a921c435095503be0a280eea48302ac1fe87eca47f17fc19a923d8a7200a27b1c6131ec50ef619283d5077948ee2b591aaa07b0c5481e830ea473103425384faa46f14ec1e38594a46b48d491b8999032626aa91bc18d031e270a91ac97d1322065c4bf5153a2a60482919c01b01cd48c60f38216a45f0824916c04301011d061d583df006202ac1fc832323621d2c3a687410eda0d6423d8420a457018c06381330d0501d619183f900ea1a6c3a6838ca45300f41dc8056a44f16742a3518d8c2a149c8c686348d2b099434a52258a4e18d43e987a30f8e19142a352238996118a910c4b7085a11427b1cf630cc1487e01686d09e8b05ac7a2521d81ae456290dc68f0c7143c68788512a433129c0905211825a484290bc1a30ab1485633b866c9ff3055409680c11ff1484e14590dca01b403435b5211815a3dca907c6770cb548362fa85fd0555482e0969209818203ca903c13901e5481626283eea4070bbc8f74f6b81823daa900c02d014e01ca8ffc02d01c1403e01680a7201d47f62fc8462a3f7132c23251f98fba18e2212c6ab0ee61092348c6910c7147de389828888eb17dc23a41ad82e206b28fac59f032e0a248f9d15d0a9d44563179114a3e3076476651efa1f63e728f6c1f51dc93d160e78f44a3d710cc86651e9a232456a8a5c4b7229545968b28f96a3cf132c81c51e58bb60a128f1c7d30e16456a8f0c6330f5a1f428efc74f0e9a3c24352800901e547762fc85f308e1476e2938546a3b31c2c14451d78996428a8eac60d0cb5474e3098660a3a30f242ca51cf851a08c47c251cd85de3d4a7bac1331ee9472e3e991c98e160a0a8e3c1931f29403e039900f01c1471625d850ea2ef167c8bb51c381b61162800c265200147068ae8282a37f0b9c15550d7886611c2370c6e1037d1e5e86b8796a37b0bc43e091bb863a46e639c87fca36f45147cb51b580b2017400a815b01453d1611281ac826b04cc09a8f44a3670b8c16d51b186460e9c1c651af82d608cc0dd51ad806e02cc02b475f8e861d7a8d5c413074146a633b902aa34f0f9c8d2c33307a10c6604984f10631468e314866e894b12940934761877e16ac3c987609f8304ec11a8fc0a343012c09c86a8a33f02d4040519d894e3bb21e0c4c5078241327bdc133018e03ec7bd519b816601628abd1570b5546661bb80450ab1465e0a79195a0de18e28c9c4e70cf21462799c5350bb617648298597077607642498f33057d46464e1890d01b628a28c7c1c7003e028a8c6c7d30f46151a8c5c5b90c4a19b28c4c433230f18bc2ff51818b3a46028c2c03900b50a1e1a9828708aa178c2f3854d22ba0a12143c77b0efe1e9c3898286a29317642ed9148a30710ec254838308e946061a885468ecf0f241f843e18a4e16742a383e10ece1ea28bfc52f03c2165a8bec4b509a6124a8bdc59f031e094c101517985e20c7a042c0430109406e037806d20353c0e3048f029ebb18947ae5177831e153a8bac3290d0545ce878850ea2e313248a7516f8bd245b63be8450a2d701bc0369010a2d316943315167850a459638987dd0c65458e034801500da007c0d4821ca2c301a4036821aa2bf15248aec7a70e1d456e13282848d4f18ac3535159898e428a8abc7930d51455612685d2a2a713040b04f039e063e528a8c7d30e163e528a7c06f00d20fba8a6c47b229710b4229514380de01ac2619142a293114c8a3c285228b1c4c3bf5143886a12ba8a0c67b224544fe3e287a70a8d44f629685fea277087489cc015003e06a289bc293225a18d289ac6430f3d44ce037806d204944be30b912ea2631c8c38b4f299e521fda897c2930c6644b634987dca257139c28e512980de01ac37a51278c2e449614291198e264462891c6210c7944863db87f6a10b42143dd511fa17e114288ec5b30ba5446e3d1879f0bba152288cc7dd0c69445e11f817b038d2a665568aa106a22a6288ac43308ba11bc23884112065444e208856ea2231f8c39082bea21f06040c185fea21b05cc0e350338662) (ReplayFast.packedGroup 6 0x4f82a03c2af224550162378471082213eaa01c4851925500621e92dca7ff10f41cb8342a50f180c9435091896a424424953fd887a17fa9fdc34f083a11dc7a0cf41244145363c487792441451e06d9147229943c620e90f0a7f30d1491053f785360b62864c2df21920b6a9fac25323794fce3cf87f50cc14fc63cf87f50ccd4fbe06d914ca7db099479c535189024d42340c6810e7e0d6a9f5c4cf0ce14fa60a78320a113185c84492209e3f3c7c31947bf885a1efa1bdc019004e0dea9f3c5d9223d44f6306913c9947328c4b0527f88f211f4240895a994711ec23f8ca299ab33542418c9498c72ffc23b8be097db2fb46314c4d8c2a2eda5cdc25306392dee5bd8b81175a11dc5cd4b7b96f649fc2418b7696f72dec23e8b9497db120c626497197da11f45ee496192f2258423b8970a7cb4f8c16c4c078c26185c30a8c069d8f0b6c16e806d27c53b16035806d05b939467638ec50a163942763c5050a063932727ce4f1d86141c76353e384f609f40144f398c123ce29f0c67521ed4f7e16c858f0bfd4f76306920ea7b7184c8b350f1890a43c29ebc42b0bce4f5a8ddd1bb0cc54f660c68282a7af4b4c23153d59e02068a9e9c275060a0b629e8c18d26354bee30b92faa6af19049ab523f8c4a48fa9e7c02904f648fa993c675264d4f367ce93cb9dc21f4c2f291c8a793176c8e053c781ae428a863c1970326296a672c4c3218d32fe67284b9096a32fa672cce5097a32ea9e2c4d324ed4f0e31693c18a7217fa9dfc4cb08b94ef60cb819314bd4eee51f84b5146d4ee63018fa0a76f270425a89bea76b10742864fa38c063e8a9d9c19714b14ec652084b514714ebe4fd84b513f94eb6129868ea757180c8314fdf898e3f7a9d4c5fb05b14e9e13a9188a74b130c21a845d21764e8e19993a1808e0df29cdc61327354e7e25e8a3ca73b4bec9cdc61514953326309861519914e660a78910a72f063455e5395a2be0a229c9c27506020b629c8ca21097a28fa7a2c0ad1e894e3e1788ed125aa1f442808ed70f814e3651d84bd14394e2e06b90baa713185c7d15387897a27da9c2ca41097a288a9c1c9c1097a26ea9c0c4c3086a4dfe024804508c542567a981132129430e30490c2a6fb0bc4775537b84a63baa9bcc4b9142d4dde304879ea69b065c9a6536fa6de28929bac24d0d1f1a3c31a53738c2a3e8a9b8cf1f21054dbe25a8a26a0030bc4800536d8b3e1e7a798c4b71e6145b68b687a8a6d7196409082dea6d3065c0c98a549e630d547985367896e12fc65b5365896e12fc5c35363838a15e29b0c0db08a54d7e23b835308a14d763d28734a6b712dc51c53598c2a4bea9abc42d223d478613291e0a6ab176c1415353896e12ec518535181b64522983c479260d4d3e2648518a03b048480e82dca69b06345564459a28e11629a5c19314c14d2625d89d6a68f1cbc3e853458b3e065c2939328a687149c30a8ee0a683099430e87aca67f18545a4533d88f22eaa99dc2e71e9d4ce631f861325f543c60a790f0a66f11e4506533584ea18b41535333887642b289ec62f2279447e303911ea663036c48151cba3963b42997c4bb13811b163bf86c5020d4cb62ed8634a65718ac1cd846aa653457c98d53278c3e19b2992c6150c694c8e12693218b4a174a98fc47925f54c760cb931b84ca0a0a8fbd1f70c990d06013801b06814c663dd87a5244d485e0a4851ea187430c326434186820ccc90b53178ab24c562c3837aa6274c4450b84bd144d4c4625f84bb14354c3e0208082a60b0994982530d85e23d6a985c24d042d4c261aa9226a51711e48a4d14925154c1e3038fa0a60b061c1415303881e174a980c19321a90f8620e83e0a5ff1c44389877d0c9a177c22b52fd8b3a4632944d28908ad4bee3049062a5f33b0c76083a51d794076090901ca4d749ac33852f784ea0c0c16c52f59e264bce16c814302414bc67828548a39709948e552ef8492174a976c07f04354bae937881aa5d318ac2ff52e78ba2087a972c2070ba54b8e265837108b94b8604f8316a5bf176479f479b8a1e1e6c31952db80de4b6c22e52dd8c4e17fa96dc3330052032c22f52d98196039a96bc6030c0a2ec2821d0430a394b56178929ea1231e1c84852d381ae0a12968c0db050918de3098636a59f182c33e865aa59b10f401442bd857a18ca31bc0db0c6d4b2e30d82f10cc54b2630b8634a58f41d42e94f3b9e76402a796c2ef1f3a3cb48054f519f2e3d447ce529da53a1fda962cf3d0cc54a2e31987d30e161ddc94552c38bce114a960d1cb0c714a5e31f9296a57f1f4c31c51e58f3e1eec3e98f2723ca18d285fd0bf08ad4af618182a4a5771c2414152b981b6244a95bc5f90be611aa95ac42d22f93cbe216917d0c263cba959c43f0bfd3cc6216905f1e621142958c2e723dd4abe06d8900a55b17e406a52ab81621a82954c4d323dd4a9e7938788a18b182c86252a5803606a228fc67f0a3d3cbe7978634a5471e6c31c5065a0ca3cec7ca52a1a0ea087a87dd0fb0c65478e8f18ed0a53f41bc768529d8faa3e7294dc6030c0e2e6a94cc13d01454a5e3cf87d31f393e160258f84a52b036c485529388ee11e4509529188ee11e4654528f88b24514144528d829e23ea941c0cb01d91fae17487ea9a8b4a0c281850b1a8949f693e8724a517114c944c5e70509))) (q (q (ReplayFast.packedGroup 6 0x24a6a89892908f22492a89c48709022c62a88d3030b6a1652a87c43f08e12f7630d8bdc9e53186c79487c0aa1b0fe48d8550b80da08fc051550987fe0ca41c65507818604ac08c418383de060c2ca40f7827203daa82c323074e540e2278358aa03480434b87d6a9ff14bc2cb445388a61ccaa7ec5b30b2d490e2619242a7d74fac28754fb85ce4faaa7cc53520d553de25d928aa7b7099c9ed4f3d9e7a3e5aa7ad277237251eaa79c2e929d553c625e879e8a231f7439c87db0f3a054428894ef81620c82a76c3bb0b29114e39194ea819303240608452a9d7099c16054e984da0a42a73c1130f951e6e25d84790f355396965945f1e394f5e385864304ce1eb43cf84b327ad538e13682e9052153862d99096a0d30b8c83454dfa0d6079c9d4536f855617f423852458aea31e2345c16b0d164912905c0fb24150c1e33b8306a6a74d4c9b7523185c648c2a59c4c1296530fe31f8c3ea5af182496b54158c4619f4a0a46958c121a52912c6052449473e02691ce8e0f012c3834135825604d28efc04b23bd53760318f74a9b700ec7a5536d8c0a4db2868c50d21a23cfa88dc6052235536625c87baa0e3131c8c9506fa0de18d22dec5bd20e1535e27591a8a9ab08f4881540da81a51eaa69c4d30f81534601e805a9dc7165c771857884b33a747348db904b23a1aa67c06900de0fc2a66c06b00de12baa65c38307d5532623894c7a90211ba831cb1f20c5531684794c38bfa426a9abc4b726ad53061778b50a97f18bc23854bd8bf617cc1524c63899e14724a0c2ef128125c64b88c62a8fb51f463d54878a66521aa5dc52f0ab14ff631793fca97304fc86452c585de4b147ca54b78b6e08dc2e954b58b6e165aa59c4df20ed4d969b28b9309722e12a58c267293952be90e8f96832306447ca4c3f8c82190c61f54ad86ca10dc23154ab8b62165aa54c5db1e7d529e0f9900aa94b076480552b38c564acaa51c06b00da0b7aa3cc2ef28f1522e037948aa94313ec91c949f828e0b6a56fc2f105de2b7aa4ec2ef0581526e25d8512a933043415b5497811e02641305495963e461e21d9186a9273c5c256548d8142523211bc237047a165a74cc23703dd399674c8db103ea3992a48c25303ad3dde04e8f76a91f173484b548d812a0982803c031200d416e011905aa9170ccc014548986664c0c1e8546d87a210342394c21a8da308423e8c30a8db11e4a3654878032009c98b472d8b5a1ef4396548581e600243ad4bdb89a6512a19fc33f07a125c64b8848317b51c363868282980b3cfc3e08c04891f1c8c3e3848f05814a6e304929aa90709140e3548188220e82a3fc61b214951f662582e9181151ee177831ea8f32e6c86d8f94a8ef14bc84b859b02ea337aa31c3c507d53b6e063921097bb4c6c76d90a497b72f6c5ee847917c12aa62d08aa8a1e318b458f85fe97af518c5eb4bbd85de2ef2646ca81151a0ba454a4a79897a43c253bcc8d14ee29e2a3accdf212d51ce0c6947184a607eaa37c18d03a151b62418c1ca8d706347ca5469828e11caa33cab124422aeaa01c09301220c52831c62f2565337e2cd85b703dd2c0e58284791605334e3018c0720c52c7e13b8cd296132c245978477163d334e13c8028991b0bc417b8a8298f3091c0e3495b92b625642438c8c92b7120423c895a988f19843338619188e0bbc63c4bd798320bdc5eb4ca39d4e142c720496199462584a018cd2988318bc21f82790bfd2f063318bc10cc130d66208c3508ee309a66ac4cf2895329666f8ca519a92f0696582ef1786134c5e04c6784ce4b02631cc6317e5313e23c8bbe97db2fb46298c6708ee31ca5f6cbed08fa11e46274cdf995e337c23b8cfc994b11f423c8ca4980b18646025461a596518433154659d523a7418d8e4a981f0bbc15f494f85d2253a19ac27f06692f3e60782f7179d518e178946185de2f1aa2fc7190fed517606680cf0bfd516e09f8314a8b310f41a14f3b9f2a0bbc79d545784ce09945e15455a2a23e72a0cd4192595514e136945183663c72848c4d32121513e55f81b319f1313631a8f9d1899513659e82f7169d512e94e91d2a893133c28c5395832e4e52491d44908fa120449154499606122449254478502115a8f9d1f305054f360cb93cca88b024c0488316a887301c319544184760c5aa1fc3051eb950f6182902ea8770bc418e543186aa50c2a1cc4e724e550de5c2835116ed504ea098202a86b46e43315433899e147a90bc4cf242d50c61a98c86a85f0d54a174307860e16fc337542f86a631faa16c26508be035c79c53c9a792152291ec62b0bfe14de29b923ca8570d84231454d8b3e1532a14c42d212b1f4c3e887871dae425424a50fb8c2643ea2a6c605032e1eec3d28f2705120a0c06b85e50a9a118aa13c0491fe150961dd8492a847099430d87b69f4311e425d86051f41508633b866ea83f13dc336541d8cee468a8f0c61723c14b4613292d0a697065c9a553b383264eca9a5d34b15b94b0e08082888ef311ec06d87bb1e721de4961454d868a15323cbc7970a1d506e93b94199e7a4c6aa0bc6090cca176c79c5415855a18f2a09c6ff0f55245e0c78916a82311dc1a992208f7f0d4c3df540f9e8e503686d8284a81706cc2b14395872a0d0a8a6c4f7073211ca3dfd14d0f7d50268af8282a0db053c83653e18c3e) (ReplayFast.packedGroup 6 0x1f844318a568bdb17b4327860f11ce25923f0c5ed0be2195c327860f2ad61f844b2496f8c0255da49fc60d0c16183c49f8cd903262aba49fc91b0c1a17c432b860f10c6064c4708c6519b6028c8f782e705de24fc61948638be2195c3078863151e2ac405191ef05ce0bbc543893f83be0b62300c5eb0bde11bc273888d0d5e05243068447089a25bc1409235127e2b543008f9c95ab291c0c989968c031f7439c87d3099e183432b86010c7e184c8f792970f8e0b9c2a189ff2a8a51ec4f6496f8d5e0aec2f585ef08de11c4208815d02b617b4327896f0d5e0aec2f585ef08de139c446844d088e137c267847102ba056c30685f10cae2b545238a331f3a4254a2a89ec95ab4f242ce8ad522e220b256ac4110bda193c4b249778c2e446498d488d8d5e0aec0ae860b111a0ac432a85eb0bde11c41db919b00b200f46ac83f3089e2e5a446c6af057605740ad81490bd617bc23784e709be26dc2f585ef08de11c420885ed0c9e22344b7d57312cb52dc051488d8bd617bc23784cf08e210442f886570c1e25944468b9d014647bc17782e716aa07ac16c49658bd617bc23784cf08e21044223844d08fa25941cd8c4d0fba1ce42f585f10c9e0c8418f824d05ce0aac8c782470ba525962f8865717062de47ce91ef212a53024afca6f1752063c56a49598092400c1bf49198aca2464147494da18e4e5c595493f8c1655fc49dc193132924be2f28282923724bc306860f1236295a497c60d0c1e4d3248cc6930f691abe35785eb0bde2464491c3b708e1246632a864f0a461e0e3059293147e11f450646af8caa18342f5860b0c1e17bc357878308e20edc8cd858b1a0a15c469b8919209234fc6a083f307560f7c63e49199a0a061c32b860f1a72087c0fa81cf14ad1e0eac986af1232142c6958033057603e4060900d24151abe15d80f9125e248c69280c124161adc35f86af0f0624ec8cd91ff1a0d24ee1d1848b0a163522491c60d007606a40ba81a5124624c249ac60d007606a40ba81a50cae466c779821a926317ac2f78470925f18342f585ef1a6a069401d81a902ea249623889238cae0edc7e6919b0435246e0c98b1a85770aec07e81011a4602e4abc815e923318343078cd11556064c5ca42bb8576182c48842bb8c1a17c432b860b0c1e2464499893d127224dc2278447089a11f4ac58931127e563c30984cf09be24d42c1893b1f3a47bc91287d3212a1e1c49782bb09292466ac889190c1e246c0c9865512460d14492896f0b0625641a889651fa60fca492c5ed0be2195c3078615264a4d0c7b687d10b3e099c76b8925129a41ac0f385a50b660b644b982e72211248e307891b0326248c4b786152b0e179c7b649238c1e246c2f6858312b2120c4b5958b12e655ac9e6894d2956249248cc47d088e113cac885ed0c1e25dcac689192b0e55ac9e6895f1296248ca55c1e7295525deac89595088e113cac3858312ed565622684472b2217c432b958b2b1e133c26f88f712262424ab58f9d212a23faac9c65521515646306860f2321563e32a864f0a315636307895b2b16258a83fc59f20fd562e32a9192ab130e1423555878a4e185431a92250fa60a043d1854aab0b051c87741bb844a06eaac1c6992401560603e821eaaff18343058a44a41304dc904557d8a4e44faa5ac15b09d21472a1bc5ed29692e5e306860f286e2e5a837c61720dd55ee27b91a8986b308461a55798bd617bc0a0846eaaef182c3078a2c92ef11e42408976aaeb28b406d89c6aae7182c427557182ba148aa82c0352a0955be31682aaaadb14d42cb556b83265152a05c61d28153e7e7cf946eaad314d42e08596aacf0ba4766831d26170764985500984ce4022ab2d057216b03bc254507f832e4f222bcd0b520fd0a7e2ff85791eae091414f81c4aa935524851556383264f22831d0630051535620a94d4aac3189c27c8670aabf0bdc30b94e9225a3e72aaec415081a414aa4fc145293d556e21d833ea9d306cca7441578a0e055aaacc2231fa14f36309859f2799555e21994beaaab183c261865aaaa7134c8e955518c12271aaa7c4c102411d7e32c821a86b70c941df875f06b55536219908ea11311e4844554ba2b2131caa4c04708b9551e17b826d057d55160f382dd05b217ec06892190b35550e29a94aa8dbb07d405486dc8e0b1c1412d55418196033c255553f8b62414a0dec231037954f609780af0d5554ee30e81b329c545e68dc9178aa732b0c539819714bd54de0c6818f17612b265648b47031a2b9a564c193031e2b229eac03b27a90a760e581c7053a3d5aa9ad45d01cd07a62e281e90b2d54ce88781ee8d7b050c16a86bcaa6310348d24fd982f63f6205fc4db017e54be2468120aa5b443c7925529802e54a2a95c26d0581505e0a2811e9b2718fca0b455580ca018c6c941ab8aaa06aaa94c02506f90cd6013802506691d1e3a3869eaa4f28f4487814f1401549650a8a0d09a6282a7ffc0af1ffd393e7288e4e99ff05ec11f81c481d700e40754cd799e6335c23c8cfeaa4710cc237501987524062a90c40907fa143214ac04b009a0a52a8fc3c920ad547626084e30955546e12381caa797130c92753c9a796175c9e453cba79618d28f0c60923c154661fb8422835701240d55121a2423cfaa8bc6270cda13c4a8ac40d07a1544e2fe85f708dd)) (q (ReplayFast.packedGroup 6 0x142c1fe8d8308160e0c31594dd1ade35ac21083d3233a556c2374d6b8eda1da435c94849aa70fdc03380af076e3bc402c8d7f21f2006c91d8d8b1a6e35d402682331b0e35b428583ab025a3bba69bc3b70ae2437c1d04d23802a01bc0478d8300b236141db84231b011d4605d80a28db3019411686a4884734dc0578d230eda2f9c6c3419b8442088c11282291aee35d47ec8d8a8057108c6ba82250172013c7788d871afe0c8c6bd8fcf1df235cc015816b039e36141fc80b12a1a48ac3a587511ade3e2436c8f6f03720a2c1468d7d033643746bb442383e6362c123856d038e00646a941f39ada108c6bc8d6b03e5108e6b590491afe101c6c391b10ea23dbc05c86e300ba01546b98019084608e4abb44239aea08cc2af816b037e0a346be813f207d07ce05c8055017248a46bf8407007635cc0f98d7500ba361c1d191b11b0a1d2c3a680b11f121db421184270fae140c6c48141081a542c8708d7683e7073c0f9855f0ea23dbc8d74df580ba35ae0878d7a9aa73be46bd4d3d8162109a69bc3a91b0d34ce20383909a5b0ed488c4d2b840a52320d6c0650359349e0968d6c9a431e4c3b841f38abe0c8c2038392833705b40f9819b1f664274a7546698cd23bfc28c496b876648ea4b0cb9b21b64f624adc96112b649fc244848312d53346483890b08f2244258ac59f0b3a2c525e2c481090e3342579d325268e31ea576cc0318ee0ba46224adf95be2f5417b8c1495bf0bc41778bc492ab25545708aed05ee2bfa4aacadf15d60ba4579494f9282253c4aa49479bfe140c70149419282251a68ecbd728f9313e5eb8d1d05de48941788c4e9a3b2f3c23c8c1397a60bdc6094c7b8a4e1592634cc6918ea11e463d4d1b96722cc423c8b209a3310ec237457585c64f02075c0eb0aea0edc1c14d1588f227f2688cb1f2135343e47c89a501b62662684c6772ac1249687c8dee8faf1f5c6fa83db1b091f5e1ef83d51b05076e056904081d749140bf859a80e303ac038860b03b60adc0878d11047e350a0edcd5f298203ae03894ab0c1e097c7f980eb021234f2038d4ab0c1e076c03843f589e63bb2038c60b00e20a2c1588d19047e4a02038d4ab00e2183c0758d0880e3052403894ab0c1e084608881db807203b2038d0290c1601c4687812d1a3e0adc07c8d1d01ea1ae43698ffe80e340a430582b701f22494158829b03e208fc69680711ac204b406087d7041208448cd86b70d7e354c6a583a31f121dcc0b681db1a6635a405787e91a6e0fd46b54925924a35446a690291a29342630582b72ae52496492893097cf0fe428583a9084d24964928be720523422685c01b074134260f880711a12342c11f8d0e9a1701340f8812d047e340c2e690491f9a348468d802b04660f7c92040719a1a34b40388d1e9a13342c68e80711a552f9e0a486550bd617c412f81f1054e342469380711a3200e402c8d5f21520ed46ae83f31ab2142c1ef8be6ab33352c11f8d12ab2f03043834925841217ac2f78037124934de0328d36aae755cc11f8d5eab2b04b407a559380920e02ac8c60b056e3562a8cc3d52a321dacac3c75d077d1bbe37781dc87eb0fd40a29586ab1f011c076558d8b9a165aac5c03f01d954661ea9518ab0f183432b913b84be41d47e58069227555fe07c80e8aaf3064c47b55778b06071a940c60b250155ce30582b71a31530611f8d18a957005c7e68930a927064c55f4d15847e34527d3cfa70845515615b909aa86b3dcc8ef940d80220e329e0cf1302860b629cbc15b0a354d360ad851c9287243c51580db1389127e0a2849f024525064a08942a5d34ae44e451fda3fa23da950c5ff05a2166a912c2ef05e22f0a8ffc4bb131547f64c7814f1309472627d8d39014545e6068811e977b0bc45de4c3797ea30dc1748c68a2eb299c9b48a92a28f16841004b018b3a2c0288cc03d00b1431e05d805c893b0f9424e9530a12b0064013837ea01b10cc974500380de01b403582dd05c219642fe84ae9fa720cc25f84bb105a45c441f4ef3803a00540734ec789960dc4a674d4984ce451a6a0d17924ed34fe1b690389a73026c04b806f00d6524a69bc22d0e0d34d6133940c9a4b0ffc8ba4d238e9a5422683c27529453416036806b04ea3c4a66dc06f00da166a632c74d071d3136036806b05c60b72619c6530b664b94a7e427f804e009413f4bef89960dc48fe90a0975318949e04b9793d612ec4f34b1b804a110482b941709512a3e171820904760b7c0a180a2950f28b425d8a3e92df192cab1493f897628a2491c9e9096e279a48dc9e9096a27aa473c029023a3b1a470c52f004a079c13e906b20223c4c207811d07a122360f382e32462218e10e80b701051f86299819f21411e0e2788fe68d5f0bbca1a947a88a70bbc229947a847f17ac2f78923047d18063d185eda39217942a542bb8b3a4f2211fc2bb047e183c3c18a0885771abc1d1860b047e183c5bd95790bd617bc2378471082217b4357810f057517b632b80b9233624d402c8d47002a00f46ac844f2542246a11fc5eb0bde11bc26784710822139c44686af057605740ad860d0be2195c305860f0c0224fc2f688e119b2319466d80a328aa506c8f78c3317de0b9c16c823f055517b615d86af02b6057444685eb0bde11bc27384710822133c300893f0c1e25bc9e4859f0bda) (q (ReplayFast.packedGroup 6 0x134c3cb4d798b4216745924d778b36087420791a69aeb064c4a082889ae70f248124d7188f24eaa6b7c53d037135b601d805a9aa7504c2a44d27828e3d72691c1e705c60872685c19304ce3db2681c67f1dbd33be33f90ce99db18247754ce7974229b456992611745338e13a92bc99c316c4a7c4c9d98fe16542cb83c303c2028a63fc5b7202931961b992229293177477047538ca20fca36fc9490ea6185467186df1eb92a6e21990a32aae117407280e3073a2c7c91f46df92922acc4a4861519c6319436f8a9a91d3076415f46df8c2e25245fb8753061a23a436f86110b3e2c8c33b957b258d31964a48b9f129218546719563153715ec67049498ea61b7c78a47538c2a184c2ed85d719ce33bc4a48ced174e2aec0c982830e1e1e9c2a587530b0632724a0d15d0a951d4e1a989410ea525ae21e839d08e1253e32986592969252630986150af633ba4a0c433199d1b7e36f86130c2a16c46774753868a0d4c8668cce8e9f086410f86590b220fba37ec15d0a351b862ea93b88dbf18542dc8a348db313e485646cb804a48ca358c0db138115ce037840d2201137663c8596896310cc971442383f61bf4141433d8e425292191c6b101c10c660568ee4847b551c3e581dd03e71b2c08c41c585e22e6a0dfc1e70b3506f6014853d03da06e61e4859a835b0924882419b819604820bdc941129e0bc417b8948825302bc81840f78086522a069c3c320a502fe04981c480af0a340dc400f8a0e1372006cf57038d002e02c90df1a1500260048d8b001636041db81292475002e02b8d7903363614258800f1ae235b46c383f9025a03fc1d4800b001a50d2004c0571af2066c6c284b1001e35c46b6812d00960ff40048d811b0e03fc6b58be6801703fc1d486d8801336141fe85a500ae35e40cd84b1001e35c46b6812d076e35ec0698d75017e019403380631aee360c6b783830ab6002400592131af902fe1db8d6d017e36242b98d86817f361425883fd1ada012c02b8d790336003c6b8812d0d561e542d28d7b01a635d4283842507a602fc0de8d82817f015c6bc8d851ada003c6b880bf1b0d034e68185711a6e0a640bd833d27fa072202bc00f1ae2348c02b80d31b15015e6c2800f1ae2015c0df823d1b02108c6c140d3a09235fc05d800f1ae2348c6c281f300b21d3c00d8d870a160eac07b8d8101a634dc28d86de81ef36146c383ab07fa12c40078d711ada04b41c28423064606b407b847283e741246bf8d85001e35c41db8d810632108c6c481f31b0503de6c1840d01ed1b7e54d8d531ae908f6207823d0ea11b6609681ac8aef0cc44b54573801e034c07f8d7082ff15cc2bb85fe82f705fc0bd8596882704c46b943f587fa08d435243199b020e8c6c3802b0fd107ce6bf8d8106460fe4027806f074612c402b840d0b9a362c0078d7101761d447e38fcb047635d46bb8d7d0abe04bc63286d8837b06f477641bf8826015c11e8751002a3f3205fc0ff009a019c09883fb0a1612c402b82250d563dd47b98795017e35ba0dec48d09b506b68ef838c81a7034c094c01b1f9a35e40cd800f1ae202b419c8d8300ce0cc46bf8d8507da1f5c1fb8d870a160eac21088cd0ed2349c3ad40d3a902034c2b88d7481ef015c11082290251034e2088d6d08ce52042ad800f1ae2015c6818d8501ee12c42b4856b0ade362c11994dd0016034c6b78d7d1aa601ac16980d100b243c418c812682531d446bc40d3a902156c6b6812d025235f425881ad29ba35dc0698d6e81ef36141fe80f682530a3435d81bc81ef48ec6c5405780ae0e8c6c280911b0e44641d58d7e80af361c07b8d751b0a015c1fd8d89028e35f46b681411ae2051487681bf1b020fdc6c184b10a1603fc82386bf0ee610a41e983f480af3614094800f1ae2015c6be8143028e35b48768d8903e603cc35f87730fd1015e6c284b100ae35b407b8d751b0a12c4118800a896302bc36f40578ab606fc6c083b7001e35c40df8d811b0a03dc6ba809f01220e841c1801b06620cec6c183ed00ae019c87c80f91ada473c6be8143028e35bc2588d89092231fa1c7c3a5202d06fe6b68d870dbe361405781bf01fe03dc6ba9595071e1b823a7c0f900b91b861468d7c8dbf003c6b8438f8252050c1c78d6c872715c40e3438fa1da03ca07bcd6d01ee024404e81c500320e3c07c8054871f02740e58571013a072c2b68d81013a071400c809100b233fc6bb80650252362c203822f0746003c1c98d7081ef1b7c2ad800f1ae215b42b88d8b1b0203dc0f9c0ff1b0d03de0488ef11afe0a2c0078d711b0a101c19180af074a07cc1c78d7d0e9e050c0a38f0921da03dc6c446df812202740e381cb0032009c145805501f2003c6b88ef11a6e361c6bf8d811b0a5654785950c87231afc3a98390872750d40578d8483e704a411a840723be3e14032800d1aee0e4c2ad9116837f2f9c3b986be80570fe43b6874d2361003e0078d8103e6362c0df802b1ad9003e1db800e8d0f40ec1d041bf8b9a35e2007c0b91be9002e09b804b051a002435286870dbe003c0df40098012002c3704d7387f63eda069cd7305aa034c681806d2216437400b80251c0714d48784d73a90200948854d53807635cc0e78d791af602ec02e810f1ae2013401e8d7f003648ec6c582331b0a35b4096805d01f2361c0578d530756) (ReplayFast.packedGroup 6 0x18bc6208471023e0ce4a404e1385de0c441588c051c261fd43fe870b0e461ce47cb94eb1ef651ea5c0c43b0cb212a4239846f0672102c2c38f0e96e33cf48e64b6b96d61fc4171865716e23f2ca5d81870aa62e02846c58d09513f2e17189f116e22dac50187f10af6194ca3e94bb030e082ca7f8bb58b4a2934524861925892dc65b883d308760b8c32c8f1b06f6047c01e948a9703472c960826304ce461c4e54b718b0e1fc25b5c7f10c960b8c5b58b7114e6161c32986570cb214bc5d78bb916be0bbc5c0857b176a18647e584cf09be2eb420e90d09f972ed45af82ef087641dc2548113070642b45a5952b2262514a5b5c7f10b0e2daa623c2ef21f52ebe21d84f1249e189c33892dd028645e25b5c2e30cb2194c31c87d10fb63b5c3ce843b28fa2dac25483cf08d92dae32584cf09be2bb49da89b895db2d645b591cd175d2b7e56f8aec8fe31fc4a6084ef08761964a6684f320ea3f2c37a8653079e2ec423883a10b62174a5d8c62b0c42162a3f8d4c109de10ec32c94cd09e613c483a8fcb0dea133c3f8859d05c616244f6923928ca423431594f90b4a311c3fa870b1f2e2ec2a7cd0750ca6174a846c5890876194c238839b0ba60b8c32b85a50b1a311c2ff87f50e1642345d85239a32210ec32c94cd0ca641d4029923897632ecca258bb0a47331fc2e94fcba98213c426f84cf0b3a0b8c089923913da16747e59464a9bb195c31085890ade11c27e5c9c313fe54fc17794b114861ca430c8fcaa98310ec32c84a908e611bc19c840b1e1e52d61db8472a5cb194c97285968fe310ec3f894ab89e2189c23747f18cb20b8c85d83d30876360c9d2845d2942133c3f854a1876611caa42c4f10f06189c2e09182a8fb16cc3c147f18b3a0f4c21d865905c642ec06b8d83274a51944f689ff13860bbc7cb85890e121fc452254658b3a291aa31c5fb2916060491d8596852f13dc14b411f823e12ba9afc0e301ca00a280ac14f2029015e118805697cf02bc5f3500d89764d7a58dc60f20190f161e28b1aa88f0b8caa253fb8c7e4fea1c7c3f9071d419e33b9066834f08340d3542b899650aa0f4c53903d106ae0bc81aaa86b08eca2d54238c4e55ea2aac0610aa95086219954a891f190c247530d8c7e4c32623d1d3188d45be303916e80eb0e9403a5413881a5282602cf53180943de33d90f69f4319047d052ff8c0e4bfa9fdc609284549a62cf9268a7cf12ec9fd536b89824daa9ebc4c528c54f4e2648522a78709dc9e143e1897a0f823afc1a5035205d43af4f4b816a4152022c0451e954f0611c9102a3db039c074804719c902a605491eca4ab17d492a534f8cfe4d3a9b8c245039515e625e835508f215e280ad47b1f4a40529aec4bb27ce35c2976c71905211a06293852b0d0146a630e94e885af0b5c97693e289eb13d48d4533981ca0dbc230531fa22e0b62966d26126ba3ec295ec14f08f64712955c1c1030946e68dc8f3ea52f180c94b51818a4e502a782c6050a4e1674782918099df183c677527f9f4a51ea922d3811fe149068c68345264a1f4c9eb87d08dbb073c36e523f821e0172919c6050c0e323a378c0650de1328e6518ea8a457416c9255213a4a21e0c2bb8ce4a3e707b40c251df8cea3eca8dfc3fd2555003615282a7048a00328d8c3111c8146be2939308a34f10cc851845d008e0df419884709e873d0c148519d8c2e3e8a8b4c2f715e1454637381d2a247064c3e2510b85ce23a2882c64304da1f1a880c4f124f543e627890ed8876424a86fc7b128153d7e2158f5ea19f1ddc30494470f8d42d6304863f0f3e1f9c99c87330a0a0c7a823d1ef09fe14048ca41f3a01652740f990e08e8f00c41ac874700e51f1630487c50c9a1e9c3899046a14b167c0cb87a30e16411e4978548a06314942eb91690b2d40a60dc85f92a3d041602581049fe70bbc943908321f61f742808ff2a02f099c31f865908be035c69a85091e71405624390829fef0bbc30984531e7e43ec3fe85091fe71ce4a3d4fd99e521fd43fe870b0e461ce47ec8f9688a7133c28090770226114a7f4c61b05e20994304863f0f3e19343328f390e2e1ccc39484d3214a3f66a3d8f7b29393f3e8a890829f971ff479f4fc789764c7a3bcc4bb0c121de27dbc48321053ece15691229eeb3f842cd4259a8ca09627b8c4bd27693dbe09681548b9f173c32d4f6d81b627e2784cf950512036c4f34aa584ce47ca487c4350792559423147bf8c1619ec2c4858111ee240c48781930a4e2a942ce859f120a23e43df82830e1e1e9c2a5834506a6479c48347bf84c6099413388fd11fe079c83982e31e26132426284cb27a6044c4858909120e244c23b84d30f7d2a9647b81930b02243c33d860b0c1243543d587a70e721bb43898f9505064c6c47f85e104c623f43e28623096641cc47c825328de2e6c54ec1af237d106e241841b09aa4dc254cc56d2a3517262e4866c824b18547b6411f823e04940a284a8894b12945528a99094a0d3c54e44a5894a2a6277cc9d114460bc44fb4eef9fd219c276fc2e905ee31523f7c3d507b21fba6fac1011ffe3dc47fb4d2580ce34926c5c13f02ca024c1874d89811e025c0b245dd8f7617742a340cf819e4b326c3c4e50a35361617181e711c24bd26c1d0b50de9360601f80829aff19fc32d4d7d8b6635ee31394208f2f))))) (q (q (q (ReplayFast.packedGroup 6 0x196486189c113d627f48e68fab2961430e86190bb0aa1430e25d90c3217626f2861cff721762e5a83bc2e31a3203bc9279077148212ec85d8a2ea0ef0b8c92789f3249e281492789c90c860344171924f1e8a180c3f18721022653ac1738d1909e645e4077843b08e242ec5208c05145e11e40bf939c9e8b03249278a4d05c6346407784cf022603240688f449f7b0bbc31f87e30cca1c842ed949c9e8b42ec31f929b150e1e7c3f187f50e4227c450182ef29525272579c61515e530b684082189703271c3e689c894f3195c909445388a63fa23e5ca790c2e18cc3e987230f9627cca798a048f971f2c9c789e094f3272c4ef8fd913991f3e174952a8f9b26d47f989b681930f1492780c8878b18840f9c43b09be11ba064c2e3078a034406489b505c603441e280c90ca619645c08609172e27cc4f0881b13d6279c31f87790fc623fc76b87151f66272c132927721860bc478e898309aa135c6768f5b03663d12064c6530cb2190c5c081f3270627244e08811137a26dc177860719923d6c77587e30f9a1c5c39987f5029e1c843be8c2d1f6626cc13692770c364b2c766829309aa141411780c9242107ce3218b81091a18243e7858903e63ecc7de8f030fc6193438a87391f7a099c53c903b20ee29044eb898f1f5e073c78e507788ee28547f489cea07727d423b89fc9f7b4c4453c4b818c4210ec81c90a3170243446c191a708160e6c81947cf8b12099c3048643087612340f98fb314f24c4478187e30c9a1f3479c87150e421ce43ce8fbd13ee28144fa898513fa27349da819305ee133c3e789fe9f7b3ef456a899713be15f47e5d53b14953ef6988848d296251ec0898f7b095651fc26789d7139e4ed44e84a79942e28bc4fc8a2713a612f47f441f38c12190c0f98a1713f2289c5048a79120d07ce13386090c864c4478187e30c9a3ce47de87210e7203644a180db2572186448082ef0cca3ebca3d813103e53ef613386071e06193479c873901b64ae42be8901232251ec0c991fc985b23ec4e489c1185a26da664c607265e1e7a616c2ef1e8d2fae2a882ef172d259e76b9108878b0b8c1e2456b8bf600321e2c581078911b621d846c878b19642c483c1078a188421d83a108e115464fc84bb13f903462b585890ad63ef426f84cf05c6493c5f585510876034491c8a210d4e33244b38c2d18ae11e462d4c2da0ee18d24b3cc2b08f230b2068cfbd09e613bc17180d10c5e10ec32b83c924fe11c432c903307d515ae7de82e301a218bc21d86590ca611c44b386f5070615ac7e585d292cf13cc277862f0876195c8bc903b0add255e4b38c8108f6255a4b3c47708fe259a96ec38308e148e64fb8a232472288293fc43b0a6a547c8bc9186a4fb18c42c55239988e279283bc7d11dae47345114fd9a4fa52c20bfc65702fe0aaa7ded27b01a130161748fbc978749fc8414baf8c360bdc32c90fb0c66133c3e990770e46539a5afc14f13d511b623684a88fd70ba41368fd924ed1f3e21d90770952044c3e7846f1df611cc0c3833908163c3c1d9855881a310ec1718659175e0f141e087eb25ca2d7c84f9239168a48945e183c92126547ca2b811f2a7e133c089949d01a2301291cc2e317d61fac9728b5f0cb22ebc1e083c5087648e45a08b3b0792424ca8f82ef023e133c06894dd169611e487d5239878219641e2843b13960f24849951f05de047ca9f84cf02260344a588c05a9ba1ca43fe8c0496bf4b943f58baf0782196417183c503e210ec1e490932a3e047ca9f84cf25ba034493b94dd0fea1fdc3fe870b0faa1c6439c923916ba4c945af52e58fd62ebc171843b139a2784a8f92dd8c360b8c0898659078a10ec32982f70f961ca43fe87c10cc6133c2d284a908da11cc2e983b304260fca3f5d24f140a2ebc1e0865905c60f14927843b21da13cca8f811322f253744f989df13921fac526524f887652aa5d7c6530cae196417185510876493c5d78a22a49f15444fb855113a215444dd82f103e2423492784cf24ee1fdc3fe87190e7248e2927c551087611bc77d862125ca16943f28a20a11b0bc430d86530e121c2c76b87330cc64c8c18e4baf89e21e0c8468baea473099498d82f128fe46f418f8f1d050a482c05681cf044a1a32909c17f054d3be621d90a31e7a555c6c193c307052fae1718beb0cb20f2421d956523ad2fae77c855105c619643298bea9f9710eca6684ef09e641d25f5c43b08ba42ec90980d71b064e941d98fcb21a22fac51050d18c4211c27e5c43b297d2fae4dd89e504ce3d44892861717d53be62a8843b0cb2533417186570ca634fc5c08ce506ee0d941b894851f96428c79e8d830a6611b4a4a84cf1df108b6118822d1ced3be65108a231df247ba7e5c6591a7e33941bb805a9e7b10eca668b6ba6be428a2a8cb6b0aa242ea709c9030fe327d40a78a0c8aa310ec17186591b061fc45b58d3f0cae11741bb855106ca384ca2e85ff28c611c2236c43b08d9384e32c8b6b0fe234fc317843b0bee18ac22e8365299a384c9af91849c2715442ab81e5030a546ca7f4c358bee11c25c0cd3f0876188481c90a306ca360c2be846d290211c25b5c7f10b0a1fc45b58f3d1c260b8c5c0858709be30d279ecb810b0e137c5bd4e1396d61fc45c085870cb20b8c32b852f0af613c426f8ca517da133c21d848d1c26) (ReplayFast.packedGroup 6 0x139405182e30192048c317865914f20b9c2ddc1e1185a0af41e38d110b2e171433485fd0b7611c2334c66915d929e6077814908a6139c18f87311dae084427284cf05c6194c83a85d30b4a199c4f945bb8c5e0af419c838318c62c7a2b5c65320ea16ec2e94211806e196432984e9269a0ada01bc0370c5e195c1088433284245648f586cb1e7a2c7c8ee8a790019084601b802105c623fc4f3848113e100de31782e30cb2195c4a78bbb0ad62a5c2fe82792a2611c410884e709ca00dc0514bbb8cb2194cab84a97a1362a5c1229193062915ae3178433284245648f580e31e7a14dc2b5445385c6114c4db8c9d17762f248ac80d720e2280c14287130fba3e745024bbb84c60994133918917753cf68c48bd7163d327664e84529df352048ee4c9d8be647ac219846f0ad34774272856897af0cc4aab4bc9a3d610cc31090d107660cc423785812901114e07780210192139c5e489f91202281423f84530b1227d25e4c4e7140a194c5eb86590a46139c64e8bc91405327626782e3189f2ebc8f74bd78cb2194c29182e309ce13a45eb86590ca6148c27484e709ca057460282e30192048c41080a3189e028c0f08c2d078e3274688c5f90bf6477429a853d01aa0e840148c6380fe0dac0b34c4f8c5e032415e81e1185b166c2cc85fb15db091c15447cd84ba174a15eceed067e11c2010c7cd0ca61964291810f0f9a253c32986590a32148c8c984e502ba0af4171862f004200dc23894c3048a495201bc03700360e5c02c403785c62bb401d8051006e52040e182a1286a30b2010c62f02ba0c5405194c30542008469b847095db026458f8aec980b0b8c0858c05286a0c548408245152e09e4ac5924b043130160858657297a0a84620950b01da562c9258015278208625ebd43525de0c5215ec7cd0cb2194c29182e3057a2f260879274857b194c32c852302921464267919317ae27846028bc9178e184c7b19323057930166a089f297af05245eb8c0505d24a7ca7a8a4c980b2f5c4ef8c4713b92f5e4e68a0521b2280a5d7ca6f1f852eae8738fea94df30145378a0495db18bc7be8d1094df0bdc4e647eb82be148a3e6c6530cb2148c07784e91f1d15a62b490328f9705246314013815a004a31bc31f0e661cd438587d520f114268db914a80270b0415f811502da004a229c9fb13f2280c4db8637120103be32c86530a310346aba89108193194c32c926505c60324068843b0cb203bc315862f0a12114c3e5863f0fd629bc3e68aed13960bc4823942c95db405c7f947cd8f9a120c22e834515d92e0617882ef16752bb64e289b9231a34fc4e14a6f8fd61f2c17180d1019203bc317850908a626dc4f089cd0c7e10ec32c8baf285a120c83b47eb8f960b8c077862f0a1229bc3f589fc94df1f2c17180d1019203bc31784530c562eac5ac8b452abe29ba3f5d45713ae42ec84692d28f97493c520924f140a1964171848d08760344064924f01de1844317850908a61f2c60289f28f97272450289f313be190c133942d270a1c7c50a848322ca1f2c94f8f7b225d114e9278a4d147e19644e38a03091a1fac4f8845313b91426077862f0c56184406482e301a22bb492785090cb22e0477c8c4f17d62f5a77cca87140627c47f489dc989f18fc62784bb08f2334a627c9e713f23fdc85a4bd78c7e2f5c6278cd29703271c5c08cc988f226f2576c2e313d603bc31782e30192034492786110c56142451f8a3d13ae557c4c745099482293428487e78c8627ca284c9c91f8e28ba077c0c905c6493c06887e701de29349278a4113e628bc32184bb260d03be3f380c905c62bb4077924f087642ec06b91ed019a11c45028a41139227cc4898267090e503c8b382e7180a18540bf8a4a81df0344064865901de1bd43f38aed249e428c06b8ef9140a0b8c52089c913e6277c3218f97180a099c30b8f390e16459c28490ea95db493c52647e781de032417180d10fce2bb45018cc91e7a28fa3f5c9f1138e1fac4ee4f3d887627c480b89c69df342ec21d865908ba011c19994cd0cae525429e8f3c99932bb432c843b0956133c37a80c905c6034432b89f105de554422e83331df233243328f3d0c3618644ee93c314913be632c86f508762bb432b82e3019212ac26789f108ba0ccc85d80d705de12349c8871f147e271c13387eb281e277477c8910999318fc51f939922e52bb632c843b0956032450180c9145a0b8c21d80d10192133c2468aed147e27c494d8a8705de199430c8a490d4e4a4a576d29b0c7e2a1c3f1872113e2280c7de82ef27e219942ec85db057e08bc51f80630f3e1e648b99521029a05444258a2d1fa242147bf95068fcf196421d80ef0956133c06886030c7e1f9c57685510f3e1fd48e985a509e613bca6694f895db1f9c17189e127162bb43f38cc9090626dc1338f4520ef4e1c38f89f49e8b18fc0688f3899931f9c9ed89b695db27f43f3c659087603bc25584cf05c6493c7a287e7253a2bb23f3cf450c7e196421d80ef0956133c17180d1136a473417787f50fce33249c189bd0e3e26e42418ff29f573d5c1544f458cb203bc37a82e31e8a3eac25e8ff7079227927d5cf450cb210ec07784ab099e3eac8e68267188e1fd4385828501ae113485d8a269f570b8c4f54f4581a24a5a077c2e301a2044c68c84cf01de3d1483b929705c6)) (q (ReplayFast.packedGroup 6 0x442cab646d98c72061c3e9860303e218543e3852502de156442086898d0a1a22299c0c905c619644ed88491486287c2ac85f90a6214cca6583f30db201fc09186ef8b7600a2115d4bb141d00ce40a832d0cb2035c8518211019228940b68033145d05b62698c468067205419686390fba1ce43ed879d0fa61c8c1088267258200cc0c3865901ae08ac851803713a6282407c81f112b60b9ca7582bf063a030c0b6822301c21bbc356495b8c5e20cc064801326a6194c33895612346133c27b93b520ea16f450b874f80fa1d3a4a7c6390fb61e743299195122753ec28748538f3a4faa40ac65901ae428c0098a270026196406b90a3065a03249a9821104ce190c518863927721f4c3bb92212582114e1a281870a8a52ec51d432d8cb2035c8518013065a283423e8a26865b196406b90a308f2120c504422b81ae18c400986590456428c4ad422b865a08ac0a786310026058c15b8e4a865b08ac1088267006e035c06486590cae242447e8903065a24342298907102a250c2968ed30fa64b043bb818724420d142ac48159eaa200696087d3030e15ae3bb93f92975114e31788010866118ca568377163e0da629785fe865b55e4960422b80264a5406b8a270cb2428a108c65901ae428c171832d019227a4216801313d608ac48d836913c608441a2869108a10846171821113ca161c4f6859d1f41084617186590ca60fcc10982110ba50da6171832d019227a4216801313d608ac48d8ed30fa61ddc228900d068a27b4171852f042252ec1058596865b0b8c4f3422b8cb20b8c00980d721460cb44f342118b4a16cc5ed89f2806f004c1718037042208ac196c47913d508ae108803701920b8c009891b13d627a44da90890c8210b48e592fb068a15148f0818713da14942ac42118cb20b8c01b80d72146279a080c369297500de009803701ae196408090a313fa11e44fc41018026032401b93af0c86185c08089fb136e10b48e592fb23c218cc0c385430a4a1f4c4ff877721961562080c659006e035c85189f8806f09b430b81f105d20404768929f225e1f4c3e8920b0e461c5435b80371d99040617480d700261964851906f0c62040466881490516035c0b8c2b1022103be3e992c8806f0a447c48021845605c40ee401381920b8c22980370422004c19680ef004105fe32c86530a32148c267817e81df194c32c856b05d203bc2914761881e0f422b5c0d722b2194c32c856b149a034407c929b05d209b430d876128f6350439987310e463b5c51b8ecd091e1efe0ec90308ec30ba413684fd0292147426791bd1e5202b40968ff88043004c229832d05d209b4329865905c6008401b856b04221d844e382850e121c2c76b87150e421ccc766952b24de293430d8d3528c249dca3f8faf081208bc07f8eda8ec3004c229832d05c6194c32c80370ad6113430b82e920de18d40a487d10a3a3b5c26791cd139111361369126865b0b8c22986530cb200dc2b58211002627cc4f882f1065a133c8f7432d8cb2194c28e80ef829241ba009c453006e0b8c06480210422272c32986590ad630fc4ef80ef099e26cc0098b7113b9004e4d984fd01ae4564133929b05de275440b881513ba274c30991cd0902113421680d901ba1fd43fb87fd0f6e1c2c39187870e720a0c249947b1f5e0cb4009456b8c4e1d82108c03705c619643298621042215ac4ef876189ce19c4895813f1ddd15ae108803708a60b8c2b592750ca60abc4a78bab205e27244cb85810b0a1d8438b8fca8ec31c2c56a931a8ad7084417180ef09ce2d842c28c45151a064c98d870f0dd60c4c2c08c48862706cc0e942118cb2194ca24803724ea1964329821122b20abc08585228423114c32c8653042235040a48522842300dc22982e304220bbc4e5421185c600dc01080c90422272c4d989d3089a111c4ea898106263b5c3c287210cce124c80585a5077607642cc43138e123e540c9858513b1084617180371396114c01b80c913aa26cc7cb87090e221c2c76b87850efa1ccc3338f3f1f5e18644e98229085a12dc6c9849308ae0c941ec876082ff05246a04037804208442c082e30cb2194c28c919309d22f2401b817f122600dc32c86530a46464c108851909d2214c272815d0ad6028a0bfc62f0866508486b839d02fe214c58f4037806e114c17786590ca6148c0a4851909ca13a426782110b0251ec3988ed70cce47342d285d3109e41d2108c62f01de13a4272821123d640cc86b4211985a08447c742478b0a24343df88fa8423253c616815d048e0c4c07784cf09ce30140a486531f6600dc229821105de51ec3988ed7239a3cfc30c8a488423194c171894f1792057410842478c5e11cc1238470985b19643298522848f139c27285fd05c61964329852317920aac123823904be463a123c6530ba6091c886905d222e08625e4c31504764bba108c85304210c4e32c865306252eee18a94c495db0c7c7d28f9c94f328bc23e8a149227139c4898a2f09022932334d2e9145d00de01082e30cae194c01b8fb30cd229e447f89e708fe2a5e2c489e294f33ecc3178433284245648f5846f21a21b2c1d984e5163e15ba334c2e3103900de171881d0cb2194c01b852282bf07842cc4037806e057c0ae82b68b7717ec956421181460b8c06481230c5e19642dd415f806e08440af810b01de) (ReplayFast.packedGroup 6 0x40e41b7871f089a1a044ff859d264a232462e85351e791a460f295428d032f542ce8bcc8c6f555caa683dd08ba0cc49e194808ad7004c06493af0a220b0c01986590ad634fc4fa456ba51627e2288c2c3064e00cc0098f970e261f749928a3d0026160c50644d98c064792193c01305c627ac06482e30026246c1618033064e136423c89e689b30b8c8a489e688a70cc4a40432785c60c9c4f043dd8866428caab935f06621172193c43301920b8c009891b058600cc32c86570ca620744f48641064e121c24190a308ba23fc4f183450e3e34fc1af89e513da4d7c2ce92fd285a27bc9e189ca864f27a440e843312360c9c5af88ff2146038c07283dd0fa61c2c142826304ca48f488a89ca87bb207431990831da218544f989cb153627ba193c63705ce0c9c8b382850c22184c388885313e50c9e2ed82650c66272c3ed862f0f3a143c85e84cf0ce227ca176cbbd18510bae07284330c5e555c79e83310bf63eac9af42c3802619644e082c3090611e44dc89bd207234fc4e1871f13760d1421992fd0d4e2712161c0c9137e004c4e082e3136a26dc9db816d1392189c16182eb11f50b0e95f86570cb200cc00982e3136a03244df89b7138205b44e486270586204c3bb914b137a2a6c88a42c3936e25fc31889b30562185c1748ed10fa61f443ee87770e2a1ce48a594e3063a26f40e78433214639a4072845d0aae3ff2108c5c120a5037e32985b924e63d74a1185d309f20c2c7e4403781723f5a019c0c9006e004c31882ed00662dec32c89bf233626f44dc89c11da61f4c3bb9221068a0d3c1f989ba806f00cc0648037064e26fa01bc01300660bb406f82c3006e18bc06493b704222d9c499814f202a121c4a78b9c864f00cc06f88fb006618c400982ed01be0b0c49e80370c5e03249db8211136e053c0b6894f13910b0e5ca86b1126d037e17680130066037c66489c081bf004c01989c10066032406f89bf006626dc108803302da272206fc2ed00660b0c06f89bc8587032401989be81bf00dc07c862f0026032401993b70422194c31c82c30fa6030c3bb9221006a037c35687490d6a3f741db8e1f071e3872161c42d0c721f4c3918787092a417c26783bb0ce23bec17382c303b2166a01bc033006e26ca115cb1f005214f48c44033806e035c06482e30cb200cc11583270866118c69f94ad06ee20844e68433163e462489e907b0b76048c04f8145074242b2193c03313f2032401989fb002634541158327030e18e42b587d2864f00cc0098d1518ce0842115c0330422004c1158d1513fe26140c98c66845708ac176c659278d08ae01989f882df0bbc57640338cb2035c01990a3042205bc115898b05da28ac30a86350fa61c2c7ca81930b0e28a2176d14d10660e6c23984f90b8253e2115c0c90026196406b803321464d4c108822b1462263c176844f064e1f4c31a85d70c2a28f42bf8a3b06b7064c4a08f94864f004c3858f950326161c51d42eda57e190c301870b0eee1e7c7ca845324410bae0a7894e85371e64399814f12263d1a115c03302de12ec23c80db04560a6c21686530c4e0b9c33884cf01ba03641d1821104ce190c30182eb100a201c7ae89930c2a4d6431987d30fb61ddc3e3879d24420c9c28683dd0d010bae019816f01b608ac14d862701ba0364108842d0ca60b9c33884cf05da0bac23c84bb04ce18e4960894f0fa61f643ed851103120c6c39187770f0e1bac3ce926f2442124c286832507ee075402686828537032432982e72ac2189c33788391212014c2de422b81ba05bc31380330746084406481f1045626344028807085a11e425d82670c86180c31c92c12772253c3e987db0fba05340a887230eee1e1c3ce8739057e488418e82230a8a0a6c2688ee4845711e4019821104ce032411592c10326161c519422b88f20844133822b25810a6e249850d0fde0a6a115c0dd01b605bc01983a30422064c115842d08f212ec321863927721f4c3ed87770f0e1e7491084930a1a0f7414dc3f706b508ae313803701ae18c400982e30ca6133c338822b11fa0ac46c58110845711e406b8631002608ac0b182b71c96141c75b422b8ca6189c267867108f212ec31c894f0fba0524283873902220c7414d81cf1d2905be06b80130cb205bc851822b065b290423c8a2e8457035c32c90a30422032411584792406134c512422b8c260844177801301ae196485182670c06289c2238f9d0c861f4c3e887230f8e3b5c3df82be82df08441338603002603240f8822b065a20ec52082ef0c262f0c623908309b23f3c7ec812b0fa61f74391848f0e720afc0b78faf044602b4378432d8c7208440648013045605b413380d70fa61c2c7ca8659214628bc3488ad48457099c41a8837146228e41778bc3188e420c26a8fd9029a05443e987dd0186212408c40338422099c064832d102a00cc06c822b10020bbc5e18c47210613547ec816d029a05443e987dd00c6046441a88498e461ce47bf82bf2ab23eba400ca15147210b42998a470d23200431c45338d224032115c32d01920844133822b258214cc36cca3303262632299c52f186508ae01980dd01b20cb406480130cb2035c85193530422099c3218037085a18e496093b90fa6061c391877724de48841a2854504560d241a786d90a66212429685589093276432985c12346))) (q (q (ReplayFast.packedGroup 6 0x1c2c3998659063e0ba488a89dc81930224171803313e2190c00980c927760bac105820f148a448c4ca420f84160224171803313e2190c00980c927760bac10781871e05083e04480330026032451f820b146e52ec1a293570b0e4a4a105c08900660bac17189f10d02037c10c8a45041e061c105852f29fe53f45da420f811200cc10c8a45041e1df40648a37085a004c51f93bb2976161c1a2929308a10866107878b011200cc06f8a4905c627c417585270b3a28842b38995068a0d6a107c0c9011200cc51b842d05d60b8c4f882670c86037c524884f0c12194c39385ad148a149c2ce85e91442187430c89dd149a15aca118d7d041e08622d6c71d0e6e1fec388872705d60224171803313e2099c3408013147e037c52480c9146e2654a9d828313ba061c2d68a210a5e161c6198a13149a134c9f345ad811200cc0098a3f0c5e0bac34080c9146e213c17189f10ca6199c52694230b5a0866173830b061a402c051907503b201f410c45ada846558433790750e9e16f22b5c5270bd2186488e8a4c8acf03240448033146e004c51f86590ca60fcc82c82130776174c95a85b314990cd630c829b89a63cfa123cf43063d06464818d4913c502263bf86810de2194c32b865905c6037c19a82eb048e3ecc14d8813011216244e740898ad606440448a9683231624508408985d210b413286410c121874a9d81b30e2e1c6c34987190e161c8c3e387b30ffa1cd498d8285032249bc766852b0a52534c18e80d921c2094437986f70d0a1ef4044804f0b5a159a2b5c589130d0a6e32982471f6603e43bf86810de2032400986570cb20b8c06f833526a60bac14d8983100e262c4c9898104ce0ba423b856b0c3a142438b87330f32538c14980d9063a0c7c0db921109a23eb214dc653048e3ecc3bf86410d021bc406480130cae196417180df066a4d4c175829b085a11dc2b587170b0a1b14132868913de27b430e86b08d1354ec3448a428d8b27644e58689832640348a28f948ad71bc423b877f085a194c1238fb30c82032400986570cb20b8c06f833526a60bac30481f10eee1e7c8a59221201a037406c8349069e16144ec89ed1082210c521861d220a14ac344429b9456279c4e982672a761c5c38582830326161451442478efe1bc406480130ca6195c32c82e301be0cd49a986210d020bac0b180e9102a200412389e7120e121414d870b1f2e3c240c9858523210a6e0a78733053615aa123c2e305d61a0432986570cb2037c19a86f10efe004c0b180e91002091c23b814f27de036c3624815930623dc6a4898a900320040a7881308f6036c6e648138b122822400c58912051dfe34086f10192004c32986570cb20b8c06f833505d627a451a898d10021dfc2c48a0a90033ecc4ea953b0e2e1c2c98d81930fdf1614519477f944a058c0748909029e036c3bf46f18192004c17180df0d020bac51886530cae196419a86f113d51dfe23f8dcc8de319043298a27147a10b4378877f1216142423f858914191dfe7d989d71f2e263c38487152a751bc641e883b04ce182406e80d9252a3ecc4eb861d05d2263ca9d87170e321c2c39187c70e6a4c6c766852b0a521a1437990e106391a0606489fb0ca6195c32c82e30066037c3408a03066a27e2340c0130d021bc42c4903a8de300cc50146818066280c17180c90026037c175842d0c824ebc32989e104ce28043408fb3139a18742c4858513ea27fc358c52706a645ba340d2af0a110cd63788fb30c4210cc81c90d10d020cd435846f18866428c81c90d10d021b2c358c3b329011ab6174902d2a750bae17580130192037c17186590ca616244db8327138a26d44e089bf137226f42168585138625fc80687750efe3b5c38a87392a76199c4d989c91f6635f483688fa864f16242c283268d031884a91444d8f9e44c4a9d433d8b0a270a193c621086640e486891a706c2531a175c033138d037e06480df0066160451b40df8066004c19e85830b020b8c01982eb064e11344f8884f1222284c3408a2d085a1ab439987f50cce037c52646678ca6134c1778faf2646199a356c777201a15ec52246818cb2195c1eec43327860f72226c44d090a1604509444d829e113418f82e71eba16044f8947b149915ae4f3947b145d113625a87370f3a42f428784cf24e61604526433d8b0228fa193c033064e16044e34327806616044ee82e300660bac4f882e9132a15ec52281931f2a1c2419e954285d7160450142c388661174aab84532a9900ce1618033064e3e5c38987dd05d6004c2268ed3144e144623e8638889b0b0c01983271f2e1c4c3ee82eb089a099c00986590cae144441f89d71ea2449431c8a410c2a122451e8a9b121514461618033064e3e5c38987dd1da60bae161832704ce190c01980130192196432b86530a2215ac226868105d634fc81c871f0d5a12d425e8a188d5b1c7c79c863713a216744ec46378766555a175c4331f2e1c2c39988271416273c25a82eb1e8e18dc48142eb8c5e209c7cb87110f3a0b9c1778a150ce2133c17591650a1e18547098a9b14210bae4138433090e428c22e82eb12051a0601982c30a220324009935325160c9c5048f970e261f749928583145515ae28882c30066004c06493af0ad64a2c4fa89f9058600cc1938f970e261f7400980c9275e099c3218f390cb2) (ReplayFast.packedGroup 6 0x281c1aa92fd1841318e3d2866c919f240c4678a1326a226e2467c4b3119e138c9398c6298a3139c8178f1506121bf42de4779990a26e450687791205312e29d940097bf16cc1e48d7323a2060c2f9824120cd2c062cf8b0081e3493c07847b7897628322ecd11f0bb24eaa2bcc4bf06aa15e42eb85d922da489a0c8c1930a4e09949a092ba81e328245ef80f10f6e282c33b89b9141a3ecc0c847b797be278c2c08a0b13ea10b49198a0f190a26e450887b7139d309e1739066984b16cc99347b78a4e099c174861d26821edc38487310e4a471c98d831d063e076c15f4c21a87228425efca0901e22f7c5058a0f1842308e2cf89a09843284c7d08a0c983f15149604c1da66e284a5efc6770b66174c12f858b24e63d74a9f9543081a561254fc5b31e2903c62a080f0919f12dc50545418992464a14fd1050a824882078c0f1053e233c30f860b0cee16cc8339327028e1e941ec9423258d252e33b94d7258d0f6612081831a9254b214fc0f124660a7c6458c8f0972167460e85b3264e1e940ec861f20ce0b9c1ec826716ed0f666429110853f03c4919829f06aa167425f861f0b660f64833932705ce051c3d28241061e252c5ef83550b3a476c2a78a9f03262dfa5efc1d90f421c8480589b89297307c612842d23b61ea43be84571dee0ab45a880db12950a7e25f8c2318a2326430f86770b66419c99382e7028e133c3d281d9053e09042ed830f057e1c9c7d98f150f3a257495e8c9e853f16cc99384cf0c3e419c1738c23085a32145ef829f057e149439385950f1650925efc26716f91e968128c6729f903c60788a0687b349cc7ae81470b72189433b85352a7e550caae8eed21de3b8c12f85d2853f1edc81b872507760afc0ec9024824f14d4a9f955d1dda0f44013936281e303c464c8c8b19361674a178c850b663c5464b847926b903c61ec859d097230849198c8501e2324c3268729024e3244939953f1eba550c26783bb05ce076462585e7057d049e642937281e316cc1ec867706f20d543d2855b0c4a14d4939953f1eba550ca8a8eed1a92051c1208025053e049c1878d672b2234a46b18d310516101c07c80c7026603c23d2c3d9246616cc1aa859d097232143dd87a52612476c2eb8cab0af23c5465043d99842323c6288ca9085a12e42d98bdf07b2329c939953f1eba133c1dd82e709263ccc83043d9897218541ec8d5297bf4a4461343d98b6610b425c86771eaa1f4c39187770f0e48841ec8493099e19b42f9862929fa47c45ef4d538b6632146b88c279e2a327a610cc23184e30741aa859d183e30742d993571e2a30826a4c5f5067e128c815483b8a5e18348e88d490bea172c41d4d49879214bc2cd81ed2a3e348479082cf06ea0d8c4734d3f86e6330a69bc5fb04ea3e342cb4d21aa3e047484983c905aa3dd42cc8eff00f6481268ac1e7275206fa642cc850c7e2852231c3772332118a41dd16b0a5e327441d8f208d7b13141e481b90d7a12b2688c4c1232532169278c84907706e41ba81ed059620ea668cc93286232a2659c4c109c617e42f984a90b1a32ca661c37d2a3e04740de43699fc217fa169c61f098610d407291430c1e1bc41b485ff095e0b4c8334369898610d422e91430c1e0ccc1e493e306d24e92659c4e321d13276262865a990b19045054c678a765452631c627230531767a68512989719047734c4986c24efa623c2d5024531162ce8bb4986b17f461a4c3381b64592616c4c11afd30a626190b2980b19442e94bdb87f20e325e6c48d07a12f0e3149066976b1904a6c45798b3a15e25d7c59d0a4e4c625d5c61723d12dc633f85d296c3131c28c4b5fa3a217e48494b0583da0b7a56ec5950b36090ca994a97a5fe0a142f085e7217d2a36325928e94df0c34684495f85d253a4896932492b70c14833494f8072016249fc93f147525364a6895e928f01ac94c440b8816556a201c3fd0812100c764493d92aa39444d449378026087a499c12d026e393248dc06100ce365a251c4a3081a0cfa2d7c8271a4216ba489c12d20a116be1fe82290b5d242e17182d891fb18bc23891dd0bfa2122464c4c708c9214e767846290934ff48314841a6be118241fc4cf107e14144a3483f9c3e141c700483b8bfe110e221844100510e46239843b09f503c61c880f0906704fc0b2482787fa109a410c581064d20767ed8522881f06fc207906a808301040d44815897a263a409c63f0c86312a35dc53d03ca165a2b8c2e303ce086a005c3b71a6e15c4013800b0126071a02bc137051a1aec02b480180da49b23bfc14305a645e23a7cc8519660d4c661471d975e29bc4f946f78a4e064c2a546f18a7614f49af46c58c1e407a358ced11db24b2a346cef91df51a2623e8479160902fe05f80588d034d2c53a818f03262b72333c6770ba50e0601e83808bd328b425f8a208b5b0c449f190c88ad70d749eb45679e163f721adc1e729fd0bae2cf8253031e354a10cc3ef245a0faa107c20f198a1684599420f8b3e1674589420b8b9a53fa06fc40f234903561e4905281934b8c2fc90a0811309e406a403383ca14f40c2401385c619640f880130066037c1758681011228fc4f88a4904ce032451690a301ae3e5c384870b0e2a1c84399820b029e054488a89dd0c3a0ba43e7829329c654ec18e8fdd036e1a32105c0d71f2e)) (q (ReplayFast.packedGroup 6 0x1f4c38593c722b53f2e1b193d69edb064c98d4951a55e3db44a84d7ba4be546c2e948d7849a173446b831c848b072ca8d82451af53f260d98b6e9f8f4da48ba818f15953f0e33b90729f7b4cc44dc4fad81e232526c1c52d1b0515e623c8578904f02c4413495f8c2a257a4a4c5d51291003e1fd800e9eab02bc7aa4157815e055a271c5f709c5311e0a18c469a2b0b8c68a44e989d24e5a14bc627052d3eae05d923e89db19e4276491b80c6246a7d2c43728551b7611286dc9537183c54d4d779aee165a2eec6050bb93e861fb95188d1701343454f8f8c7e448216bc621234d0b3616682d69a4b013c6924797896a1e5a6b5c04b1ad53df611491be951f01a454749498c8a2522487c4c5121d04a60988128801f04c400748e7a006239a7bdc60926813d561fc901882af04c40ab4f038c863c0a584c68916113b1676293e49e9b27fc486814f14752c6694689c0960719fc839468996061a242418b1889c717f4271951c92e711f42448972815301840544f499daa43227a2c9d3096e27527a1c39b0c56435a79ec43b09be4caa79ccb4508f22d0279bca2b097628f2799c989097226324bac97514553c7e4de84bf137533362198ccc9e17050c7a444f989f23f9a784c11b1e1212b42fe949e9e13046c2574d09a0ea08142ba4ccd8c4e028c27c846e99634d9c65884b9199933ee1848d0899bb185c99f4bfd99ba11e467d4bf1a67a2e625e2cbfd08f22fc24b6cbc512d93be651784bf14453bd64fc84bf13ed3bbe9a489d2902b20544c44ee7945212fc50e45af816216ba771c2e9186e11e46214eb393a612fc4e84e519ca2262a555ceb323fe2aaa76fc4df16c13b6e05a821a9a6334c485d4c33a2b21b2c6194ed98fc63b5c93b82f10a0a3d6a271c4e30efe4932765c4e916c13b2621984c3095212bc65384f322f1177e51984b9143917662ef85d89d6f1c2438a8f1c95032a048e58a748bbf177c2284eb38976263a520c4bb148136ce17186b19b66085a18cced10fba1ce4358840925aa50ec09883189d5b02dc6c04eaba9fe40442e383d09553445c5544e9580fa0fba2dfd32f13790c2e18585bf2839327e1b28c9e89e313c48254e4d9d9e3932728c4bf13112aa60e38239042d29865548a60993f14b41bb8c9e9c9b4d7c9234c578c1a14bc6204af798ae168457b44dda22e137263cc1c718f245fa709c62f299136de4d085a1140d36d64d685a1143d36ce987821a9b2f0ddc6c9cb1f2311362e01b81109b0714c4346429d84720a726b8c095013e0592276c629061a13b43384d67a1061f7439c87d30e460bbc7e794a71f5d25d625f8a1e92db25d423c896c9ac71674a784d5384ea4c7c1544d49a22e443410b418383061662698c4350986360a694c5f9095132ae9d98a6c9953024404a84fa994f183c21a85fe994355240144c9f8c1e3b3c8784c9b86d601fc1f64c998616028a64bc3010606028a649c0130439323eaa492da88cb132c232845f08ba0d849af4465899610dc767935f06e61192641c4c5240a12a403d84428083085c020821a98c701c47bb4c519e56148a625c613096a134c78f4c33a8420df48f54be3886a2f8a611d1b9063d306e26f9332981712dc5194be38c1e49125e5c39b2aad2ef617194de97534b2c991943a8f9710f491e46659eb61f2c3324b0792ba283c4f189b92ad6261a14fc42d053d2c062048ee4950b19fc9e9495d81e228523d2c3cf0b2917162408c32864f0bdc76b87210f82133ca95811324850bb62e185c501450b4e1698bcb05a63b7c60542d385da0ba45de8be2857b086c780804081e30b1c30f80f10c1e257415e830504ea3cdc7ae8433064e19649ef42bd858e187c87b82c701e20af44ae82d321750af654280f112ba0b1c2c083270cb22c0426584b30866508c30f860f190a16cc8999067264e1e9415e910f05a24a84625852510820d145078605227d2a169f082c687b319dc2d983d920cd257607882c7141e1604838895d119e2a144678c851372281c4c3859d03263c0a542cc8516a2306c542859d224525762658326929709043d248d58c3e16cc8339327028e1de62d9913312950b1e5098c5118c62c041718c2318a2318c58082e30cb203c43bc860f11aa257458385a1190616cc91b84331af6428c163858b17524d7a580c67701e21b14aaa8c8f18422c02647c67701e255543628c830b422c1c610c6271841314633b80f1141e318c6478c511601323e33b859d184e281a633c5270c2a319a645c34501ae42aa633c6032481318e50789b92ac6261a628c2e50d89309e00986c4984319dc61047798ef2284c4fa8a0d0c4e309c8cb43d987b21e92612c4c70cf210d485d951d09c6410a60ed54123d9233e50684bd140d1ede0498ef48b9317243db83d707aa36ca3dbceab07be36d22e4cdb71d660f6c75644f78c4e13dc2e44211879208423bcd07101e303c45044541831e498412987ab0dda3b2a078c8cf0a82508c078861f2466283c3bc859f060e19dc61247798cee1edc64287bb1e4e26e43bc89871f66064c98d89ce919f150460e8a1301e2189c18394230a8219dc9198a0f0f6e233c2cf8c258b6644cc83383090146174c12f89a0984316cc0f38c6291af0b9c6bd48cf990a1eec3ea8ed11eaa273ca1f8a108a8315042738c248a8303c4467854111ae31422a0ca0f0a82) (q (ReplayFast.packedGroup 6 0x216a5d80850bb242ec06b893d180e061401191ed01f218d43e88ed70fa61c2c261864b06ca161c2978c9508da133c0108a618e3a3d4a010c9f300423e5c5a641858c6218d43ee87390fa61c8c1588a61225e06141319124927b52ec29785871fde49422ecc5d929760ddc1b28259010a18c415885870a5e45ac30685d122562ea4a68911901725114654893d26be044249ec52f192a24f438e8e6485d34b2c4c24185953214bc64a8185062229dc0ec900b05d12ea62d986771e9d1766a5d837706ca14bc2c3916b19de0b949f18c951c9a534212cc58729760d1475494871e36447c60386330fa61ddc12c8ba919a64c4c2ec9287145d334ea5d916b0c1a2f9661684c105ca00f46694ba984b252ec75494870b0e3c6c5d4803d0f492ea6a5d83451d52161c88f8c070c661f4c3bb9121224e192c3ee87390fa23b5c3ec87b30eb216942e58ba908a2178c6da8db728160ec487889d0975328bc57b8ba915c616845f25121a2422622897ca690b42293a893c259098219fc9324a5794ae16845504cd3a07a522c22182cf095d0966a5d8ea9223e301c31987dd0e721f4476b87d90eb209649898cd3007a449a2e8c5d10b9a3d3a893d4bb0b0e3c6ca4383452916425c2e58db718c20ec487889f71752274212cc52f1d52521ca5d867f1e9e16d48d290792022173431882b10b0e447c78d80851fde2a648b594d1199e0b4488c80b904b144862d0897c999f19fc66784e90cb255c463f511f8b6619dc3c18f4e9d5318c48b594bb06ca0ddc88f82b122424f8c7545121a2d614bca5d836506ee447c89384c30b0e448464a8b6b00b5448631891209dbf19fc76f5127a9760ddc1b2852f22d61834895912699a7334c943912d8c8228e2895c5fd0bee4f8c56e83d10142025404f953321c1449e31894bb06ee0d9415885870a5e45ac8938c9522564d7c88c80b9022144ae2c3805aa24f18c488f912185623aa288fd4bb06ca16cc33b9517212d447680c915b1fed44560fb868e9d530c4438e8ea8979f169484b42d3979e0b4a64aca9923e525ce88b93f692c725cc64a848112c53d3e84b85d3291a4692630ca230b4226c2529c47d24411ade0e794e285d329dc5298f4f15050086321861704da18d47d187d30fa21f7439187150e720ba488a82bf05820a447ee86b71f1200845cd8c6085d325541748c618b423182105ce9904153ace7ce92970fa225d47288eb31dea1c54a284a5394ee39945295021a9fe425c0f780a123493ad683a90e68ce714ec2d9867320493ac61c191ab0b313abe76a846e9c2b0f0c0514db98aea0482489ce9d1d62392c7578eb51d0e36e470a8225009e0ffc489494b8b6619dc3138d7d2042252c33651158c2e09b489b5111858a417c0ec83bb20213fae21a8cb31fd5443651b84b91441442e0c7907a975f0d545d750eb8cee16cc29794ff296e43aa878cdb70b4210744d450eba1fa521c0f750e983ce066a668c3750ab132d665a8cd09f1718147c550218cee16cc810906686870d0c0144eab9d560ccc80850e78b66199a338c5970b3214ec1e841238246050c0a28670819f033c23745c78b8e1652872c88d007e348a810d0210cd9438663f85968687110c1a14cc7962a331a821c06f011e086281ec029079e3dd23d2d04300da3f843d280288ce719dca8a83d10ce6027c81e50d7829e26a2657d143195d43462eb907aa197149483c50c38a4e158a842d08520f142fe5208a2ea1674d6c51747cf8f9e42cc7664bc58c2a185c5e243d98cee16cc1ec866ca16b269425b89a698270d144874c01980248946094b118b3a167c58850b383b2044c8144d31a74a34c284dca03029e28fa663ccc70b422cd2678c63f0c8233c2662c7bb0bb2331265bcd79196d4236302957c995f3f846534c53980a0faa0cdc2df2112066a5f0cc53195e4c345f04317899e16945af42d985b20c5c844c2d902860b7a7f7c3831fde1652842c023023d137e26084dea0df168450e47eb903a1faa63ad2f918ea3aec1d48eb898eb0e9c1d58ebe988702849704c01988631d41748c00a06f186c33192ed0fed336631f93f2999f4114837949f08e5331631f8641199d0d0e1e7834290c7218c10b4cb5996a331466c4c37a06e28b226fc4df08d92f3e68e847d177f30dc5e782ef05e22efa662c34f06a6331265ac35106a632d283dc60525e141e666f8594a0ef009426183cf023d41be09090c8a0db189c2e3941ea0c7336c4245061878e166a82cc40d0b3141361e6904c9e1f155c2c54ded86623c3a3e5d2b30f9600a2492c3832356425a3ebc7d7124a37b2829c53516354146012837e9f2305047c8504b822246b254cccff153253fa823d54329fe162a821c5970b3201bc7f0503b808e0dfa0acc0a702b140de25b8a36854f520c15346e78dce075a0f9c62f03e5364e83d8d92a0634d1c31a4fd5903a3f52817c9bf096e26f2816c98d096e262a605cc0b145114de872853721e140ae30a861317f9407e0788b82a033274425c89d49f073e0c29150178c6a17763e987d50f46177214fc777053d40568cd821e88af178c22b47e197de0dc43f081a110a533ee0098cfb200701b4034821c99f7004c313942319f60c1c83a958101453ff68cd9049043d3fde4dd84b9137d3fae31284e389c617fa7f4c4cf269d3f6e30b8265243a44927ecc6170c6a) (ReplayFast.packedGroup 6 0x35c855859d202e0d5494b8ab084e729d40f88ad912fe09cc1638c251c990b1e1938ad914ea07c44bf82730b3a00843188603202e0d141aa8351058e12ac4da86431f4619342ed872916ba1704ab481d9057e0b9c8d18651207112ae80b860315821f4c99285831d5109ce2ce89b51682258c2598ff71022203c4e484351f3a0bbc0b787d30fba47bc3f287230e72133c20481311f5e12ac12b825102261a8ca4e90b11f1209cc0ee4c25a70630947fb4b5d8c2a271253ac59d064e0b9453a956316ba18a41ec859d1c9a3acc80b818f06aa2b425aec59d2ac62d043078b5d139129d653a907f12f92d9e80b8c8b09b129d6172832714ea18a41ec859d1e3e405c1aa8a6a87b319dc1ec4a759682183c53a8b5d8b3a4a5c2598d7f27052d062ce8f1f252e3dc480b4ad9930a1674ab189b687b3183caaa83d8864f0c9c7ed89d10c2e18d43e9870b15b12cee2468eec95b33db44dd43279fb61674ab18ad9064e4e0c6888ff6864f2b642ce8fdb16ce558c7268ff7136627247ce82f10fa21f741938739136a2e6c875899895b316747ed901706a20d54759818f252e558c01086310562407c59d919d1392190c2c182451a9e06cc7548b5d15b12cee0108ac9168243ac59d86431f46160c66e4b679fb62d9c4b789b696cf16747ed9563227a185c7ed859d1d66405c7d1818f06aa190c5658b6721d62d3a89ec59d1fb6558c59e4fdb931225fc89e8e51102a3f6c4c0513d92fe167480b84d9068a0d5406b898b130230a48ce8641131919ce33994fca26f26fc67289bc9297493c4a550178c06405c2eb85d5227d44764648ce501ae44725aed0eb16b917662ec847917962e1289ac09d0482438265eccbd0b422caa898c9bd0af226ea897d07f134532461a88c90983741141c18c1aa0df41bc4d5512b8b3e16745675127934a12fc4d144d989b217542f09124a24341fc85a483ba2d620ea83bc53d23e5334e21a90768a7314e466950618a764182624c4371891199631f86649dc70bc47714ed98c7e3b627d0c4b72851049e2d88126999b508c6664db3812236ca641c08f1905104e05784129a6f0c947d04c1d85a234da0c8c609032114ce23c8532859b01ac1664a8f816e2a3a155c4c3183a42ea14ec29d0555447e0f3944724d544567598fa3031e190456950f18b3a288a815c4bf205543ae0f3888d0302439400b801b185243442fd8db9213143460df840f07a140ae2ce93769ffb4c843f24f7186aa2e727a7d3212aa53c6e17385a517793ace4a490d11f453aa65c6835517313a7683f89c89cd341fc5ce4e6586aa153a726c96f1e3d384e2418f709b6b08a42124d9780d601bc2564d93a636277a662d297148d327e2ce85a1135532563069143086a33949e18c9e804315ec0104af78c5e10fca0249738b4a53b2424d16b2976315c66f42c988662102042c4c705850086010852f010a45ac64a94ba81bf14bc2cd80df29fd0216a5d82c90109082e4b982aa810b00844248085060a43aa042c5871092082ca5d83450a5e00847f782e70a5e45ac306862f010a17f413a90ad2a5a500c77f94fe810b18c431791870bfe10ac57b902b010a2fb49d68b0895ef4c4c30186390fa61f743ea87770e723314228912115ee2e6c4d24849a97614bc2c394871fde1374010862f26dd082e2c3884929760dec1054849804209d4a5d837b0a5e45ac306803d1091082e172852f0c1a082c33f9079185a52226bbc1c10555337e1bb83651b25334e13b92aa999f10cc85186cb1c2532561b28d9698c3168494b4c39987248846184be58c2a276a5d4c5a113752d562608522958344d45aa47e78c2e3e8c94b87e694c316cca7f41f983f2369252bc4cf08e5258e94b89c8927b0b9c8054689a50a3e8a2eccb8909062dd22e8c2e303ce35da010c02108db52ec164c587030b004c7fe4181911a010c69140218af614bc8b5860d004206048e884c50b96196c41d82e4830352ec01083710c62161c23693530592301c0c081851949060623694bb00420b241b89353068a510c3e9870b0eee06042e889bd134a4f444e945d188a248842f389bf27b2269a164c52f0c1a53f42d9909707ca483c17282c91af911b6a5d802106e2161c297916b0cfe132454f85d1269e2a1423684cf0ba6169412c944b12c51746010852f09922a6431882b10ba239a4743846d039e3a722e8d4bb068a00841b88a9f180e18cc3e98777030109660ad815d18fd06064c692211315008629794bb0b0e3fbc318916b0c1a096401094871e360604928808517ca1a244b88b7b031a25da042ce51010a4a5c4c3847d156111b633f823718a1060601082590c62161ca5d8ba9180e06046529313030b1a245f6897116f64a5c4bb82f12229060612c80210b0e52ec5d485d11e36521c2978fef22d619fc7a7948919be0604a688ccf04c63acc53c4181a97619fc7a785a51752301c2c386350fa23b5c88c80b90a36133c3308c60810b295c23e8db6804352ec2c3916b06ca176485d81850bb252ec1bb836522d6060412c85d92176008c8f680f9127a301c29794bb06ca3b7c31a87d11dae1f4c3858587010a2b0406b84c3192a11b42678a61270a0082560c815130e4a5c2418ac0810b52ec1b2858722d6176485d8085030b4d7ca6840858bb252ec1bb836522d602140c0d3e303020b94a7f85cb2aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c4a584cb1a7210d438f90930ce6133c29d91ef12aa34fc790411f8c7e132c3d1859f279a4db49db8d39086a047c790951f0ce60dcc08e8fe0905f20b433c84e7105e223479083451362167c7348a41202d20be416867909ce20bc474894b9336267c4d489a705e24aa2474c4c507923e041f74863899e2d7a417c63f0b3e4f34344482d8c26185c41792848cf3139c33c882d0cf214fc273867f0d8a0b9433f86c524fa0b2eaa182cb20a519e6273867910c6223685986350fa626c483f936d0c822e9a431cf9d0fba1ce43e9870b0c7e139c33c866d26da19fc542934f0292133ca2585a50ba609341908a5515c23db456546798cfe19e2344c5bf0d11211642289c88a8f131469c87be865b18d43e9832d0c0a27cc51789df053e28e208fc4cb086a0f24487811f068a008c8658546908b41fc4d8482fa0fe2baa39dc73b1f2520b61b391ea901f554c4b9917c8f7f0f240df8d150bf2348237ec6bb008119e626483c9240a3f1410c4673a3a2424c2d28cd48cdb448481745df86a6294a2ecc63f0c822aea2b4d0d512ce1e82273c56909ce09cc0c3897713a115a627389ba8a1b4ce47f844e789ce09cc276c1870575139e27389c91366185c2ce84ed04e6061c4a4850d27063e8a286c60f04e6061c9a18eb3138a3fac7fb44eda2622a7c4e044eb877645f2273c273030e16747ce87d30f46153c1a2870b0cba4f2488d8b41223a4e0a139c02104e603bc50e44d984f641da1ecc2e307990b1e3fe92ca81df0b1c139802109ce4e3427580ef07b24a5c523924f147628cc32093b91f46120c30a8a0f1796290a1ecc27300424e344ec919d09b2190406b90bb146503be1ec82c709d6139c077827300422114837801321d6203c28640ef84e600842198a3b13b241bc2768265002643ac7748ed113da252c486848301de291c5078723181e4ce40ec886289db1f7439c87d30e462764837801321d6559c4f644e7858e456406b802104e6139c27584ed09b207cc2ef44eda2b2035c139802117562762275c02104e6270a273c2c7004209cc1ec85a109ce13ac8f58cef00260b949d385691fbd13ae8ac80d704e60084275915b0e123b5c838867f19de2d8400984cf24ee2cd2275c4e315cd139e56b84e3802633ba163c4eb058e138c13980211dce4a5c51d8a29148e11e49dc8641220228ca271c2c709d600841398ee7138628ec4ec8a2908f24bec9438641148e493c51942c789d6008413984e31dce13b494b8845148e139c33c86fd058d13ae01083d909d6176464f8013004209cc4e18a3b145211e431c87d30fba1c8c39c866d13da099c3238a471afa0c2c92782e711d219ca336c27512c5191e796930b1f5d176627583d904e600844e1906f00261efc3bc850d93da291c17786131e5a4c2c34744ed93b2467494b8641148e344451944eb87b209cc01084eb193e004c51d89d9145211e431c87d30fba1c8c39c956713da48c40f38963049a17eca1d94fd148d13ae139802113b241bc30b80130c6a1f4c3ee87230e72559c4f683cda4620f340388c2c89c709cc0108ee709c50f361e6888d0bf6006c86844e3938624349a88a2887b3008413989fe864f004c17242c789da18a42de866d234613ac64c42738a1a0b1c1398646858f09cc163850d064e0f642719563102a2d9a271cb5327062e243218fa3277218542ec8b8c87b3138c139850d064e0f64511882d101f18a4833830d0e07508c75a43d985ca2c5431483d8858f0b1c286827320e2288a163c50d04e626ec270907f21d60b1a323d0eb09c114361398327101e288c314895b0c8e4c4c1398a75101e191c13983270b3e4c4c4fb8a1b144627944dd8a1708f218a433b82670b66419c31c92c10cda0b9c3e987db0326062c267921b0e461e7428687032015203e3239313101d191e1398327105e3c7c77a907f224e1efc3238ef9142e344492447bf84ea0f32323cf9d0fa23b5c30986470c06279450b82671ea21efc22587ac905f09cc1938021101e20bc13a83cd09c344bc4dd43cd9a46223484c906924622a3c00b81430242553c20784e1079a34a2417c82f14eb405c4f289bb142e190c26c844f277120be41790f10ef318a42768778905f2a7c663480f84e60c9c30992970b3e203c13a882e92c741a499d9230905f27dc4d1906924620b9c9ba480fa52e138e2cf8273058f3e743ee87390fa61c2c4fb89e513763ebca3d8f2d2ad63e540568f6484e709cc19382c709570c145e142c7864e09cc13a859d058e12e425584e320fe203c8c6827521d6269c4d6862d0a6a329a407d07f097212f41a290eb134e498c4d444e38b3a27249c18ff71f3a10d43e987a309c646342a389c50a4a18b465344e3868a4332255ce4d1ca10b1e25582c70b3a258a255cb410b3a4a5cab1901706aa2ac2163c59d16cd09ce2ce832704e6558c16384ab0972394440a8629131a183c21a8cb309c512ae2ce82732ac6405c1aa8b6713150b1e139859d15b24f240c5956314ea07c416384b9097e12ac4c18c671582203c9c2882f273d2b0651c8a35105f3cb417781d90fca1694ab6480f8b3a558c4c18c670c1e12cc1939143086a334c923954901ae3d447018a4a8f7f3cb417787be89573be44f3882f1062184c79682ef02de1a3c11181dd23de1f940568f89081204c435142c78b3a558c80b84d9068a) (ReplayFast.packedGroup 6 0x1d62c38b4500ea3d841e880951fad2dee6db9297142901d62c282b1168a161c03a8fd696cf173410294fe80eb07c45a285571afa161c2bd838316ce3a847538ea300ea413c6d84b678126024404a83d1004a1c745aec2e303ce40725acc9dd149206cc4ca4b45a976469404a8ef096830b8c1ad81e70b9a086a597c1a1033e00a214ec5f30bf60a74a5e46dda2d22ba2368d3e305c1147e26084a70da2147a0ddd0490ba505ae0b586dd039e06ea3f3c7e722ea2db40c68afc962b11c4239843b19512c461dc94d08b1f172c32d45379a0e14da2b7c58f2041119e233856e960f2c4465e4aeba13217ec0df48f38c1247da348c433277e0d142588cf523ae312438f8abf230a035c479935f175a35d429391f519f21a445974ae78fa61f443c38ed7101d101635a8749080a50349034ae194ee323256cd4b923652b0600b905095773b3c2304ab1a0ba087a006c62f163e003254acedb0d612a468cd83ec951f0db48664a75a1fa43822c7c58f0b2251d2520d0af212d0b0e1ee82c2947b14bc9d3495b82e613724aac3bb1ee9252e3028d629243505404d8099012e01bc0358fb31dee19443298f171a0e2eea48bc0f118a920be41789a8922b32ac9d9818f15a52116422891503262482474c141298642b21e5c6cb1f490e561e5835f0729235e30284bf175d22fe802837d08c1224e2cf8892917b18fc83d489584ea41a2449c19720f514ee29d868c8e9f14fc3a783551921223613a830520d107ae8708c7f03d638542ca4845832e245a417c4bb134914de13a85368fcf14fc7e342ed85da165a3e7c14128091c0638f84cb05851bf6ab6859b0b860cfa368c0bd128d1a2601e837e8cf3029c368454385da034a1e3c3c70051139e1e3835d0a764ffa223c32d00890f0691b859703da00a2196c02725490c662cf910a861f0d142a541fd8c0a167c0cb81fc858f1f3c8e887290b4a0b1a166c3c30b310a7e17181e72462348c830806900fe4f8c7628c43151d05ee7b586f2823f139c08f817b226619dc14f82e303ce447c812830907863ad214fc17b023e096e33b85b31afa13e43e6830e82f7047c273853f02f60f0414f860f09960c6412d8ce1180e18d43e88ed7059a0b9c19684470d1e0934918818712ee27544ef833513b5111e08f817b07820a7c29f84e70632096c196860f09960b341738ce1180e18d43e9870b088e2f647b68a94888f47bc26989fa865b139c30784cb059a0b9c6708c070c6a1f4c385832d0d1e0934918818712ee275a166c1e720c20b8c5de906905ba173c166432d97a63db4548425b8a7e047c0bd83c106320a7c12d84e709963f644ef425b83e2139c3098f9d0fa23b5c12d832d1782169435d871d23de465c269890910721192196cf9d0fa23b5c38e89fb29a6273212dcf9d0fba1ce43e9870b1802515c8f787e5050610240c989fd063a0c7c05682290262410412d8f2d0e0222fc45e875a86334a1431a87d10fba3b5c19692850c6a1f4476b89c1105e272214fc3c102f6047c273853f053e0b8c0f38ce122c6418460386350fa21f7476b8739088e0c644ef8977140a061c240cd2312c601fc9f14319980e18d43e88ed705c607c424085430fa23b5c18c8a25278a274a18cc7d11dae1f4c3c3870b08f20c64269842d1f42191e2fd880e8633275441a8837146a4b2c7b692770b520c622a1d353252e18fc31a87d326a6275c5188a3d144e25dc293842d0a8a433a240c9fb13fa134caa98f1b23dd111e29f832d93921ce40f382e3136e0cb44d993c5137d0cb65a292cb2876169412686fc853f05ec1e09353023e0a7c22389df0c2e0cb43f34447802630fc18893531f3a4a5c3ee87390902111c38e91ef063e150c2828ec28a873e743ee873923de141c18f44479f3a1f7439c87d30e16184c30294570cf2449414181870a86191c3e38447186112064fd89fd09a6313a14fc9c9078205ec9428635136e1f7439c87d10e2a3b5c08f81f1178212042c1829f1e723b8c5f8927728760c7c2d485a7015a14140988893112a2d64a9d8ee4853f4a1431a87d30fa23b5c61f8689105e18145cf8b95168a0a7c5ac4481a50a18d43e987d11dae1ddc29f8b07090220be38e89b329a626fa416c47d0906289a33ccf9d0fba1ce43e987770e16515c1418c1f030e191c61c4481973e177c5ca43c182f6139c08f815f8792131469c843b07821bd4849814507de01f48e48c7f02bd0c5e965831724ed05ee273817b023e19fc613417b89ce047c31882b10cfe132433c831122e2004c9e98d0300e2355c94085d3177e120412c817a8dc319fc2d895430ba601c41038d028cf30b8c0f39073286e17c416c46738a4e3dea336c1e705b1047e27386310a7e047c33b866d0d8a0b94339871f0b1519ce33b918b1eba3074829466d8cf219cc2c1866d0c722f1431a466d89ce047c87c85b30ce6160c33686770ba61f7439c86e111ae2b849b489768dc31f7439c84e7023e43e42d986730b0619b433b85d311ae2b2a336d07f19ba19b2339c67909ce047c87c86310a7e03c43398b090c721f4c3bb86e1133625dc29f92348dc32b442ef8ad28ce74d4c318859f20fe19cc5bd86e08cf32a7c08f466d8b3e18d4336907f0fa64db488a864114d919ce2cf86350cda41fc3e9936d202e19041a98b92823f2114273882f105a19e431a87d30a7e)) (q (ReplayFast.packedGroup 6 0x2bc04783a30252055c71280cb028a4864045812082af3a14094808f1d0e142c05783a302ab00bc7ee86bf0ee610a2095c567071d04a600183d307be36046d44119823e284a05bc2651d6e456a047c003129d00be742802f01f23f92046d139088d00be00180f9005e48a473f407381563e9c039402f805e36a203bc0b70e7d00be07c800300ba0edc74387411d0100ae1ef8746800724fc0018e89017238d40988e850a0e0fec35e80a500c200ac210876b0ed21dbc34c86d502ae055403980f9000200bc0948e590dc639e4127807680573a141ef8e7f00563a1404a83d307ae4694741402b891a088c74280031d120fec05285070262382c26d87950dae055407f8e86800700ac0018e7f0d7a3a1405280b3017236a471a8e871c16142c0968ff91bba00e4046869b0d721e047ee848b1c4a1114941402b817238d40158e8680073a1400183fd07f2154474540039d0e046400185f70bfa1af4742808f017602e401e8e791c6a142c2388331076a4f8c58f94811ece156c32e866b0b5e3a2a08cc2231cfa3a1c05d8e790636089c09780b31b521af4742850b005601840ac88c700a6200a063c3f71d0502368038e8481173a0c24683f70e760ef2001c0b31b523a140018e7f07be3a1c05c8e350a161af405290070d3a1a7c36a87730842022c7ff802b81fe382a001c0031d02023404a8d4d06620ed42334003816636a405c8e351d0e0234742802b1cfe000c1e983d71d060ccca9884a7091a389409584130232031c70544138d9a1dcc5f340039d0a0fe405c8e351d0e1af47aa876d0ed61d3434c8003016636a40528072805702e471a80b31b523a141ef802b1ea902de3a4838e811b3a14744808d0a063a1a046ce89011a3a040598da9016e088e05c8e34816f01840278e850d7a104c05b8e8507f61af405d8e79044639dc473876d0e9a1644a848e82816f3a2c05b8e79017a38d402786bd1d0a12443f4876d0ed214b43c785a9001d14b635e874d1a65124671a80611d0a1af420940b780c2013c74283fb0d7a029411488270ed21d6c09c8e0a811b3a2404680b71d0602ec73c8229044614b474540b79d0a0fec05b876b0eba124405d8e7889233a141138229044639f47458e770b7e0ef42468491188e389205bc6bd1d0a029421083d71b5202dc69e8e78811b023449fc0b31b51239e35e8e85014a109a046ce851d120fec35e80a500c2382c0258139011916fe2bb8e7e811b1d6c0468769091a10841e983d70b7d20be0258e0a8d7b3a1474380bb1cf20ea474083ab1cfe15dc745822907fa02e471a850b016636a403080a51c16012c07f812d1ef116fe7768e828aa315dc740452d8b2239da220c18d28f10b1e18580a2808712cc02182c7127e047c54390c5178616fc5558043058e24fc08f8a871dde3db438787a724c2160479b42c7888242fc0218eef26264d4c2a8852f058e20ec5cb4441a62643e49a94043896614b48628a87178a20bc02190bf27ba1af2021c4b30a5a43145438f9d0c261f4476b8043099e3cfc5f584b30a5a43145438bc5105e110435ec93f20fe16fa220d35310764c4a021d353262612cc29690c5150e0f248498b5f0bf211042d2859b0d7a1f945f583ef07d607b402188e6978b2fc449f84b30a5a43145438bc50b7d2fc69a99313096614b48628a871fa64f7485f8f9d0fa23b5c790852f03720794853837508852f164b78aaa8a5b16fc5e185510a5a3cdc555818d178a24fc9308bd997b21eaa5e2c52d1e6e2aac2a8818d17b21f749928bc497b3094c376c6ed03ad2f162c28a868a5b15442968bc3802620ba296caab0a5a24fc2df86e7831a094c85286e68a5b07c417282750cae4d4c296918697833ef45044bbfa4a6504c2cc4b338bf635f416894fc952f181c54b4a8d83be086a50ec11d207925ce29784c5079210ec41d908488af1df422b489f89a64ad44b98cd88e5b18fc9be428781b62a341434531817248fa28cc58501e1090e30e861918110056036801500de45847df40558a364d3c1218055006e09ca121c0550a3600dc12142a38b0a0de2121c2430546291428d934f0cfe2d8402a82430546146444f8259056e1cb228cc51b269e19fc5b0805504860a8c65a8379132a064c733810f056d0a8e02a84732476188421e846e8487146c5ca80550ab214c491d92b6834f173410f40558a3601549a781a704e61624427825880ab146c9a7867f16c214640d38b11098216d42c380e904e619642c480d10172413c02a85cd002e006c10f915307a22b0c6e187d71bb637542488cba834f17340c3867f0a3219645b0934f0a36161c89c832d034a16242c19593152a16440d382590486445c0ec8a9f0ae20adca2d85c915b6288c7ce8a1d0fa6047c385862f0546098c14189ba95b7332c6178b8f1e76317a253c4a72a291cb6074837904e632d40688de88cbf08d42048fc10cbe1cb2561d539158654dc9de8ada95872b0ca9b8b328ba3481477e8ca8830314bc0f394bb0ba206e40c047c18c360a44a2f87c097770994178940e975b06cc5d5d3d104a63e7a580c70b0eee2c025d3c1b31f3e4f42580c2850bce4d82117c2ef1a1605bc796907f0fca47bc34780ad026208bc5804b9f85ce22525bec6050c122df22fac5fd0bea35da5cac0b91de12e264e38a4d13e23cec5014b458bee17f42c3857b25b9) (ReplayFast.packedGroup 6 0x864aa782db0bee4f540108a49135e280c4ee8a4d132a090c0554219802e009482d9316830b02442fe8f4882b3183406f852f0cfe09d431785ff27fa461c86881572ab6166c0f69063007a00ec2ac4157a91a544206fc52f01be15640ab94ff21fe2dc20abc5870b0a15ec0ab8c1b01be14bc2ac860d02b22494776833b27fa166c0ec8184837b145402a418584c616940c391eb153e423c2678b892896272453c92c082b314bc06f85b502ae315c317860d02b2556c5a285fe82b314bc2ac916b28ee516459741578a5e037c2ac857b12b6061c8f58a9f0b0a161c306832705620c4461680750b36425ca3b81d921fe3eec2d281f10b922b6c0ab803712260b4c63a87e51911055e2bd860d124a09fc234805481bf037c1938cee81bf155c0ab80df0b0e521c0c2856e82af18341938c2c823b3c840ac867b0b9604741ba836b01aa162a08ec22d02b2055c33f84c50cee34e432983c91e12086404a8f17023a06f40ac86770cfe131432981570c9e0f247848219012a3c5c08e843b0126172c33d80271f960cc41ae83370b162ec429b9362845b13140ac867f0cee34e432983c9045a2d7c78481ed190631fa0acc15902ae20ec0d241599076056411643199592298c528819714fd093e3408ac5166a06345d94077908a01da116c4c5079244a48148d6f1ae6166c2cc8a1d023617e463f84a900f61742111cc49194105661e484c502b2196c16786f482b3055c26285ef0c1e415c08e815907e2563c91a959882c308fc6a541598bde415c08e8157098a182c036821900f654fc0f681590051055e26282e302ae0f2478481610cb601c4111821f042e01f440085d284470f2426282e302c2196c8ea815704460834902422380e217c417191630436242c03e8eff0ba5088623283ca82c319fc33b854682b315ac2c54157898a365c3df415582a253bca4d41538f121c948884101820200820a2c52f037e067c0d088e1079e00a209ec42d15cd04ae3388c43177904a601f92d8821306cc00140f58c2a40c42b140f3aab604f2070c4c9259d031e17787e48187149c18c40ab84a60bc48dd408ba1aa1eac38982830bc21f1203bc92b1272063448f4035899209ca017c5e1281100ae30a82428023007401188fc801f34747204005812e051437740038006055c00183b7001e377473f80771d063a141ea8e87089e0eac0028a9118f9001600790aa80073a0403b8e8300060044a8480051d09004603b8e8306520ffcac3874a80073a141e980771d06000c71a83d707aa36a47a58e7e800b0ea47434003815600147428507015e01dc7418401001e37741d180031cfe00d419283d508421db43a195031d0d000e07983a3002236a40028e850a0e02bc03b8e8300060ca40178e7f17b61d34015402f80ee3a0c19480051d0a141c057840107aa10843b6874d17b500ae3b680c6800b01dc741800507ee3a12002c149000a004407a8da8800b003c6ee8e89000a3a2c001802b1cfa04ac4178109045a20040a28e250186382c0978e87029200bc74280110a1637d46d4808b1cfe03847404109805639f4743812f00ee3a0c033875b0d9e00bc7ff8e84800b00140088da8800b052407a80051cfe00ac73e82351d0e052400780e11d02013c74280771d06019c00180af0a1654f43b980c7818e4152070c3b52095001674380771d06003c6ee802f089e04a400281551b52054c08480771d060c940078ddd006a00bc1ac87450d6603820aac3db201d04a603b8e8300ce00ac73e812f046a003c6ee812902a636a405383db2b061a8a0a9c3a3233504a6743802b1cfa04a4095c0af1d0904a603b8e8300ce04bc11a8325001e377422780350d4a1d0c095835882130f4c827402b802236a47438e850a1602bc744814900ee3a0c0078ddd01ea042474081531cfe0f54015812882a70ee4055412987aa5412055c0110155042600180691dfe3a2c0a380771d0610440518221047639e441387711a6e1e4c73f85ab06620ed480940f5801e0e8c82540aba33636a203bc0ab002236a41f38e7f1d0a0f4c743800f1bba03d403b8e8081eb02ac0088da9001e377474383e71cfe113c74283ab23f60edc50440ab802203d203bc0772a0901ce00b827d21320202015c7430eda3d52008ce850156003c6ee802d005e3a1c0398e7f0756113c803802b0d360044191407382ae3a1c74280ab001e37740168e8107520fe403983d307ae3a0c084849d0946117c199803d262a0e02084ce851d020fe474383a9005e3a2428184270ed21014705408f815a054a007ce0b02b2000c007808f0fe6042471a8e85015e39fc09481610196389427e815482c3023c73f8e8707563a120acc08f001e00e48f580ec82af000c69640c787a60f9c0638420811704b47b7808b0d9d04f6776846a82570f4c1ed80f5a09e36a2047c3b9011d03ce1d98e80801f22e40078e7f1d0e3a1404783a3005e38d41da8e811c160fe4096808b0ed22f9a045c7490d6a0e3400880f2801f3a1c742808f0746022c744812b1c6a382c09880af07f6140c0178157001e136c24680f51c4a3f7435f8773027903d601780cb0252048421081430eda35ac73e86b905f603d20abc0af0f221dbc09ec129084104ae001812b1c4a04f4084816082573a14705808f005e04ac1db8e808117022c45c8e348117382c7428e870a16))) (q (q (ReplayFast.packedGroup 6 0x39c12d800e81cf10fc0b18cbf18420ad46fd80fd12d2254c4a2897912f6167476c40cd813600e415a81cd02ea004c1b7860f2146196c0738677019a43a4007c311001d08860e6817506da004c8b1809b00720ad41b7835f098642ecaaa86770556058c073843f0a4213cc06685ad2192003a0e6c039023d069e0ba84330c420ecc23841758b0e42ac0ba809b0fbd05d681c8651013600e4a03803901363d0c38f90ab034e3ab464981cd19ca1b2c0ba8eed28d905d6756827302e9069e009871f209e087a0bac2b114921724553810917d1026e219809b19ca42ac8f593390e3e00e400981710b06161c2c491630de20b241cb839527fe05d412e825f24be41d466682b1035251a4001827321ca11cc68e838d0ae6328a0bac09b21561c7c67281710b0e004c8b186f105924ffc0ba8591043602cc35841758136301481c4171804e05d204dc1a70986131c0b880970136336c89984fb0be6548a0b8c589034e116c01c817106be10cc99c871f034e130c0ba802908b6131c01c8d71234a08840f3825b06d216547c894a086d33bec24f85ba8443004c2cd8671152a535477d41758a7a05d20d3c35f06da004c307865b22c62dac2e586ba82eb079411b40cfa94605d4014408da6fe06a2023c04700db10dc0734039802e09dc13c803900da01bc01483392aad01b600b85fb04ee09e401c84330b3601b4014808d066252fa046c039002e09dc13c85fb0b3601b40148595019e09d431784330c1e47aca2c93ff073a0da4aa683fb0586494c7d981a7011a31e4a4c82a0811b18bc04641a786d2005c2fd859b00da00e413b8279005218bc067827507f655348f58595002616cc6548221034d0da600b8279019e00e407340f780de0f1a01cc039019f005c13c827704ea17ec3178013019e0da47648c292aaa4e0407b92e686d3555c00b80cf0bf610cc6328eed21560dbca9f8fee846f165c3b0859a819f005c13b82790026033c801802917ae005c13b8013019e400c55d40cf802e17ec66d801704ee09e40678cdf0351033e00b82771575009614189c2802f005c8c4852f0a7a18bc00984330c1e42ac1f2852d06de06a48018368802f18bc8c480170a5e004c219860f011a400c01c8368803b2c644db4017a31214bc012801d004610cc00b852d10821a9c2c48236802f09e40128017003a008c219860f0c5e543c45f9113019d14de0688dc8846f09e4011862f046e515221bc52d086d10fe84d8910886f10dc21f8025002e007429b903b2a52183c2658e03199d14de3068437002e18bc6c195348a5b18bc1d9950e886f008c00e802526be18bca8783b318ae2b02194c4371381027e194809f2846493c8d294e0813f0ca48b594bb249e14bc25594fd21ce081404f432989560c9c194407780ee4644687818f080105de8fd836729a105d60bb81751b723c62290c5212a924b6422f451f99fe497c10b4503a2ba476a1d6c385075913a67398e6f074a39d214cc1cd05324dc448544a788763b52229c433215611c4229846e881710ec205946c894718743978f7b1ebe159224ec04320f512462d28596891712cc22e804288eb16f4051866f0476174a14bc2970d0d11a647c90d7133d119e132941b05e246f40e787c088af2c448c290aa850f0d4c14344478c9a3e2c389892e886f3e544f5422180d2562c1108d808853099476e915a884f149c44942c7a84629bc16344218a4e3db40c9915e8827064c1448d7508ae1c42208c60919da3c0c326824d030e1ca4a528216881f032401044078b3a12f489144058f46064c2f644019316036c4bf43ff973e0c7a1fdc0e501c6334c58f8cae85a745ac169408f825e023a008c01700210fde04d8542872b10dc1ca43f1827e23a21f2c5350a750f7e15689208133026489a43db823a2f7a1eac4b7206909fe763827e81a7170c06943bd8c0a2eba124c2490f990b0e32882c2877309d40a28d84876b185c178868e871f09ec0204121a4b204821c6d44f17fd0e0664b889486eb0b8c3364359a84619dc2d984f91d690d0613185fe861b0c3483a433ba0ce4cec87343298b6629849ee909707ca439c87f94ba81433e8c9c1811d276d027e297947706820f440508095013e29d2192ca6103b224f46be41df85c609740ef86b086470b8c12e8a8c85c3167454b42d3828a0602153d1ad29a20fca13fc4cb0fc1090e3858f6c846f0adc153422d92a226da10cd0a1004103be1e980ee840f19049dc41ad89962082094c767086a30a4094951e830b1324839415981f63fe2055c619237500de33f852f0b0e52dc05580372a2246d201bc037015614bc33f94b71e5500de3068037099219fc32d852f040e563206fc4070abe455a055ca85006d01d62d087ba80bb145402a85d2806f00dca47852f006e08dc02e84c12966413428f405d806e037c297805d081e523202ec52f07a246941a08b670ab100de06f852f0cfe544401b805d00ea0f4400d834101062d0203ac52f22d6183461694b302360b3c870405d80ba19fc01b8159153e2d54a22807480bb19fc01b852f2a22556c06f80b90cfe15ec2c383830a5e54448b585d30b6e16440d689470ae611d41704037a12e45ac01b8c7f0b0e13a402e40378b0e02ac32c90a9006e14bc5ca85588157024430680df0a5e06fc84b85a5208a15ec0ac8585153e33bc6bf8185288a) (ReplayFast.packedGroup 6 0x207c030806503f6094c42a885d10ca49bc08e822087b71be440f806100ca21dc0fd825310c10d061a086f9103e0184032880d24d245ec42a41fd901a1be440f806100ca07f4445947310c107f63c3806300ce417c0fe83c7813600843c3870b07b60334432820727a212ac40b41fd8e460f1c450926f03f90f1e0318723103e019485881fd80ce018c3c3905f013600840fe811d106d07f60fe888486831e1c391881f00c6019c03288df11ba417c47583db023a23d485888c083ff1be404d860300c201941e983c707c212fc1a083fb004221fc2d081ff0f3e093431f90e711e90fee37c818707ae20321a0c3d307c6061c1a043e384e6026a1a0c3d30e160d041f1931b102d0f8e3c38723103e017c032889911060334766814511090d061e983e30f0e1c8c40f805f00c6019444c80cd0c1a14bc0d0819f0772110c44290b111420b14314834087c70f4c391926f1086017c1dc881a87c30f4c391870b0df2026c02f88df0042061c1eb887711164c6c93788a9077222da1ebc06100ca451a1e3c76506d220c21cec4b909310e5e04d857f0962236423e88e4872b207c031806700ca23d460788c1023a23ac82f93a711bd0dbe1b7809a871b026c309863501350df683288c486df15ec1b6d325108d0da603380610b3a0f8a1afc1fd10210cde04d811f11624c6c44c42d7913249bc46042078f0e1c8c0318067019a0b5c937820685af1e1c39188b724de033215ec6c504e5088643787870e161be4031806700c201940c382010506192c2d085e7116a1264a3b83c91175081e82f88ba819b018c03380cc83fb1c8c975412b916a09fc45b40cd9116417c447409b813621340308065101a033441888110256205c1038807031a07ec21186fb0bc23c9c14480db0ffe505402181fd06d9081e40f809b101a094c403412b9022207c04d880d100e0994030806504a6063421140cd9022033404d880d109a018403280370b02210c423859f24d2065c29392670df5033606688370986208442640cd907a213404d880d096a19042c088470b0a109c421409b909a033404d8811019a04ac426867506d2182c0318067106e20f4418905f04421e243c687ff1e4e1ca4937881b20e613348ef88172636061c67d412b819a41c41b48837019a04ac40888310ffe0cdc06d8817040e50f440d412b909a018c0339415102220c440b880720be1e247938f6d025503360668850825700dc42140cd857a20f4066878b05ae04aa066c84d0cfa0da441b806300ce417c41884c7019904ae40b82bd107a207c1b4884d0e4e1fec1af92cb05c6079c2d280e102550b5e1b4883706de1e2c16b436f80c6019c82f803910610b5e42694150ffe19f440f8369106e182c03180670e4e1c4439b835f05c609d4839889501c2258c40884c705ce20ac6c2818710620c7c42192c31e610af61b4884d00c6019c03284fd103e214441b80132116134c16b878d102e1ce4394835f04ea079c8348bbf05ce0af47a387fe86db1614421436986d2493c4284369903e0db402f87bf10560b4c4218369109a019c670884707c21624412436d90220da440d835f109a1c8c39987250e323c9c1778f470ffe19ec4268fb3102e201c98d861b0d6e3eba1b4c84d078a20f21afc06300ca206c858881e866f018c033905f254e4b4216bc2f100c6019c8458f9b29a50b267528e4706363a6a15ec2ad1d2d0aae02f80a30166155212dc18d10c1088606d847b210d081e84e926e83bf053c85e41cd8c6203920dfc1e71a2a2bac785859883372704ab18a5a814302840cd8e9c834f14fc0d240a18142184c31f859f279a3e747d187d11dae26dc4e089b51fe613fc8e640a18c2618fc2cf93cd0141066e83f819b0b3e07c40d381bf1d66061c1ed8272837f07c425980432706183c08e82e5241d069e9db8207137d066e0ba81f10a7e11e4241848701e223ec08f89bd0c52183c38f84330a1a09ca0bad07f1381039600781a71e1a00e415880e5001e069c9d083372746116c009860f0233196c2e5859481cb06fc0d3819b001e00e421991eb02ea0394672848b023207340ef8cf1148a2884782953f1491077e67280e504e605c60b881a8839b3bb42398f1100b106fe0d3819b001e00e469d81df274647ac0e68a0f119e06fc08f859d17c1073600781cd1c91077e8278d99034e003c01c8e471c920f5c0df81cd839a39141d48e4a839b39240e68e430756392a0e6c331274106fe507811f190d069e8ac819b001e00e421990ab2176069c23981bf188635c41988eed06fa012413981cd1a2a34720e6ce4f147d06fe2398ded08dd069e85d90ab22b2066c0078ca92231046608c8a0e833700e4079825a82eb10fc08f8f4c81e7004c30780f30996483a079c60f0c4e10cc8758f0101e6130c9e58c8f09e103ce0f3800f0072004c21980f30ca2117c22e819b1d564e842fd8333037d03ce0f38627002641b488f867106123e3475780f315d5026e01c80130cea026c362906d2aaa05d40f3911f1f1a19c20bac03904b503f615e8216819b004c362800f23aa0b5a04dc6272a45003e0098cef034e026c01c82b502ea0dbc1af836d0e3e004c8b1800f02c63d3406680e7a49e308412d40cd819a4f8c1ba809303bd033656f91b0801f1c7c0d381cd044205d41b6809b00720ad496b8163087e392c066845b1b92)) (q (ReplayFast.packedGroup 6 0x3265fc8ce902122ad204dc6350fa61c2c7ca89e88103064c544407b8366090c0c9915080cf036c58040658b220fb2031c14f144d018615b80e902c610fc29b405f89aa169ca2540178136005c3e986350c2a211c2bd805f0136005c3e9881f0c6a175c7ce806100c623d4175886880c7017c04d80170fa6019c31a8615108e18e4a1c80a111de11e424188df179603c202fc09b002e1f4c03386350c2a211c31c8f9d00be018c440943910fa11e42418877179621c2031c0630136005c3e986350c2a211ca1c80810b0603c2031c09b002e1f4c03386350c2a211c31c8f9d0072239423e927080bf026c00b87d300ce18d430a88470c723e7402f806300ca01ec06488a1072e00840c383b906f9032604d80170fa618d430a88470afe026c00b87d300ce18d430a8847019218e401c943911a211e446940c98136005c3e986350c2a211c2e08f150103026c03380170fa618e4241847d0072289a03dc09b002e1f4c31a8615108e3e7444094390afe21f4769887080cf005c3e9809b2592019c00b87d3071a22ca033c09b002e1f4c99288470b82189431882b10a6a019c02f806300c219dc8339273060e550c3c184f709f2437416890ef03da049c6ca8d2f00f61f2a033c0170fa6026c03380812592228a040c0170fa6026c96480170fa6026c03180651166220c83281870c6a18e430a8847287222bc08f8483116204044524067802e1f4c1c640178192020404d8067030e06ac1af8119111a3e7413a801711c90466033818701920d7c04d8273019b33ec14f40678102026c08c806701921c2c0668145039a220c13f8336839b0204964809a828b222c98d88a8819b0324040870b013622347ce863526aa2282033c0c900ce0f840a24067839a019c031878720be1114064870b040e0334446931b115505160a280810136046608c8634828b07340d580c90e16017c4468145066d07360d580c90eca017c0e681fb03fa05144158369108507f60fd87650e4607f416b836907f507f6040836e83f70f8406441cd80ce018c3c3905f0102073404d41ab80ce018c3c3905f0192020404d83e307c206ac0e6cf9d11d906ae22280c919f60f8410340c981021e1c37c806300ce03240e681ab07ae0d041ed905f03f60f1c0fe41cd8192073443b825b11150736406818703fe019c031878720be073406483c683ff061c064809b01de0d020e6c187019202043b2809b0c0607340fe834106d212fc43f88f50b4242da0fec09b02020e3428888d8839b026c7ce88e483570204385809b10d604ae996828282331c8c385806300ca176c162828311090326040809b06da0204064809b101a02842bd8842819333bc17280c90596211a064d3250135020640881fd0e461be404d806100ca49bc04080c910de49a416b852f04420862064c119010207f4391812b030e06ac06482d6835707f4040811902561c8c93781aa82570f4c391926f013611143c3870b0f46018c03382890506035c2f285e70bb604ac16b854b1dc20d14325890f093222ea08cc0810e4649bc0fe870b116a046443781cd263600e445141cd8e4649bc040809b030e008416b81ab8326216208cc7230df2026c030806524d20f5c16b80f5830e103a040c1fd0f0e1c2c37c806300ce018403281cd010203d408c818705120a0c06b85e7185206ac1eb820103fe236a0d5c06300ce21cc1ce887a823302041f140f58102073404d81fd04e61c2c37c818703564c6c9d388a707ae21b2040c1cd03fa020407a8371034903d60fe870b103e02040c3828901ae0a0c2f381cd0df201840328c2901ea21eca38886481eb1e1c37c806300ce018403284990c960804406408183fa0734040837329761be40308065108649a4406408183fa312402f870b03fa108c26581cd0e4649bc3c387a300c6019c030820b0bca179c132808103da3b3c07a8bef10a60d141b38cc302320024140854b1b463644475859105aa126c6d3865f1b3d0466265805f010207b44298bef1d9e018c033811907ce37141408e2281eb02047c0805f03da00a4065935f013618c40318061123636542c993a70569020613285e50136017c16482ab010215540658fe10052086407a82ce8557017c031806700ca389c2cd80cb1fc1020602f83c307ce52ec16780f50052032c0408f6901260aaa167c39501350b2613285e50996026c02f8bef05920b3c1f3885301ea0e5608f88b0859f019c0328e5d0502378a164c06100ca3674140800881eb026c02f802309b214f429c83c1035e211c2d280f48417026c0fe87d11dae1f643d987870e461c2c02f828501ae2fbc10585f908723b3c1e081ed09b216940d782c90a72211c30a90c329fa0e52164c81f0136047c45892cb29fa23d2105c1fd0e160a1406b90048233017c1f382c90996183c16782d5086e380c08c85f304150b2640f806300ce38a48cf82d5245e0b2221bc09b023e210a211c5fd04c60a1406b8fa518ca4f8a0e6c81f03fa1f7439c870b00be079c0e6906109020b8c02f87bf04fe079c0c3828304c642648448120839b1c2c0fe809b039a09fe0c0818705120a0c06b826304fe0b4c6c241fd83fa20c20ffc64b093107f60ff81fd0f0e018c033905f10560f8441b43fb916a49bc44443e180be1efc1af41fd868207f40c383db101a07ee03380630f0e417c0c387230df2) (q (ReplayFast.packedGroup 6 0x18d43e987dd0eee1ce44e180a1023e12ac873824d063a27e4565857908f20c345b284f50786171c09185f9074602041f0914b00fe035c0448fe087c30fb49028345244202021edc2e705510eb6318828312ee1c4c4b891f88423090454f858301e220b402183ad013e1f4c3d1877707b60f841f183530bbe11442f1854b030e064c139821113190f8e04f87dd0e72189c19d89f887c32a7c31389c1137a027c3ee87390fa61c8c29985e72ad2419c25581d905ce0afc19d8b4e87b70eb44ff809f075f1f7439c862706750eb608f89d9153e160c078882d0c4e185c31987dd0e720cec08f89fe86b709ec5824343830e0ca2192d0b5205e41fc60542d38cd6015210dc273260a27620c8c1910c8a108210ac40111ed083630b8be4840b030416841a1a546143a0cfc94d065105b617780130821037e09c829680cb019423680df05a60d6c5a088e1184216dc987809116b9037e23680df14c2081487340df8b0a11b40c385870af6037c524816d13e2280c5268619258a3cec2d281d9208d05b62c289c701bf1614106857b08da067c63c80650aae154c0d081870b0e05d43ec87d10fba1d6476b8739042a26d40b682b1180e000c1ca89b91392120c02682ef1f5e51ec8e684d70cc602b4112850701be0eba0b6c1750fb21d648b5860d02da2d945b18b73083a120c6258b69007231044fc8343069e0eb20b6c9b909062724063816d0b4a26fc62087a4842b05d43e9870b0c1a25dc7ca828304c6418c4e5420d8b0a11b42a981870af600dc4e089eb06521c2438987210fba0c940ba8267149231cc67e8c0f0c324b140ec849080cb085423685570436081410680650ea6174a10dc46d0aa618342cb90110b9a163c1f4821a842b11b42ab8659042a0fca1cac39514cd0f5e5a581b314e50b6e17187b71ae2251c0b28ad906060b6a1e3c25f2b010c3633b91a3061a174a1dcc09f0fa61c2c4e4839f9f2a27ca1cecac709062a021cbd3d121b63ec203dc19700f50e567e48b3c871b04bc113808f0daa0912120d16b0b66298433b8d7d284613e412083398ea2439a180ccd100410bfe08e8118858f35b4a6885588443027c3e986030f3e4a5c896412b85fe1cac110409f825618d49cd809f0cfe54fc29a85b120360b1c19c840b269e2a140698300867307cc80d85b10a6a54fc33f94bf211e3bb41cf8a850603174ca5b9102858f10f419c94be857b09d418081c3055105d69cd863482572a7c04fc6390c6a17547ce8603013e05d401c82bd0962103c0c382c7090627045988cc1270a04ac03a42c7813e0af431a86151f3a0b1c04f8175057a103c0c384b1007218d42ea8f9d0c0615fc64a8c8917064ec4095807516150b1e2c38cac857b05d401c86390c6a18547ce82bd09060b1c2c18b3701423402163ca0f01422c2a15eccf701422cc20bac6390c6a18547ce8631194a160c5fe409f8c7218d430a809f02ea0af4513847d01e2160c67988f101420b1c596825f21cd0af65379423013e18e431a86151f3a11e42418fad0b06238c75a863119ae028458e4175813e18e431a8611086600e41be817509060e5407841758072027c31a861108660df40ba86150bb6270415e8b2b19e63d74173896115790af633b80a1165a3d7418282e5057905d604f86390c6a18447ce838d086600e41be839718e205d457d43978906245c1cac71f04e50e3631c86350c2a18c45f6858314010df6307836f9e02509c79a84608407192c190831d040604bc33c412b9e4e1f54095436d990a09d483982e30966448c2ce8a0703ce32742ba939316b9005e00b902286d3005c7fd4367802e565a06fc01701bd0d7e00b8db4845f005c1174341802e3de219bc01707e90c1e00b8f7c85d7005ca9e42d7802e1a2a16ac0170d050b4600b9210859f005c8e742cb802e1092164c01723410b1600b87068557005c7c24297802e3dca13fc0170d41096e00b86aa848b005c7e84243802e1a8a110c0170d51082e00b8684840f005c7724201a0e626820ffc2050ba507f601b858a83f711a40508f4c8357270480489ea824b495c28f407b8b3e1f12017c02f024a19d430f9497291a3ddc05d8474805f049429f8581005e2da4569891519ce2f64536402f8356149c32e8081024a245403d859f21aa1ea43d5877d0e2607ec0fe80f9005e502454f85e704ca09ac1448bf717a229f480682eb080e403c96641fd83f6049448a81ab00f6167c86a87ab0e2614fc0d282af263a397c5e8825314f907ee0fe8ef7055a19740408125122a06ac03d859f21aa1eac3898f95153e07ec373891d090a2aca0fec125122a06ac03d859f21aa1eac3898f950a7e069473181fb04a626320fdc4ab182101ee03d865d024a07ec48a808107463bdc1568927050e115c58b41fb8cba020477b82ad124e121454f8b2280f7049452c81ab00f62b920e6c6750c3e182c14b41ab8b022e8c0928c6d164e1b9c55b41458b3e065c99441279a4e49ca092c61f10721c0c2d99067028e4c9a064c2af1eb100be322802e810328e4040809b9416162451b40818192049c078808116d22d5c2c18145174618a499287dd0e720cea040c1251876160c61e86150102026a092c267146626342c18193024a28d20a2c11f17f2160c674895f1569032609380f10c62160c2558245023e0ac406441278b0e282a08cc1a504e5) (ReplayFast.packedGroup 6 0x27a4081827502de269c17181e7112a426497b8bbf1daa423a0b7c0a11465054607789e90a5e26fc0a885870432019c0c3848323964e9c4ea4151937e010c512815100ca269a0a8c2411472161c0338483250e05444ea83b503ee472a0a8c0150a5e161c033824114723edc3ed879d09061f7439c81552292037406c88350fa61ddc38582750c5e106c2ff842b131a11449ec8fb117360d24134814d05e60b52077c9bf01de061c51b8f950e161ccc38987dd0e123b5c04f821b048228e47e7947b0a0a4732077c26701de3e5438987dd146e027c10d8587081e0eb2077ca3701de1b6429f840f0b0e15ec021808900ce05d451c848308361f74177816f1fe6359c3e18739106a0c740a681510452168c12d4185802a0612115d16b18ae14bc21984cb08c608aa11fc0db1449086e08f8a328423064c1434201805e1fba0c7c18f292107d61818120837332dc6bc859f161d058600a863104e60394219862f06dd040e25580e180e2047c4ec40d18a7a008c0f6827b06b606e497940c38a7a008c00c86bb07820b92038c28b023e27fc30b8071075e18d2038c28b023e01c452340978f7a1e4c12d82c9009a0a3a038c2f1051601c41da824d0cfe3ff2038c11f05e2185c31a91ef0fa61f443858ed71476134c51983170436270a035c0ad0262081a00ac097040201c432b8935202a466c081806b021a005406180d102c20054306860b158503460388d131a2e07d400440c38c1626ba035c015020601c430686570c16183c6b691ad043e034412780c2802b040c00a810f0c160ada00ac60f0112169410884cf04a2512c3348211082a183c04480710cae08fc00a80e100d508fe108825104fe014c2d284cf2896183c0448eff140a08fc0388d611aaa0c6c6a1427f84a208fc038860d0c1635542c5919b126a156c2b68d0d1a9605ac6a8425182061954327860f0402019c128810d1a3e148c41642518caa35b41538272842308442f585ef076e11aa127c60f021a03a2108c2110c1e18342f585ef00ce20b41278d65007a3e1c235424f8c1e20b43068d691a8a289c1a98a3a84231954327851c8207040c100c3b71261040e6ae82011ab6040c6af42019aba019c10083a51ab1080632a860d0c1e00f41bc837f0666466c1f7415fa4161a5c90041038aee0edc6ac80f18756019a04bc0710c9e174a035c65500d601bc04b8f1681c3182c8b88273109d01c6070807118c6182c158860d0c1e06946a38ac30fce0c640449441049e0bc46ab40e198c617c4070823b04720aa2070c071291a525c3a840df92da028449440c39586344a05bc60709a60cea033c0f10b02019a04cc6050b3e4dea033ca110422019c04c89f480cf27d40788585141e030c0af8c851372261c0339123002616740708a0680cf26e40788585141e19ec0c98067035a037c07c8fb3016e273a06fc90302c603a45e087f11b8d019e0788585141e057c64291230b3a030c33d88cd19020cac4e780391f6631f44818957029e019c06d86c10e661e640818f4702aa4714289813705e6135413f4099930e03c42c28a0f030e0cb41fa836d0516156c92b81b300060abc07c80b705e219ec061820101be295c3e0826304da2d448348375288a1a3404c40dfa4760e847588d2b0ba502de0d99001283206442338bdd016e094412b85a7018a037a1fac01301850db64e780f10b0a283c2938619018608040af80f10b0a283c0c38c8520f6167492c8b7d0cf6261c30589b9140e0db407086c5193a278c5048a0b2a4a0bbc133833b885a3e3a195c1930c3206440d9826505e20cac5ee9001016e0cec123432b85e2099430c85270c0a4424a0c87f50fee1ff40cc818b0e161f1c38c87b10e7215848ad80c528fe0c7c19580fb025a0da21f1c6050c9a1c4c3cf87f50e2e186429386952596456c178947f1eb61cb419dc0c50b52169c07d82d08187261c19d8a0f07c62b340af8c8501850f8e078858502be3214507842713410cee2c280f084232854100c51901e1057e0af89b882fb192c884856923761fdc0e787b12185057e0af89e301e216145078267130e192c98081932381057e0af84b301e2182c33d820082bf26e44c380f10b0a283c37389f481e3057c5078a13023e057c5078a130c06321404f87d502fa084419d87bb0b3a03c44d08a070dc207f2078ca0f0b3a03c44d08a13104626e450389f507c2278c08e88952a4a4ac21f0c613045d0cee5098a0f137225bc4c3421182be25720bec09f0fa6283c85289b882bf284c0af817d03e2090401b89b90422233c5bd42118482284c04f87d30e16261ca358037042204744f142119426027c3e9870b130e4f642f3852f142a282c5738a0c82bf057c0bec0651341057e509824102fa273c30b80370a5e32142bd89870c6a057c3e985a10e164f444e08b7717062dd45bf813d2abe2de408e8b5082fb273c2978219030e25dc4dc415f8c06010c9c44123a13e057a044c24102460224318821106760ac44ec8a4313fe26444af81b3175604244f689ab26e207240be90688677027c3ee87390482048c313833b13fd048e08f809f0fa61c2c54f80a1011208440918993135a471c44689ee824702243138615023e027c3ee873920ce12ac87382e7049a0c744c28d0b13c10226318824104222a7c313865d138219dc2d9906722660b9c2c589c50c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a19dc01515b9011600a8044866700546814317802a35fa189c0150b9d0c3e00a952c85fb0054a9942fb802a536a175c01518810b2600a93fc858f00548c342a7802a5252143c01528b909fe00a907284f700549e74251802a3d5a11fc015221d08de00a8f00845f005432d421b802a17fa0f6c9e701b626d2087c8f327da0c62029cc971e4900fe2fe8b1f007e488a008c631056e0144087810d045e0edc029801108e506e6682889503ce0e0477f9058802300542678275013e1f4c3c3821b008652fc00891dd230e418c66d842b005e07b411b405388e608bc0298051099e161c00a821b0086022404f87d30f0e160ca5f801123ba30d48c3906319b610ac0178c3f037208de4aa8492800b00540118c4115ee001477d41e38026341464b8d528373022404f87dd0e721f4c3189117241a0b9ca3490ef23de42046c38c6903c6010c0dc936d1a3508be31b90aa843742a401b8a85006a13040b881a4841b1314017417781c20194070857b02ee52ec318821b0112061c0338037105a083431987d90dd61f4c385823f045e0e746c98bb706262d32117c0e1043608bc0bb8f21005e019c01b882d0af60834319852f027a08da11fc9c12636275a11bc0e10af605dca5d8631043608bc790802f00ce00dc416820d0c661f4476b8a272aa6169411f904682ef019c0708037043620b42bd8089041a18cc3ed879d0fa23b5c3e987870eee1c2c1a28237005e4884513825102ee09ec13f8b9d26362fd213fc0e10436019c01b882d0a5e15ec10686330fb61e741a282370fa61ddc0179221144e1e1c3e88ed704a205dc13d8ae70bce0eb44de417781122b8c568887502ee2c8213dc18d1379094601792210112519c42f8a6b14f605de0bb91e2846f03844b9822f81c214bc163863105620384010821b00ca48ac6c5421b81c2086c29782191ec2155c117825123323ee4672823684a3155c7b0852f1852093e11b823f80763ee2117c0e10a5e08642ab91e6843701940704211827a262a103cb85214a2c32100c5b3242906e659a8b9b158901c603889d8835b02b4103417789a6436425a84d329a6554c62590bd1c260bf417d9521083e0bac12287631efe3f8c8458495085e0efa0a8ca3b0273291c7978a2881930994178870c813712140334081809e1592017c0c9006e28cc064867f13f604e4040809b0c0a05445d29415005e2d0c2c08a39174618fc178861b02de2e1c7fb88d70cca131c5c9416f802a086a0a8c0c913f604e4040809b02a22ae4a0a802f14fa160451c85d9156e0f8c81681ad1e65054604d8a370b0228d40178a390c7e032404094150272108445691231e8a080480c41398102032409c8151282a05bc0dc81770b3e2e846358bf9150a2ad40a4839682ef04e40b780c901020544a0a864515a62c945728af910f200bc2c08a39164e0cac52c416f827216140a8c09b01922ca42cf816e8273026c09c8c6f02ee0054064859d0422316209cc015013603240a8813919d616741088cba82a3161400a80c902a22e842ce8b870423004c6814151819205440409415042208bc2c08ce917f616742338fe9197108be064822f02a108460648151042208be00a80c90102505455a8a7d0b3a2a8c10dc17f1a05084604080c9282a191441a8a33065627520a8c8d5147103be1a980668137005409c815113f6027c3e9809b01de022451c863f019213f436f8835146628949e6902b134e28642648b03045e27a20a8c0c9006e086a04dc0c9013603bc8178b69011228e4064811f013e08843e887dd0b3e167476b873915a62e1c33f84c9030a2d5ca3d9217239903be06480ef023e027c3e9815104e6061c1088ff7170e167475942118e161e8c8ec828301ae179418788c882a303240a8808122e21192040c0811211054600a80ef023e027c3e98211214a03242638081047e0544581892682a3007c0a880c8847f08fc077811f013e1f4c10890a50192138c577423f81920844077811f013e1f4c38594ae83b71f7439c87d30e4651ec7d781db181d08460648081112223ec100c15108c9033e17180ce82a300546818a8504b2030a040c08101df0544064409b806e2e82040c9bf013603bc03380810e3e09cc2768a188103005404d80ef01024f344d380c909fa1b7c51293510b8a12cc581892282ef1614635409b81de026a0b7c03719d504e601b80c881df03bc06484fd137e28dc36f84890c661f4c3bb8139047e28948b385e708aa0d4c0a8c037146504e606484fd01de28dc36f84890c661f4c38589bf01f245648f5942101ae01b48ad89d481df161451980c924ea16044df83a301f20abc4c68085144a11fc10840c9937e03bc0b780ef0b0a28cc064898d032628c44fd81391212053c0a88a390c7e05dc69a88f3051227a42cf870b0402269a0bbca3102722424077898d0b0a28cc0a88a390c7e035c11f840702ee2862100c73307fd054610080ee819303bc2c280c9005e28ca064c13913f603bc33d8a39146227544848bbb019208fa09cc0ef0b0a28cc077867b1f6603bc0178a390c7e18240a88713027219340b7c4b31042010a09cc1510e161ccc38487151dae03bc0178a390c7e27ec2cf89d504ca0bc430d9277259651fc78e831f063a0a542048139046602b404b8207065616aa0a8c9d51eda2632077c9fb146228dc07781510436) (ReplayFast.packedGroup 6 0x45f40899099073d050638f812b802e064c4c581298e3e02243208603023e027c3e980170f3e15140c987d11dae1e1c024853f025210b41e08647131d037e38f8089002e047c04f87d3009214fc1f9914f068a0dac1ae8405163e180409582e3131604a44c283c11306192c06f80428257047c04f87d3002e0fcc1a286010092453c1b5835d163e101438f80890666010c4c58129830e1f7439c87d30eee1c2c29f9289130a0f0414081db12c6260a006c71f0252022400b811f009200344a886690256028417382ef112a04ee0f688fe82574a54513400d802e047c04f87d3009218c48ec81870256079c13a8d232132338483082b700fe341417187bf21123b54006412b813e1f4c3858f9713d653dc4f340c7813e1f7439c8faf2646031a00bc049002e43e40914017823e027c024802f007204ac2c1811f013e04a40178049007204ac1d18089138204ec4e4809f0fba1ce43e88ed707a6184c050955309a60b9c11a88950282005c6648c4a82830bd417c8b4e802f0c1c00b80af0f360c844fc413b809a013c579889c82571f4c3bb80670bbe26f2094c049020b13241998349064d040e63f82cc8143027c3e88ed70fca3d4c95485a5073501b6254802e809301b427e80a1133201b4081811f013e1f4c08286431296138402482e509960db427e80a1133e202c1f089b0820b012403684fd01422672081c06d09fa0284024899d00da13f40508089136201b427e80a11332047c04f87d30e1601b427e80a104ce3e54ab581db133d037e177814080db0f74036804905ca0cca036c11f013e1f4c38587a30faa09cc0c3894909c216742a4854f0bca0d54141806d1e3e4db4568406d8b3a180c0d340498a7e01b402480a101be040c325819a8207010c25e84b5005e450c09489a281bf14fc024806d023e02840bc812b01be00bc2ce809f0fa60474139815b040e18bc5f140df83f6027c3ee87390fb61e74361828b0572040c08290bd01be120c033871f02c1041657f8105125904ae03683dc820b121c83e919727d2053c0ef80b1044e0684082813b09a204aa0bcc11f013e1f4c30185dd0f3e3acc1a281870c8200bc790827280db14fc081811f009205e48ac942100da47aa0bcc1c1023e012429f8179064a167c4d288f926a22662094c3cb0e3e10d469f8128834f0d145da9263005d05e619282208093069c139804902f2078c05089a483c7047c13a81a704e6414c38041c18a7e0bfa0bcc4450c06047c04f87d302f209cc0c38949038244ac0e3cf1f0f3d0706139818720fe0aec4d1417982b60126264853f0091056e05083dd0af2268c23c811f013e1f7439c87db0f3a1f4c3bb84450112267c4d88155023a00bc2ef8f2f244234dc625414195da4a5c8f78149096650ca067c59d1cc9012600290a8806b0224017809f0faa180c5da822119624d9425b896f1541001600280490a2a145c27280e102ba056c06791710146015401a82e518fe52dc64b82bd0ba6042e2fc829c819f09cc0d28055802608ba024c0e106fa00140ad8473211e012433f934f04e62f2402a920d0ba605cc11c8392806b00140d28035062d0126070800503e6056c3178eaf1df6544c0ae9099034a09cc01a904303d50016024837d01c218bc00280cf266a0af467181c102f20592067c00500920dd4021837d01c2027c3e9870b0c5e05246b887b71b12516c15282a129860c9c13b86a700ce20b41c983f1215a4174267910307c606841a1821e800b01241ba837d01c218bc08587b7019e516c002954303de17d417e40058c5e35c43db83271b12010c04f87db0f3a1f4c3858149000a34642678141220641741c8821f0a1e0d0a002c62f000a17f43e79512800b36243db945b0c5e001400c956f02f205940a0839308e505e61c98b14800b18bc4b58b1f000a55bc0e08028819f0384024837506fa05240678275013e1f4476b87d30f0e18bc17f802f0b0614d4033821b07c610ac1ff80eb948e203c51d40cf81c209d41be80cf05b5012607083fb1ae201240f180cf816a02f42b84049819e1edc0e3837d0f6e516c07080cf1ae210041fd801306ea010c04f87db0f3a1f4c385814905524834131908f099e0504881905d09f6087c246818703520124194828307ea44da067c7b707f60df407080190046009c13b80eb02f205cc16382a9019e516a075c0e104ee1edc6b8840107f6004c20382a9222e35249e0847301d61aea203c13f220e2ac2200c3fb0026458a1fdc37d01c20fec267927b005e0ffc52384d314750ffe05083dd09a626c21fdc37501c2027c3ed879d02920ffc05083fa87ff010c04f87dd0e721f6c3ce89ab14760fd45568fb113f10fee02189a513520fd623c850e87c7010c41681a114760f7605089a886eb0df4070862f007255342198141280a450c1ba8be30e0209ca1bec0e10c5e022401c843320e20df46c4827309962a6c380439b90c600ba1c8c089105a019c353839b07210f1649d89c687832b544e4434f869e019a0d5c1ab292627021bac4c306e90efe64d8028876b08dc0d443afa3ae03921d6c11d005d0eae1e2802e873b12dc9bc439789d20e5c73683a71ce10e5e1d483ab1cd50dfe086918481fb3f542914015802a03f2161c01505850a7600a829c801b00540064375802a0f721b7c01518590db600a920e86b700547e14349802a)) (q (ReplayFast.packedGroup 6 0xbc10d842b15cd00460028999000a00dc4e080690a5e00944ad8241002200d413a89c907b6028201ac587000a0904012803702ea1f4476b89c1139251dc1e4802f004a14bc31895530b4a53fc7dd90fd1e1e1d4ca5b4011800a090401b938313922ea494b4005809200d40d28075015e0634002800d0c6203a48c882891ba21c4c15987dd013d001601a80250c62162c02480af031a01d40448035034a09cc0068025000a2a14063817512ee1f4c3ec870b0dd60a2406b89d902223e0400881f903ad02be01a800d135501d601a81a504e61c7c02fc631004a162a01ac0750092017c0c6852f048200dc01a8069013e1f4c38582830652179c4b9802f15ce0e7a03ac04900be063429780250c0601a404f82750fa61f743ea870b0e720a0c2f085e7048200dc069827312b602bc0218075058e0aa401782e71736288c5738c5a81a700dc120805f00d209d4297811d005e01240c6809f0fb21bac06994911409034e024818d013e1f4c38582830bce1f7439c87d90dd62b9c4fe8253173618bc54e946e815f28f4034409d92e600ba02fc037006a14bc2c3824100d2017c10c8f610455017e31880431612269401281750fba1ce43ed879d07a600344d889ad133e202c4d4929700be0554050873d05e60bd4121403584e6061c29780251ec209040ba87d30e160a0c1318587049e14bc1638176804b00942bd80e0804b15ec01a8119006a0094aa185b10cfe027201ac025006a09dc13a803f8dc2550c2d8867f1d32174a012c02501a614d466d85b1007e0c342bd809f0fa61c2c01a8275004a16c406a802f015e09e413b953f01ee0eec13185fd0fa23b5c00680eb050a2ecc5b68b5b09a64732075c00d01ae319409c403f804a16c406a802f006a09e413b953f01ee0eec91b95430a6a336c13a82630bfa027c3e88ed70fa61c2c316857b0092067c1878e99283a03ac7a78651007d03ae0068b3527b22eca01fc00d007e0dcc0a8403f801a0fcc01f8150813b07fc1394025806a098c04f87d30e1615ec139800d030e009201ac0350a6a0b1c0178b1b0c5a086c215809f0af6014e04487d11dae1f4c3c3800d01d500d601a86e1006a14d42bd8b1b058e18b410d842b01ea02bc08b80d30a6a336c049809d03d2070c17680532add045e26485b10cfe31442e940f58a6a00bc044809f0af600345738a46806b14d41638b1b0c5a086c21580f5022e15ec044802f013e14d401a8b0715ce331a08bc0f50a6a0b1c0178b1b01120b24316821b0856027c3e88ed70fa61e1c385857b001a43445238273101e0d0a07ac535058e0b24316821b01ea434437e827321fe54fc33f9303067d03d629a82c70c5a086c29a953f0cfe055c19f40c78086003466240af801a28ea024c0af0092031c29780f502ee4e9c09540af8b0e031a024c0c700ca03d409483ad0252012409e80af0906019c38f898a815f04f402484d3096a04a406380f50572420c62590fb1ec61f4c3ed83fd046a1e1c3ce90bd015e04bc0a083bb0926125c21881171efe201412241419e46262a09ec04909a6031c23c8f2f1ec60eec5e74129809213f440a897d18c2262207ac00d132225fc2c3812902ee027c3e9870b130603d47ca41298b0e04a44bf8049130604ac7e79083030e00840bb898b101214bca5d8301027a0d8c153802e825702244cb41298092120c2c38066823f133c067d0ed005d012602480c7801a2642034c58702ed012601b898e801b047c034811f018e04a404f87d30256061c385800d019e2e147ca80491855033e4a4809f0fa60034301859d0576071a063c129013e1f4c3d1812b030e022400680cf018e056c5c840c7813e1f4c09581870f4604a406781410cfe00340ad8049018e2d4a024c0490a7e0b8c13a814c82b7027c3e987a3030e033c024870b001a14fc7ca828313ca098c171814d912a42641b781f4828300344fb4129813e1f4c3d1812b030e00340a080cf13ee00340958187013e1f4c3d18141019e02245118613001a04ac0c3809f0fa61e8c0a080cf00921f7439c87db0f3a1c2c09489bb050618048ec8829143609ac1348357069a113c44a8ce102aa0b9c50f868f0fca0c7c02f8229029a0b52094c9bb013e1f4c38581288283027c3e9812b030e25240068a271296285a095c00d04e504a67ca89e481bf0b8c13a811d03ce4bd203ec4cb299e214a034c03900910036024811f0072003200bcd0519c2079c1c081b920c23ac41e185b5082d003600680490a7e18c40348043001a019c0448017023e027c3e987870eee1c2c024853f0c62162ca9f853507760f2401785df144e28bc0ad8193042101a6370858a801b012406f8069001a1c7c00b811f013e1f4c385853f025218041a28f2100fa010414185e702c200bc044809f0fa23b5c3e987870e160ca41dc95530b4a13ac629404185c6079c068804080fb01f4034821304120ccc09583810786409a095c089005e027c3e88ed70fa61e1c38583290772554c14185a50bce13ac2cc41298092037c38f8089002e064c09582130666010c4c58129028104ae06f8069001a04ac0b0c4c9215209645b8412b80921c7c044812b0283048c017412b8e3e010c09540df81be1c7c0448017023e027c3e987870e16012425984c9098a00bc0a08601068a0fb41dd815b07aa133ca5a415b944e0a0c2f382630932) (q (ReplayFast.packedGroup 6 0xe4265811d01ae0f9410d40d78c5e17ec13a94bf16760cea046c047099600e40bb81eb00a604640cb811d0c8212cc4798c8b0279011e851808d2072035c02341e392ce1c2206bc3df1f66555c1d982c2811b035c01c8433011a046206bc053007210cc00885252146035c08c81eb0b3e4e52046c08500a6000c0cd808c81ef173435840d581aa108407b41df8242049c8e441558b3e07b20a0c32d179904f6302844681c304f40a080e10c7e01ea036c14d041a41e40aa806d0046505a084ca990b0a070c0ef82b1021200d20efc585025500463178010839b18fc3f18785113e4ad430c83bb2a7e070a017c20d029a00ba033c3b100cd06fe1c48066837b0e2c03341bb870e019a0d3c34700cd06861d28066833f107c03341838832019a0c0c3a900cd05e61a5806682e311fc0334161874e019a0adc47700cd056624684fa805f12b40174155895e00ba0a6c3c9005d046e08d802e828b0f3c0174139894200ba093c4ef005d0486279802e823b130c01740cb887600ba058c0b10195040e053815881e7181462240e780960da2065c3fd06bd02362a681ea810b032c04680e702aa0214315843322b212cc29a8287044608fcaa140e781ce021431580cb011a47ac219942122b2069c8a18f3d208a0f3c29a828704f634c2073c0cb011a47ac2198371151e0d9426f81a6810b032c04680851dbe069a042c0cb0962032c38f80e7038602340f585270232021402981450069039e06584e30119032e0bc808d213e067a046c08d02c2056c02183711e4102360ad8161023a07ac0ad804302c2192c044812b00a6064c6098aa480e7000c0384069982e46bc606405d96ca2e3459f8541159d0126024858514e1000e2d980030b0a01cc91a80030b120174046806901962ccc0e640cb8006162403380730b0a06941cb86770375000e6be805d011a4dc400140b586a2019a051cf9501110236039830b0c5216cc89984ab20ce08040c18147081a0ce203ec59f023101ce899835880df27644c881b31485000e15881e3000501a6313820120ce051c87990e680bb439c2c185b90cee1e0ca1191330af6160496b81eb00ba2a7c0b88f5d005e1904033824d05ce049c83a817703823c1c1a8810280bb3d7402e823b024e01a412f80130af6458c1fb80a280d33d7402e823b0176098202ec5b90ccd005e05a81e700ba03cc00b806900ca0392034c0f32a86070c08e871f034205940c3806503d6149c0b0907a802f02d40f382e300d21b1438f84cb20c205940738017037e0194068806f06460b642fe808c80df0b8c068806f00fe0f9c014807d019601ca073c25f21c501a605a803903ce550c32281c305624dc4001804d03be01940f5859d02720384034832b029902d605a8121030207ac07381ef037a01740f39543038604840c082e3042e093494d80b500860b9c08181eb00860ef40104121816a0484073c30501cd048605a81e700ba01940de81eb03de04820dec63f00e104860f595430386149c0c3849c82073bac09c40b5816a079c171858722c604841e38cfb053e0c0c081838082430b8c05a858722c6079c83081210bfa17dc13e82fa82430b8c2c3811d2112048416f40b5816a01940f540b580ce047401781e700ba550c0e18527016a00840b281870a961ea43be94110245059617183c719f6005c14f40b586a6008202ec1e700ba02d41718349006e085c0b2925926d50596171838e816b017433f818503ce36ca02ec05d016a051c28d413f85c60dbc33f8185006e0f4419683cc816b02d433f824902c902d601b82e3061207d489d405d827e017405a81f3288219dc1ad9279037a14547f341f58c4e535a0f9c13f00ba097405a830524f20596171836f0cfe061401b8b5d24b20f3205ac05d027e3ed48798779027e49e402ec05d027e02d487387b7062902d602e813f02ca02d42b8405d80ba19fc09f8bc90cfe0b4c2e9405d8cfe017413f41ef8b3a04a20f6c03703d5001600283c4835700140d541eb800a29120f1c00516b1077e00283d680c3001403041db800a24420ebc005087d071e00286dc8387001452441c1800a2b0a0dcc0050d21069e002910c83430014678419f800a30da0cdc005102505e600285e882ef00141074175800a34720b8c005197d058600293ba82b700149c84157800a212a0aac005109d05460028c18829b00145f44141800a2c4a09ec005171d04e60028c5e825700144ca4129800a2882091c005147d046600289ae822300145f94101800a2afa07bc005158d03d60028b3881d700145ff40e1800a332a06ac0051811034e0028af0818f00145e340af800a230a050c0051771027e0028ae8813b00145014089800a27c203ac005151501c60028a4c80d30014553405f800a297a029c005138d01260028a72806b00144ee4025800a2aba010c0051459004613a821a800b0044002400d815a0e32002c00d00e2001400991630042003404f80390c5e1f4c385805f004a09cc0c39259065a0a248c8805105f610ec0b8402580be027c00280390112004c1db8123066652fc8ee802f0856014a010c00d138600460328005801a00144e18005002204040338021297614bc0128345043209040ba87d30eee00d45ce8a53013900d60028011020205dc8b5802129760d8c2978301163e00dc012824102ea270429789730c5e) (ReplayFast.packedGroup 6 0xc4415c8c4301f20b9c4db89b312fe0174364883f1e5238849fa82632b0a3c4c4cc405d80c638aa00ec2e700ba014427e816311f626f423d84fd008600746e58c5d045901964de80638052056a02ed57f00b9018607c805f855e008202ec021021a23ea028c0511381014e0b880ef00cd01460088589137a00440108051055a23ec00881710b0a270c07780670eaa1ddc910803680a300442c089c5136e00444de805100a618fc0b7805d00be161446b8a7080bf00444de805100a605bc02e867d036600cc0088d7b0b120de41a78e9080bb00440bf867d0cba29a40d98585171601746bd8e8d0622511462181e7027e03dc2cc4053802218fc59e8b490c3216145a388d7167e4d3c54284cf0292308a028c9b30022011c178858100222dbc1ca8a6700a22b2c2c2925d16d9014600880210cfa0e5401489bd030a0a645b2834f05463a42023cb81289901160b8809b144d00fe8cd81668073004413a85850cfa061444a827f21320f6418192592a9d00de1d58010806b037c92c816480671614008402f8b020042015c33d002100a62c48010804b27e403189068043450400840178b3a005a008c0050021005e05a908c802709ac16b4011813a004c0298119000601c400880468027000c00b819b00a60214009808902da01c2009c0210026168408c4013802604a2010c01300ca07bc0f54013800601c4012805304ce004c15c802103d6192c01580290386550ca9f81d9077605340d582bf09a61c9c394878b0ffa4b7c249402b804a0bbc04e40298c32014c0098025057200840f5859f005200ac79f87f50ffa1c2c39187390146402c04e831d28f6062c0c98ff48057044c267802f09a6048a014c619004a014c133801305821ca43fe8123066a047c79f4013804a0ae4009810503fa00fc0f48116804b00840f5859f004a00440694025802e0222009c00300e200d400983330052000c00b831102ea160c0e1802b024a009410680cf0242453c01b812720ea16dc0f0824a804b070c01081eb0c8a0094057815100ea031c1958052804b070c012826700a5009601081eb0a4e009401980eb016e0442012c101016e009201bc14d019e3a540ef4035800600a401081eb0b06070c01585270b3e004406980f5038e027c02f803384da19240d991a90f821c5c267848f019d00a601081eb0b3e0464010801322c6139c01a82eb0052166c0f283be8053004c2c181c3000600a435d81e5006605cc10e821707d20c4a019c6bb0b4a09dc029801700660aa40c382e701461c2476b910900e100a60108013066600d4175806122c6139c0288028806b17e400983330b06000ca5f908f073200d403f836b07da1d4c01c858d02b2174c0a3810a806b17e4a5f8399211e14f42fd801322c60ccc2c180030c5e0ed47f08aa90a5a0aa401c814702b100860328011006a004404480730022161c02980370af6070c01082670246055c095815b008a067c28480dd01b201b4a35811880db134c21686190c8a19243848f271dae1eb40a983350cc214ac294811504160cda023c089088204aa01ac52f00690116297864b09a610b48488f4107760d14a3b8558806b032c0364017802e313403282e303ce225468a8bbd20d20b742da85fd0bee09f402280350236050483082fa806b2ef42da8c4d18fe41d401a8570808b16d40f382e3042e0334691825f062604e4041801b179900d60f3890b04fa0b8c16e8d15012201e4a97814527c5004600880350006014c1328119013a01c41788961025500e6106814d07d5004602980850232000c038863f002201ec0f5401180a6001401b812304ea046404e812b000601c401c82e7055206bc129818d0c120214297916b0022032c2698021039a1684094857b03a2070c26e8d530dca186485c80c2807318fc304808512c24dec5cd80990bb616840aa873103d604a40918ed70536033c0a684cf1481003e132861b048d0016023800503b6023403e80d500720ad40b180e503ae05da002c04700fa004c00280d5001e10cc07283af23ce0d84071916317620112046c4e300fb03540d28005808e03540f5800f0866000c042810f000a0d1405a93bf01c10016001810f01ae011c06a81eb010a00140848f070a9e18fc2f087ab21820282002c047000a03540f5810f01ae10cc26591e706c2453c5b5807d064e030c26c85a50b6206bc12881c30c22149c86190d30a9501f602380d503d6000c068807d0119043e023800501aa03940099003075e479c08e8464800b011c01c82b5027a043c0b181d71c5a011c06a800482ef003c02381b90136392a087c039000645642639421021e138c33f8ecb16c23e0c77986cb27a61fac29083ef207e51145b885910da104f60238039056a000c0ba8311064e05dc0b1813c82ef0ccc0874005800a07aa09ec1d71c81047680181e50de208741f3859a811b011c0cd808501aa02340f5410f81aa003c619410981aa011c072817681af011c0e080d5807215ec084400f8b0e160c0238003038600e438f800f02ee07ac0e0808501ae035431f813d1916043a06bc1c103d6149c38f8177000622f4050408d83823c1a023c589008e18842c08452808f00e431090f7021a450201cc08d008e18bc01c8433109208dc0d1408d808e02340238377007200643e490aa811b0ddca5d4047808e023431785890866)))) (q (q (ReplayFast.packedGroup 6 0x1ddc39c87f9063a0c7c93b8257029204c416884cf04b603ec07f814f0f2a136c8a5851b144d008e02c838508e611c426780cb1a8246f493b812d04ae1fd43fb82430f0e1ba40e986c7032a43d4692849a803b06cc02c82f10002186438d86930e321ecc3fe873518f649dc18e831f070a133c098800508d6032c07983350162007200cc6190c7e1f1c38b9450801f149c02c82f10b4e16a430c842b0bce003c0d994510f821c6c26787b32b1231ea007c5e705e2186400782930e3600ec3d9804d0101003e215805900963e6402840018b4e16a430c863f0c1209940008527001e016400c82f1006201340d9803b00ae51fa00cc2650c3218fc30480010a4e00643e38717052a064401493fb0e4a19cc38487b9001e14fc14585a90cba169452a885b002a29dc54182910526551c7ca8f97036a157c06081d903ba06642cc86f30776082c0bc832e8033006402c800f0002149c31f85a50046157c25187a100b601a637b8984804710ac02c852704ca18642ad863f00d2128c2b287a10f6a1a4c14882e705ee008c0149237299101a60d9898480cf192c22584490a060a1202ec9412635016e002802901de27e2011c55b235e01a45de8af4801f4d14000c5a50002003c019805503e209943f38a93050606cc38786eb22aa51ba007c033000216a42d3800f0516156c037400f85e209944b08609051618fc78e800f0f821c5c38c81310e161cd498d831d04aa07dc3cf850100be219c07c8340800309942d485a50002016c17894510e321cd418e824d0045016e019828b00be03e40d986190ab619744658afd0d76072400a8c1515be46a421487170e161c8c98d805b2a8e53ac0c481dd026605ea00acbbd20d60b8c0f38007188617e42fd85f31a12005202dcafd0516197498d8187000e0c4456f8e0c800f48c45de906b03ce51042fd8574800300040198a92800309942d4861905e2016c0258001000e021c14a8bdd0e32067439a86db0e0a0c7202dc05905e2099430485a70b52186431f803b1e3a51fc2ae805780a2133c01e87330f8e10ac237403d863e00f418e40519a8246f401ec12d035900ee34987190ffa1cd479f831f00d60c72018c52704ca0bc430c800f05221f0409887170e361c6438587b30e6a3db42b2831d009e06b2010c531004100b6086802080230044010402780420bc4132828b032e062c0c39235055e03e401391bd24ee1f047948d410fea06dc09680ad0e16456c7b58704804f149c178802d004e0c72016c4cf04ca186c304863f0e661f1c215805908dd009e17882650c36182412692311306009c96590370d5e1fd40db81310e161c8c882848f047a03148ad4027849a1694011c0550ba5007e013801f03e203a401980290046262c0b881a5246a3762011c1f1006606940148023003e03a41299235218e373a013c029120e23dc47d801f00660634144870f0f4e24340779176804724044fc801f136e008c0218985031a0a2438886c300520114083928f01de00cc7a64023930a007c4db818d00520a24388877d13f205c48a58036803f08b401789430066085412981f1232201dc93086ed0f55006600289f880133f5c01d8009035100361c18fed07d500260b480270046007c00c80930122025405280b9017602cc0018055006600bc1d0805b01f20144a2281cb00420dfc002868900da01949f1803d001200b4018800c80a30174028801100b500c607881810a1600c201eca9f21521964aa790c8806304bc0118019144e05c4076803d00ce015c0188dea80cf04bc01e80571bca377c18d828d17a5015e0978103241236b47d4808e807b385c6c68dbf06f60f4c90f400d801a38740338e10801b012c01e8e7b001a3a4a01ec12f04620a3401e8dbb1be654040c18366807b0fe4167402d805a395c71f8dcd1c0238ec1fc8227026e030414682c4805b03c40c08e531c7a37f471b8057007a073c71740098032016c07c80b3017202940b4800900e237fc71c8d9b1caa24cc0608231005a0a5c0dd80e680e302cc05d80711b5636f46d78d8f051a0c6c4fc815b17a501c6004801900b603e4016812f017605a403883d306f601cc90480c101ce1ae40d386d3011e3a7a039ce1f1c36058470c4071825e057c90f8e1f1c1e056c18d89f880db1c740324067809e00361fc800c80cb01947608ec303423af2032c0651d7e058475d406581e2060475c400b8042002c014837e80230ab400840638cfa004202ec62300210166310801080ab19ec00840518c7a004200dce5b24be3982005c0110b12002600280110042006c6f8800b162237045ca8dcb025a466c00482ad2092379c02780311bc2089401e8dd7039e05ac0de80a8807b155c4ac403180223bc4049803d017e072c2be90948037002c00883311de20254819857d000a1a22005c0111bee37bc0b08df10016466c6f0801b1bce16142c08383000a0fb425281cf1bae00ec1968011004237dc6f78059012a05846f8800b1bc2006c6f3919b001218ec1d0855b0afa05ac6eb81a50ebe015200dc0111bde00846fb919b001200c40b08df1001637840268fab1f9a17346e5801b1b8237e409680a7046616040048383074252043eb8403291a07c43f6401d80a200740328ec2803b0074008877f02861884253821b00520f9200ec051137a007400884fd0cba008415694451066) (ReplayFast.packedGroup 5 0x27340c9930101161eac02184bb0e721bfc03181851336094c101401b800e004c014852701de35d2009c007004223dc06d80230026192c01480ef23b61ea43be801b0bce1152011c02902e1004e003802111ee000c4cb801d0052036c00086190a4e03bc0b891c30ef61dd43d387b31dae152c2b08563033206fc22c80130cc5008600e801113010076014800701de14fc00e80010042008c3d18601004e01a2011c00100421fd41744021880a1ebc8c0401d81de149c00189970326017200dc0ef08aa019c22c400792fe001c0154017800206cc17892cb206e1fdc2f290de800f001c00189c8800f001401789b7000e006c5688b99002e498200dc007005226dc077899922ee005e92d818e800f00bc4e28007136e005c17382ef112a26d200bc005005218642938001136e44243fb87b10ac206f42b181b1009a1ff439c87570036001c00888fb0c7e005c055831f04ae053c0a582cb00a626f200dc0010c3226dc00d82ef02f9006e02a84b304fe26d2003c53f000e26dc01789b325961fdc3d89181138900660028a2e801f001400f8d0e8017001400f89a48013064c0049418800f00bc0008a430002264c0008a01000e00044e2800985e200047b6819308ce1c24064900108121c540988229015a025c2d54007800200bc4ed4001805216942ad80190b4a1974000800f001200a4005818700aa00cc18c85d3000e41241888ae100c9002e0148009030e003c02a80010cba169401983190ba64124003865d0622019456f8193008d0026005802900660022005c00b001e0182005c00f0002169c2d4805f005200b4010919b0036002c7198e091b4a029c155401b9ba638bc7028da10182029c09682c48017156c2af81810036002c71882051c0d003e2d2800e80330e0c1f28594801f00a40088055218e174a000c029001e00042d2803316da221c14586190ab61974533839524ba2b2c35d801503920c440238b4f23521c6c74787b318f60604746400f805200040078019038a06cc12987350dd2075200cc005006618fc5388a6b0b3e03bc46b908d14d205bc021400f8002169c2d485a5001e186402481b305e20a2c2ad865d00be03e4019889b15ae225c35d801503920c445ad8e8f089a1ab4136813504ae1f0412385050681003e17880010516169c2d486190cba169429f86050a4e003c00c801d009600f4399910500450076293853f05e20a2c30c865d003a00ec149826d0047215c5328015149d0076026801c8033149c178861903660064025801d809e246200cc00f03660bc400e828f0c0a149c00c826d04e209bc0d982f10b4e16a430c8005004615943d787b50f66)) (q (ReplayFast.packedGroup 4 0x28ac077800709922a149a7803f12b200dc27284b7001a003c4a187eb01fa007c20980bd126e2972007c055269e1394264881d150a45c40ae91dd12c9002e000802f14010006000800b006627fa000c033001e0044003800b0ab601bc4ec82650002000c523400180025392007c005001e004c019800b232203a40b18a3b14523d3423d8dcc801f0014019805f0006001c007800b2322291c000803913da0bbc0f18f96802700cc005890c801f002c00780331321003e00580331356002c019800f04a627fa007c005003e0044019800b000e003c5d38bd4801f0014003800b003e00440078001031a00cca0c89d8801f000c0198c77175a300a005c005001e004c00380170326002c31f8a170b3a448c00a839d006d005e002800f1315002e002800f1316001400789f90026000430c80070326005c962800b00aa00144e989e70022241c13f8185041a289c012879700520112005c005001e27e40098017001600444e94013801e004a00ac0050086022a009c0030031003e003801b0006005400892b9000a000430c863f002a0044003801b01b6004c0c9853f1202003c96288d7027624140148034802b000c003801b01b603740098193003a14fc40c89df139a18fc30c8001258a235c4e589d10042167c4cd80150b9a0102010c00513a2) (q (ReplayFast.packedGroup 2 0x4401780010012001a002c005001e00340038001005e28ac4ba874f143e250c170400f8002003a006c001001a003e0178a42801b002c017800d00060004003800f002200260098a4b0012276a009c0011325003e0028043000228ac0778007128603a40b19527082637340b888f6801b01540028001005e) (ReplayFast.packedGroup 0 0x290066002c00780050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31865 : (runProg 6 (evenMask 217) (s31865,get4 s31865 0) p31865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h68 h75 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3976 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4986 u14 14) u78 78) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),Z5493,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,(R (R Z7198 u75 75) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z294 u78 78),Z4251,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1296,(R Z5101 u84 84),Z1296,Z1296⟩,⟨Z2258,Z5656,Z2258,Z2258⟩,⟨Z3317,(R Z7590 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z559,(R (R (R Z4738 u14 14) u78 78) u96 96),Z559,Z559⟩,⟨Z1590,Z5247,Z1590,Z1590⟩,⟨Z2458,Z5856,Z2458,Z2458⟩,Z3545⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5361 u90 90),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6894,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4072 u14 14) u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5010 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2052,Z5525,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7284 u75 75) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4311 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1388 u75 75),(R Z5138 u84 84),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2330,Z5688,Z2330,Z2330⟩,⟨Z3382,(R Z7733 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z647 u78 78),(R Z4768 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5276,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6166,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3589⟩,⟨⟨Z909,(R (R Z4925 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1814 u67 67),(R Z5391 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u62 Z2792 62),Z6952,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4097 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R (R Z5041 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R Z5177 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2377 126),Z5737,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,(R Z7778 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z740 71),Z4799,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R Z5317 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,(R Z6330 u104 104),Z2566,Z2566⟩,Z3633⟩,⟨⟨Z958,(R (R (R Z4945 u14 14) u78 78) u90 90),Z958,Z958⟩,⟨Z1899,Z5423,Z1899,Z1899⟩,⟨(R u117 Z2862 117),(R (R Z7048 u75 75) u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5072 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2186 u108 108),(R Z5607 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3232 u64 64),(R Z7517 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4568,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1499 u125 125),(R Z5209 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,Z5817,Z2429,Z2429⟩,Z3503⟩,⟨⟨(R Z806 u78 78),Z4847,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1743,(R Z5339 u90 90),Z1743,Z1743⟩,⟨(R Z2634 u52 52),(R Z6586 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3668⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z4966 u14 14) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z5452,Z1945,Z1945⟩,⟨(R u57 Z2944 57),(R Z7102 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R (R Z4992 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7211 u75 75) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4271 u90 90),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5107 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2262,Z5662,Z2262,Z2262⟩,⟨Z3323,(R Z7594 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4743 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1595,Z5256,Z1595,Z1595⟩,⟨Z2467,(R Z6062 u28 28),Z2467,Z2467⟩,Z3563⟩,⟨⟨Z866,(R (R (R Z4910 u14 14) u78 78) u84 84),Z866,Z866⟩,⟨Z1768,(R Z5366 u90 90),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6898,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3737⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4077 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1139 7),(R (R Z5015 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2056 u56 56),Z5531,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7356 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4331,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u75 75),(R Z5147 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2342 u125 125),Z5696,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,(R (R Z7737 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z705,Z4777,Z705,Z705⟩,⟨(R u1 Z1672 1),Z5290,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R Z6202 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4930 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R Z5397 u90 90),Z1823,Z1823⟩,⟨Z2843,(R Z6961 u28 28),Z2843,Z2843⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4104 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R (R Z5049 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2141,Z5580,Z2141,Z2141⟩,⟨(R u62 Z3188 62),(R (R Z7448 u28 28) u104 104),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4428 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1475,(R Z5193 u90 90),Z1475,Z1475⟩,⟨(R u126 Z2388 126),Z5746,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7834 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z758,(R Z4813 u96 96),Z758,Z758⟩,⟨Z1714,(R Z5322 u90 90),Z1714,Z1714⟩,⟨(R Z2582 u52 52),(R Z6382 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3642⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u117 Z1905 117),Z5430,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2868,(R Z7072 u28 28),Z2868,Z2868⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5077 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),(R Z5616 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3246,(R (R Z7527 u28 28) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4624,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨(R u107 Z2434 107),Z5823,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3510⟩,⟨⟨Z811,Z4857,Z811,Z811⟩,⟨Z1750,(R (R Z5344 u90 90) u96 96),Z1750,Z1750⟩,⟨(R u116 Z2642 116),(R (R Z6674 u104 104) u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3689⟩,⟨⟨(R u117 Z1062 117),(R (R Z4971 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5462,Z1959,Z1959⟩,⟨(R u57 Z2948 57),(R Z7129 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4059 u14 14) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R (R Z4997 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5513 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z7244 u75 75) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4284 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5120 u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5667,Z2310,Z2310⟩,⟨Z3337,(R Z7607 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z4749 u14 14) u78 78),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1601 u96 96),Z5261,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2479 u64 64),Z6110,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3569⟩,⟨⟨Z878,(R (R (R Z4915 u14 14) u78 78) u84 84),Z878,Z878⟩,⟨(R Z1790 u43 43),(R Z5372 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2761 117),Z6918,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4083 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R (R Z5029 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z5544,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,(R Z7406 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4347,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5156 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2347 u125 125),Z5711,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,(R (R Z7750 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),(R Z4787 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),Z5297,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨Z924,(R (R Z4936 u14 14) u78 78),Z924,Z924⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5406 u90 90),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6992 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4119 u14 14) u78 78),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1187,(R Z5058 u84 84),Z1187,Z1187⟩,⟨Z2157,(R Z5592 u96 96),Z2157,Z2157⟩,⟨(R u126 Z3202 126),Z7458,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4475,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5198 u90 90),Z1484,Z1484⟩,⟨Z2403,Z5768,Z2403,Z2403⟩,Z3470⟩,⟨⟨Z778,(R Z4828 u96 96),Z778,Z778⟩,⟨Z1724,(R Z5328 u90 90),Z1724,Z1724⟩,⟨(R u116 Z2589 116),(R Z6434 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3649⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z4955 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z5435 u96 96),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7085 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4207,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1251 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z5632 u96 96),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R Z3260 u125 125),(R Z7547 u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z514,Z4656,Z514,Z514⟩,⟨Z1560,Z5233,Z1560,Z1560⟩,⟨(R u107 Z2439 107),Z5837,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3519⟩,⟨⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R (R Z5350 u90 90) u96 96),Z1755,Z1755⟩,⟨(R u116 Z2649 116),Z6886,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3694⟩,⟨⟨Z1076,(R (R Z4977 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z5468,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7153 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4064 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),(R (R Z5004 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2031,(R Z5519 u96 96),Z2031,Z2031⟩,⟨(R u57 Z3029 57),(R (R Z7267 u75 75) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4291 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5128 u84 84),Z1369,Z1369⟩,⟨Z2320,Z5681,Z2320,Z2320⟩,⟨Z3373,(R Z7688 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z621 u14 14),(R Z4756 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1605,Z5270,Z1605,Z1605⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6130 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3575⟩,⟨⟨Z884,(R (R (R Z4921 u14 14) u78 78) u90 90),Z884,Z884⟩,⟨(R u107 Z1796 107),(R Z5377 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4092 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1161 71),(R (R Z5035 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5559,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7418 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4384,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1447,(R Z5170 u84 84),Z1447,Z1447⟩,⟨(R u62 Z2356 62),Z5727,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7769,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),(R Z4793 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6306,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨Z938,(R (R (R Z4940 u14 14) u78 78) u90 90),Z938,Z938⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5417 u90 90),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u120 Z2856 120),(R (R Z6997 u28 28) u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3813⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4135 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1203,(R Z5065 u84 84),Z1203,Z1203⟩,⟨Z2162,(R Z5600 u96 96),Z2162,Z2162⟩,⟨(R u126 Z3209 126),(R Z7491 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z450,Z4511,Z450,Z450⟩,⟨(R Z1495 u125 125),(R Z5203 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2415,Z5777,Z2415,Z2415⟩,Z3489⟩,⟨⟨Z783,Z4839,Z783,Z783⟩,⟨Z1734,(R Z5333 u90 90),Z1734,Z1734⟩,⟨(R Z2611 u118 118),(R Z6538 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3656⟩,⟨⟨Z1023,(R (R Z4960 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1930,(R Z5442 u96 96),Z1930,Z1930⟩,⟨(R u57 Z2940 57),(R Z7091 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3862⟩⟩,⟨⟨⟨Z285,Z4221,Z285,Z285⟩,⟨(R u121 Z1277 121),(R (R Z5089 u84 84) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z5645 u96 96),Z2254,Z2254⟩,⟨(R u126 Z3293 126),(R Z7578 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z546,(R (R Z4734 u14 14) u78 78),Z546,Z546⟩,⟨Z1569,(R Z5239 u96 96),Z1569,Z1569⟩,⟨(R u107 Z2446 107),Z5845,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3528⟩,⟨⟨(R u65 Z847 65),Z4887,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1759,(R Z5355 u90 90),Z1759,Z1759⟩,⟨Z2665,Z6890,Z2665,Z2665⟩,Z3710⟩,⟨⟨Z1092,(R (R (R Z4981 u14 14) u78 78) u96 96),Z1092,Z1092⟩,⟨(R u7 Z1984 7),Z5482,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7166 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3997 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),(R (R (R Z4989 u14 14) u78 78) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z5498,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7199 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4255 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5102 u84 84) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z5657,Z2259,Z2259⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4739 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1591,Z5248,Z1591,Z1591⟩,⟨Z2459,Z6030,Z2459,Z2459⟩,Z3546⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5362 u90 90),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6895,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4073 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R Z5011 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z5526,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z7314,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4315,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1389,(R Z5140 u84 84),Z1389,Z1389⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z649 u78 78),Z4772,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1663 1),Z5285,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6174 u75 75),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3591⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4926 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R Z5392 u90 90),Z1818,Z1818⟩,⟨(R (R Z2795 u53 53) u56 56),Z6953,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4099 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5042 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5571,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4413,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R Z5181 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2380 126),Z5738,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,(R (R Z7787 u104 104) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4800 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z5319 u90 90),Z1706,Z1706⟩,⟨Z2567,(R Z6334 u108 108),Z2567,Z2567⟩,Z3635⟩,⟨⟨Z961,(R (R (R Z4946 u14 14) u78 78) u90 90),Z961,Z961⟩,⟨(R u117 Z1900 117),Z5424,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),Z7054,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5073 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2187,(R Z5610 u96 96),Z2187,Z2187⟩,⟨(R Z3233 u64 64),(R Z7518 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z470,Z4572,Z470,Z470⟩,⟨(R u126 Z1535 126),Z5212,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2430,Z5818,Z2430,Z2430⟩,Z3505⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4848,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1744,(R (R Z5340 u90 90) u96 96),Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3670⟩,⟨⟨Z1054,(R (R Z4967 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1949,Z5453,Z1949,Z1949⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4053 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,(R (R Z4994 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5509 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7217 u28 28) u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5113 u84 84),Z1341,Z1341⟩,⟨(R Z2264 u43 43),Z5664,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3325,(R Z7596 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z584,(R (R Z4744 u14 14) u78 78),Z584,Z584⟩,⟨Z1597,Z5257,Z1597,Z1597⟩,⟨Z2472,(R Z6082 u104 104),Z2472,Z2472⟩,Z3564⟩,⟨⟨Z873,(R (R (R Z4911 u14 14) u78 78) u84 84),Z873,Z873⟩,⟨Z1771,(R Z5367 u90 90),Z1771,Z1771⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6900,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R (R Z4079 u14 14) u78 78),Z35,Z35⟩,⟨(R u7 Z1141 7),(R (R Z5016 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5532,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7388 u104 104) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4339,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1393 u75 75),(R Z5150 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2344 u125 125),Z5700,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),Z4778,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1674 1),Z5292,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2522 57),(R (R Z6214 u75 75) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3611⟩,⟨⟨(R Z915 u90 90),(R (R Z4931 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1829,(R Z5398 u90 90),Z1829,Z1829⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6966 u104 104),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4113 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1177,(R (R Z5050 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2143,Z5586,Z2143,Z2143⟩,⟨(R u62 Z3191 62),(R (R Z7449 u28 28) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4448 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1478,(R (R Z5195 u90 90) u96 96),Z1478,Z1478⟩,⟨(R u126 Z2391 126),Z5752,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3446⟩,⟨⟨Z764,Z4814,Z764,Z764⟩,⟨Z1715,(R Z5325 u90 90),Z1715,Z1715⟩,⟨(R Z2584 u52 52),(R Z6386 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3644⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z4952 u14 14) u78 78),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u117 Z1909 117),(R Z5431 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7077 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5078 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5626 u96 96),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3257,Z7539,Z3257,Z3257⟩⟩,⟨⟨(R Z490 u90 90),Z4627,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1555,Z5221,Z1555,Z1555⟩,⟨Z2435,Z5826,Z2435,Z2435⟩,Z3512⟩,⟨⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R (R Z5345 u90 90) u96 96),Z1751,Z1751⟩,⟨(R u116 Z2645 116),(R Z6690 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3690⟩,⟨⟨(R u117 Z1064 117),(R (R Z4972 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5463,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),Z7145,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4060 u14 14) u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,(R (R Z5000 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5514 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R (R Z7248 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4285 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5121 u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z5670,Z2316,Z2316⟩,⟨Z3339,(R Z7614 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z4750 u14 14) u78 78),Z599,Z599⟩,⟨(R Z1602 u96 96),Z5266,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2480 u64 64),Z6114,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3570⟩,⟨⟨Z879,(R (R (R Z4916 u14 14) u78 78) u84 84),Z879,Z879⟩,⟨(R Z1791 u43 43),(R Z5374 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2764 117),Z6920,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4084 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R (R Z5030 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5545,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7407 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4367,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5165 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2348,Z5712,Z2348,Z2348⟩,⟨Z3417,(R (R Z7754 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R Z4789 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6278 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨Z926,(R (R (R Z4937 u14 14) u78 78) u90 90),Z926,Z926⟩,⟨(R u116 Z1847 116),(R Z5407 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6993 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4120 u14 14) u78 78),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1193,(R Z5059 u84 84),Z1193,Z1193⟩,⟨Z2159,(R Z5596 u96 96),Z2159,Z2159⟩,⟨(R u126 Z3203 126),Z7461,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5200 u90 90),Z1485,Z1485⟩,⟨Z2404,Z5772,Z2404,Z2404⟩,Z3471⟩,⟨⟨(R Z779 u14 14),(R Z4836 u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1726,(R Z5329 u90 90),Z1726,Z1726⟩,⟨(R u116 Z2590 116),(R Z6478 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3651⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z4956 u14 14) u78 78),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1924,(R Z5436 u96 96),Z1924,Z1924⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7088,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4211,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z5636 u96 96),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R Z3261 u125 125),(R Z7548 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z4668,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1562,Z5234,Z1562,Z1562⟩,⟨(R u107 Z2440 107),Z5838,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3521⟩,⟨⟨(R u65 Z840 65),Z4867,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R (R Z5351 u90 90) u96 96),Z1756,Z1756⟩,⟨Z2655,Z6887,Z2655,Z2655⟩,Z3696⟩,⟨⟨Z1077,(R (R Z4978 u14 14) u78 78),Z1077,Z1077⟩,⟨(R (R Z1976 u104 104) u118 118),Z5471,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7154 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4067 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1126 u118 118),(R (R Z5005 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2035,Z5521,Z2035,Z2035⟩,⟨(R u57 Z3031 57),(R (R Z7273 u75 75) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4292 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5131 u84 84),Z1372,Z1372⟩,⟨Z2321,Z5685,Z2321,Z2321⟩,⟨Z3375,(R Z7691 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z641,(R Z4758 u84 84),Z641,Z641⟩,⟨Z1614,Z5271,Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),Z6138,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3577⟩,⟨⟨Z885,(R (R Z4922 u14 14) u78 78),Z885,Z885⟩,⟨(R u107 Z1799 107),(R Z5380 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6941 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4093 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1163 71),(R (R Z5036 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5560,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3115 116),(R Z7419 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4391,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1459,(R Z5171 u84 84),Z1459,Z1459⟩,⟨(R u62 Z2360 62),Z5730,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R Z7771 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),(R Z4794 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5313 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6309 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨Z940,(R (R (R Z4941 u14 14) u78 78) u90 90),Z940,Z940⟩,⟨Z1871,(R Z5418 u96 96),Z1871,Z1871⟩,⟨(R u120 Z2858 120),(R Z7018 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3817⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4140 u84 84) u96 96),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z1205 u56 56),(R Z5066 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,(R Z5601 u96 96),Z2180,Z2180⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7496 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z456,Z4523,Z456,Z456⟩,⟨(R Z1496 u125 125),(R Z5206 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2423 u43 43),Z5778,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3491⟩,⟨⟨Z791,Z4842,Z791,Z791⟩,⟨Z1735,(R Z5334 u90 90),Z1735,Z1735⟩,⟨Z2613,(R Z6542 u28 28),Z2613,Z2613⟩,Z3661⟩,⟨⟨Z1044,(R (R Z4961 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1931,Z5444,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7092,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3863⟩⟩,⟨⟨⟨Z286,Z4223,Z286,Z286⟩,⟨(R u121 Z1279 121),(R Z5092 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z5652 u96 96),Z2255,Z2255⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7584 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z547,(R (R (R Z4735 u14 14) u78 78) u90 90),Z547,Z547⟩,⟨Z1571,(R Z5240 u96 96),Z1571,Z1571⟩,⟨Z2451,Z5846,Z2451,Z2451⟩,Z3530⟩,⟨⟨(R u65 Z849 65),Z4903,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R Z5356 u90 90),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3712⟩,⟨⟨(R Z1097 u30 30),(R (R (R Z4983 u14 14) u78 78) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z5483,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7192 u28 28) u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4049 u14 14) u78 78) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R (R (R Z4990 u14 14) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z5501,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7208 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4259 u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5103 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2260,Z5658,Z2260,Z2260⟩,⟨Z3321,(R (R Z7592 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4740 u14 14) u78 78),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1592,Z5251,Z1592,Z1592⟩,⟨Z2461,Z6042,Z2461,Z2461⟩,Z3547⟩,⟨⟨Z859,(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),Z859,Z859⟩,⟨Z1765,(R Z5363 u90 90),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6896 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4075 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R Z5013 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2054 u56 56),Z5527,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3055 121),(R Z7322 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z334,Z4323,Z334,Z334⟩,⟨(R Z1390 u75 75),(R Z5142 u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2334,Z5692,Z2334,Z2334⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u78 78),Z4774,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1666 1),Z5286,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z6178 u75 75),Z2507,Z2507⟩,Z3593⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4927 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,(R Z5395 u90 90),Z1819,Z1819⟩,⟨Z2825,(R Z6955 u108 108),Z2825,Z2825⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4100 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R (R Z5045 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5576,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R Z7446 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4419,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1472 u30 30),(R Z5182 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2382 126),Z5741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z7788 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),Z4811,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5320 u90 90),Z1712,Z1712⟩,⟨Z2579,Z6338,Z2579,Z2579⟩,Z3637⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,Z5425,Z1902,Z1902⟩,⟨(R u117 Z2864 117),Z7062,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5074 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u108 108),(R Z5611 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3234 u64 64),(R Z7522 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z481,Z4587,Z481,Z481⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5214,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u107 Z2432 107),Z5821,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3508⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4849,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1746,(R (R Z5341 u90 90) u96 96),Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z6614 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3672⟩,⟨⟨(R u117 Z1056 117),(R (R Z4968 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z5454,Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z7121,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4055 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R (R Z4995 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5510 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7218 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4276 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R Z5114 u84 84),Z1358,Z1358⟩,⟨Z2295,Z5665,Z2295,Z2295⟩,⟨Z3326,(R Z7600 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4745 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1598,Z5258,Z1598,Z1598⟩,⟨(R Z2475 u64 64),(R Z6086 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3566⟩,⟨⟨Z875,(R (R (R Z4913 u14 14) u78 78) u84 84),Z875,Z875⟩,⟨(R Z1787 u43 43),(R Z5368 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2757 117),(R Z6910 u75 75),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4080 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R (R Z5019 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5535,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z7401 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4340,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1430,(R Z5151 u84 84),Z1430,Z1430⟩,⟨(R Z2345 u125 125),Z5701,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,(R (R Z7743 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),Z4783,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z5293,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),(R (R Z6218 u75 75) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3612⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4932 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),(R Z5401 u90 90),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6985,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4115 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5056 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2149,(R Z5588 u96 96),Z2149,Z2149⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7456 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4469,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,(R Z5196 u90 90),Z1479,Z1479⟩,⟨(R Z2396 u78 78),Z5762,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3449⟩,⟨⟨Z768,Z4816,Z768,Z768⟩,⟨Z1720,(R Z5326 u90 90),Z1720,Z1720⟩,⟨Z2585,(R Z6410 u28 28),Z2585,Z2585⟩,Z3645⟩,⟨⟨(R Z969 u67 67),(R (R (R Z4953 u14 14) u78 78) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1911 117),(R Z5432 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7078 u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4195,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z5627 u96 96),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R Z3258 u125 125),(R Z7541 u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4647,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1556,(R Z5222 u96 96),Z1556,Z1556⟩,⟨Z2437,Z5827,Z2437,Z2437⟩,Z3515⟩,⟨⟨(R u1 Z817 1),Z4862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R (R Z5346 u90 90) u96 96),Z1752,Z1752⟩,⟨(R u116 Z2646 116),(R Z6884 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3691⟩,⟨⟨(R u117 Z1067 117),(R (R Z4973 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5466,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2951 121),Z7146,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4061 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R (R Z5001 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5515 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4287 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R Z5126 u84 84) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,Z5671,Z2318,Z2318⟩,⟨Z3341,(R (R Z7623 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z615,(R Z4751 u84 84),Z615,Z615⟩,⟨(R Z1603 u96 96),Z5267,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2484,Z6118,Z2484,Z2484⟩,Z3572⟩,⟨⟨Z880,(R (R (R Z4919 u14 14) u78 78) u84 84),Z880,Z880⟩,⟨Z1792,(R Z5375 u90 90),Z1792,Z1792⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6922 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4089 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R (R Z5031 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5549,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7413 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4379,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5166 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u62 Z2351 62),Z5715,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,(R (R Z7755 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4791 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6294,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3616⟩,⟨⟨Z932,(R (R (R Z4938 u14 14) u78 78) u90 90),Z932,Z932⟩,⟨(R u68 Z1848 68),(R Z5410 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6995 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3792⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z4127 u84 84) u90 90),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1196,(R (R Z5060 u84 84) u96 96),Z1196,Z1196⟩,⟨Z2160,(R Z5597 u96 96),Z2160,Z2160⟩,⟨(R u126 Z3205 126),(R Z7469 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4492,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1487,(R Z5201 u90 90),Z1487,Z1487⟩,⟨Z2409,Z5773,Z2409,Z2409⟩,Z3472⟩,⟨⟨(R Z780 u14 14),(R Z4837 u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1729,(R Z5330 u90 90),Z1729,Z1729⟩,⟨Z2596,(R Z6518 u108 108),Z2596,Z2596⟩,Z3653⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z4958 u14 14) u78 78),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1925,(R Z5437 u96 96),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z7089,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3860⟩⟩,⟨⟨⟨Z270,Z4213,Z270,Z270⟩,⟨(R u121 Z1274 121),(R (R Z5087 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5637 u96 96),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3291 126),(R (R Z7557 u104 104) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4691,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1563,(R Z5236 u96 96),Z1563,Z1563⟩,⟨Z2441,Z5841,Z2441,Z2441⟩,Z3522⟩,⟨⟨(R u65 Z843 65),Z4883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5352 u90 90),Z1757,Z1757⟩,⟨Z2658,Z6888,Z2658,Z2658⟩,Z3707⟩,⟨⟨Z1088,(R (R (R Z4979 u14 14) u78 78) u96 96),Z1088,Z1088⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨(R u121 Z2956 121),(R Z7158 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u118 118),(R (R Z5006 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2041,Z5522,Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R (R Z7274 u75 75) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4293 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5132 u84 84),Z1376,Z1376⟩,⟨Z2323,Z5686,Z2323,Z2323⟩,⟨Z3376,(R (R Z7693 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z644,(R Z4760 u84 84),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z6150 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3578⟩,⟨⟨Z887,(R (R Z4923 u14 14) u78 78),Z887,Z887⟩,⟨(R u107 Z1805 107),(R Z5381 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2789 62),Z6947,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4095 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1165 71),(R (R Z5037 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5561,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3120 u108 108),Z7437,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z368 71),Z4393,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5172 u84 84),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z5732,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7772 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R Z4797 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R (R Z5314 u90 90) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6310 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3627⟩,⟨⟨Z942,(R (R (R Z4942 u14 14) u78 78) u90 90),Z942,Z942⟩,⟨Z1893,Z5419,Z1893,Z1893⟩,⟨(R u120 Z2859 120),(R (R Z7027 u104 104) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4147 u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5068 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u108 108),(R Z5603 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩,⟨⟨Z460,Z4531,Z460,Z460⟩,⟨(R Z1497 u125 125),(R Z5207 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2426 u43 43),Z5782,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3498⟩,⟨⟨Z802,Z4843,Z802,Z802⟩,⟨Z1739,(R Z5335 u90 90),Z1739,Z1739⟩,⟨Z2626,(R (R Z6550 u28 28) u104 104),Z2626,Z2626⟩,Z3663⟩,⟨⟨(R Z1046 u53 53),(R (R Z4964 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1936,Z5447,Z1936,Z1936⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3864⟩⟩,⟨⟨⟨Z289,Z4227,Z289,Z289⟩,⟨(R u121 Z1280 121),(R Z5094 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z5653,Z2256,Z2256⟩,⟨(R u126 Z3302 126),(R Z7588 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z550,(R (R Z4736 u14 14) u78 78),Z550,Z550⟩,⟨Z1572,(R Z5241 u96 96),Z1572,Z1572⟩,⟨Z2454,Z5852,Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R Z5357 u90 90),Z1761,Z1761⟩,⟨(R u116 Z2694 116),Z6892,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z4984 u14 14) u78 78) u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),Z5489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),(R Z7195 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4051 u14 14) u78 78) u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1104,(R (R Z4991 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z5502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7210 u75 75) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4264 u90 90) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1312 u28 28),(R Z5105 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2261,Z5661,Z2261,Z2261⟩,⟨Z3322,(R (R Z7593 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4741 u14 14) u78 78),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1594,Z5252,Z1594,Z1594⟩,⟨Z2463,Z6046,Z2463,Z2463⟩,Z3550⟩,⟨⟨Z864,(R (R (R Z4909 u14 14) u78 78) u84 84),Z864,Z864⟩,⟨Z1766,(R Z5365 u90 90),Z1766,Z1766⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6897 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4076 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R Z5014 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z5530,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7337,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4327,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u75 75),(R Z5146 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨Z3386,(R (R Z7736 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z651,Z4776,Z651,Z651⟩,⟨(R u1 Z1669 1),Z5287,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2509 57),(R (R Z6194 u28 28) u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R Z913 u84 84),(R (R Z4929 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5396 u90 90),Z1820,Z1820⟩,⟨Z2842,Z6958,Z2842,Z2842⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4103 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5046 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,Z5579,Z2140,Z2140⟩,⟨(R u62 Z3182 62),(R Z7447 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4421 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1474,(R Z5192 u84 84),Z1474,Z1474⟩,⟨(R u126 Z2386 126),Z5742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7791 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z4812,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R Z5321 u90 90),Z1713,Z1713⟩,⟨(R Z2581 u52 52),(R Z6362 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3641⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u117 Z1903 117),Z5429,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2865 117),Z7068,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2226 107),(R Z5615 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3235 u64 64),(R Z7523 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4588,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R u107 Z2433 107),Z5822,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3509⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4852,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1749,(R (R Z5342 u90 90) u96 96),Z1749,Z1749⟩,⟨(R Z2638 u52 52),Z6626,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3677⟩,⟨⟨(R u117 Z1058 117),(R (R Z4969 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z5457,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7123 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4057 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,(R (R Z4996 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z5511 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7243 u75 75) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4283 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),(R (R Z5117 u84 84) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,Z5666,Z2308,Z2308⟩,⟨Z3333,(R Z7601 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4746 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1600 u96 96),Z5260,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2477 u64 64),(R Z6102 u75 75),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3568⟩,⟨⟨Z877,(R (R (R Z4914 u14 14) u78 78) u84 84),Z877,Z877⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨(R u117 Z2758 117),(R (R Z6912 u75 75) u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4081 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R (R Z5020 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z5540,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7404,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4343,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5155 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2346 u125 125),Z5707,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,(R (R Z7744 u28 28) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R Z4785 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,Z5296,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6254 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨Z917,(R (R Z4935 u14 14) u78 78),Z917,Z917⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5402 u90 90),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R Z2850 u56 56),(R Z6987 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4116 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R (R Z5057 u84 84) u90 90),Z1184,Z1184⟩,⟨Z2151,(R Z5591 u96 96),Z2151,Z2151⟩,⟨(R u126 Z3200 126),(R Z7457 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4472,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R Z5197 u90 90),Z1481,Z1481⟩,⟨Z2401,Z5767,Z2401,Z2401⟩,Z3469⟩,⟨⟨Z777,Z4825,Z777,Z777⟩,⟨Z1723,(R (R Z5327 u90 90) u96 96),Z1723,Z1723⟩,⟨(R Z2586 u52 52),(R Z6411 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3647⟩,⟨⟨Z971,(R (R Z4954 u14 14) u78 78),Z971,Z971⟩,⟨(R u117 Z1914 117),(R Z5433 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2913 120),Z7084,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4199,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1250 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z5630 u96 96),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R Z3259 u125 125),(R Z7542 u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4651,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1557,Z5227,Z1557,Z1557⟩,⟨(R u107 Z2438 107),Z5831,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩,⟨⟨(R u1 Z821 1),Z4863,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1753,(R (R Z5347 u90 90) u96 96),Z1753,Z1753⟩,⟨(R u116 Z2647 116),Z6885,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3692⟩,⟨⟨Z1070,(R (R Z4974 u14 14) u78 78),Z1070,Z1070⟩,⟨(R (R Z1974 u104 104) u118 118),Z5467,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),(R Z7147 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4063 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u118 118),(R (R Z5002 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2024 u104 104),(R Z5516 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7265 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4289 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1366 u28 28),(R Z5127 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2319,Z5680,Z2319,Z2319⟩,⟨Z3372,(R Z7649 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4752 u84 84) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1604 u96 96),Z5269,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2490,Z6126,Z2490,Z2490⟩,Z3574⟩,⟨⟨Z882,(R (R (R Z4920 u14 14) u78 78) u84 84),Z882,Z882⟩,⟨(R u107 Z1793 107),(R Z5376 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4091 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1158 71),(R (R Z5034 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5550,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7416,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5167 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u62 Z2354 62),Z5726,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z4792 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5306,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6298,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩,⟨⟨Z935,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),Z935,Z935⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5411 u90 90),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6996 u28 28) u104 104),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R (R Z4128 u84 84) u90 90),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1199,(R Z5063 u84 84),Z1199,Z1199⟩,⟨Z2161,(R Z5598 u96 96),Z2161,Z2161⟩,⟨(R u126 Z3206 126),(R Z7470 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨Z1490,(R Z5202 u90 90),Z1490,Z1490⟩,⟨Z2411,Z5774,Z2411,Z2411⟩,Z3475⟩,⟨⟨(R Z782 u14 14),Z4838,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1732,(R Z5332 u90 90),Z1732,Z1732⟩,⟨(R u116 Z2602 116),(R Z6534 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3654⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z4959 u14 14) u78 78),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1928,(R Z5441 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7090 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3861⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4215,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5088 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z5642 u96 96),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7568 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4733 u14 14) u78 78) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,(R Z5237 u96 96),Z1566,Z1566⟩,⟨(R u107 Z2444 107),Z5842,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3525⟩,⟨⟨(R u65 Z845 65),Z4884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5353 u90 90),Z1758,Z1758⟩,⟨Z2659,Z6889,Z2659,Z2659⟩,Z3708⟩,⟨⟨Z1089,(R (R (R Z4980 u14 14) u78 78) u96 96),Z1089,Z1089⟩,⟨(R u7 Z1981 7),Z5481,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),(R (R Z7163 u104 104) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u118 118),(R (R Z5007 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2048,Z5524,Z2048,Z2048⟩,⟨(R u121 Z3045 121),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R Z5133 u84 84),Z1378,Z1378⟩,⟨Z2325,Z5687,Z2325,Z2325⟩,⟨Z3380,(R Z7707 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z646 u78 78),(R Z4762 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5275,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z6154 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3579⟩,⟨⟨Z897,(R (R (R Z4924 u14 14) u78 78) u96 96),Z897,Z897⟩,⟨(R u107 Z1808 107),(R Z5390 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2790 62),Z6950,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4096 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5040 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5565,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7440 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,Z4395,Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z5176 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z5736,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,(R Z7777 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4798 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R Z5316 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6318,Z2560,Z2560⟩,Z3632⟩,⟨⟨Z943,(R (R (R Z4944 u14 14) u78 78) u90 90),Z943,Z943⟩,⟨(R Z1894 u53 53),Z5421,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2860 120),(R Z7046 u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R Z4149 u84 84),Z194,Z194⟩,⟨(R u120 Z1224 120),(R Z5071 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2185 u108 108),(R Z5606 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,(R Z7512 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z461 u14 14),Z4567,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1498 u125 125),Z5208,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2428 107),Z5788,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3501⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4844,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1740,(R Z5338 u90 90),Z1740,Z1740⟩,⟨Z2632,(R (R Z6554 u28 28) u108 108),Z2632,Z2632⟩,Z3665⟩,⟨⟨Z1051,(R (R Z4965 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1937,Z5448,Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z7100,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3866⟩⟩,⟨⟨⟨Z292,Z4231,Z292,Z292⟩,⟨(R Z1282 u90 90),(R Z5096 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2257,Z5655,Z2257,Z2257⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7589 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z553,(R (R Z4737 u14 14) u78 78),Z553,Z553⟩,⟨Z1579,(R Z5246 u96 96),Z1579,Z1579⟩,⟨Z2455,Z5855,Z2455,Z2455⟩,Z3534⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,(R Z5358 u90 90),Z1762,Z1762⟩,⟨(R u116 Z2695 116),Z6893,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3715⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z4985 u14 14) u78 78) u96 96),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1990 7),Z5492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7197 u75 75) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31865 ok31865)
