import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s37076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 891803992664358950) (lf 57349)) (node (lf 15235063971) (lf 9150359763266782461976) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 8412634141893413404744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025212113) (lf 6272631652368769122316) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 110511187370117) (lf 3342703) (lf 891817185730150462) (lf 110511187370117)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1103492968507588616) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857051963562) (lf 792714905257377812) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 15301640199) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 8264961094718503436332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206729) (lf 1103496271203270726) (lf 15101206729) (lf 15101206729)) (node (lf 8523800631) (lf 891797393312579610) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462613) (lf 918844284206678088) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 1117009263874179124) (lf 17114325167) (lf 17114325167)) (node (lf 104576584816600607743361050) (lf 101164197281800) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 104460584468512) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335429) (lf 3342667) (lf 7674737340853250474026) (lf 1335429)) (node (lf 1026915284114751620) (lf 8265042148516679974936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9150611991234194735176) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 936849886958714892) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3416479) (lf 107759119564868) (lf 1155085)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 1103490770289606676) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 936830093333495828) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 918828891312324652) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369429) (lf 630578720528236552) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712122612) (lf 6494019610548032061466) (lf 16712122612) (lf 16712122612))) (node (node (lf 120409073901723) (lf 1008922873824018516) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 6241869909) (lf 8781559980984648679432) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 130849266532384) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 891809489148756016) (lf 4630585349)) (node (lf 1035927981531652230) (lf 9150593950447406153752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 9371972922318135263308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 819738704393715736) (lf 111057654448202) (lf 385055)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 134702925594656) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 738672808166719510) (lf 974931) (lf 974931))) (node (node (lf 954846693886673028) (lf 119856096297012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 9372062976718496792620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967005383) (lf 7453160220494521352200) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529086) (lf 882790196339834906) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279072873855746060) (lf 1144037459983581280) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 55530236715075) (lf 9150539923744552026166) (lf 55530236715075) (lf 55530236715075)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 7674737337554715590692) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3440993) (lf 107764488405060) (lf 1105927)) (node (lf 6862972516324592599178) (lf 139649520484396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 8412724223781565628506) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720617126) (lf 891794094777696276) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 12214255627) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 1103492970520854566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7453340372176197894166) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 954863185889493046) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 918844280247222324) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 828753600028393480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 936839987327189024) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 112160387203096) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 8043699252721969889338) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202833862815) (lf 6493947545257412608012) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522869) (lf 7453277330577507614758) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 909818391173873702) (lf 548869)) (node (lf 12013887651) (lf 918817891967991832) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 8043735289215570313288) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15101313232) (lf 8781388846397831544844) (lf 15101313232) (lf 15101313232))) (node (node (lf 900799099506311300) (lf 3252619) (lf 8191264200311683235902) (lf 900799099506311300)) (node (lf 103915728511117) (lf 139650191573046) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1103463281961631756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248239752) (lf 15436144742) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107957911) (lf 8043618180232095678508) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 134704133898320) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 6125057707475405668378) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122707067016) (lf 1117002667811340360) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200551866551) (lf 1035947767908483124) (lf 140200551866551) (lf 140200551866551)) (node (lf 121510733373595) (lf 7305793433487435923464) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 936857579513495584) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3178833) (lf 8191264189316566958122) (lf 1597575)) (node (lf 1368103) (lf 8265060162915189489688) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8043735291414593568844) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139018789) (lf 855760901994168332) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 3539325) (lf 909835983359918150) (lf 112711552868493)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 134700240994326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 1071938082557460500) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556941843) (lf 1035922481355735084) (lf 3556941843) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 666607513789169672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007707) (lf 765696604954247194) (lf 1007707) (lf 1007707))) (node (node (lf 981886983952621706) (lf 1035944471588290644) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 6644359235) (lf 9150485880549023481910) (lf 6644359235) (lf 6644359235)) (node (lf 6510321741) (lf 74773770731528) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 765702102512386084) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 936845485422542896) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 9372062965723380514840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 8412697198885266473044) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029808136231) (lf 693635708623208468) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 981868290710913048) (lf 1071971067906293840) (lf 1187979)) (node (lf 167129056133136) (lf 125358956118106) (lf 167129056133136) (lf 167129056133136)) (node (lf 16040730831) (lf 16442523680) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 7453250300183650320406) (lf 1007667) (lf 1007667))) (node (node (lf 84022336846697872777953286) (lf 125351036878859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 1008906378532012084) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966907031) (lf 693629111553441800) (lf 14966907031) (lf 14966907031)) (node (lf 140203773386943) (lf 909811793030365210) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 1144039659006836836) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 9150593966940080570422) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701855) (lf 666609716570521612) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 7674755351953225105444) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3391845) (lf 1071965575314260038) (lf 581639)) (node (lf 59926672416811) (lf 13690830900) (lf 59926672416811) (lf 59926672416811)) (node (lf 12175256455500754599946) (lf 9150612004428334268512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500755017) (lf 828752501322055700) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 13422878792) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 900814488306352172) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632368042000) (lf 134701986283568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 891795195497594902) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 1026920779659116598) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672799) (lf 1117002666804314164) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287234073) (lf 828755799051681800) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 93464394285088) (lf 3383707) (lf 3383707))) (node (node (lf 2214797329) (lf 125354526933016) (lf 2214797329) (lf 2214797329)) (node (lf 125908377215173) (lf 8043735281518988918842) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202699612319) (lf 7305604284502109274124) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 909828290939273254) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 7453277332776530870314) (lf 548875)) (node (lf 55528894341157) (lf 1026904284635496472) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 9150539933640156676168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 7453250294686092181516) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3449251) (lf 7674737355146901635140) (lf 106507)) (node (lf 846773498580123788) (lf 119859250413626) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301387) (lf 1103490769752735756) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648386740299874350) (lf 891794095985967124) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916739) (lf 134705073422430) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 7010501423015074758682) (lf 2023655) (lf 2023655))) (node (node (lf 101165338624136) (lf 981896878281670732) (lf 101165338624136) (lf 101165338624136)) (node (lf 12819341489) (lf 1035951066443415604) (lf 12819341489) (lf 12819341489)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 111056580591648) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3293521) (lf 93465468403754) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8265096191712208519192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 9371900864724097204300) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678058756990325784612) (lf 891789697939456012) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 999907975236354118) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 123158993305676) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 134700509429786) (lf 5436465223) (lf 5436465223)) (node (lf 16040730801) (lf 7453178242589612261398) (lf 16040730801) (lf 16040730801))) (node (node (lf 46732801155093) (lf 102258474123275) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297241) (lf 9371900847131911159852) (lf 136901614297241) (lf 136901614297241)) (node (lf 102762974726248130400518164) (lf 7453151213295266594824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 855785094605422618) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214813709) (lf 1026940568519524363) (lf 2214813709) (lf 2214813709)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 761933) (lf 5682263784414951669772) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 101166076330020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 936853188446388286) (lf 11074084997)) (node (lf 10994520702000933650442) (lf 109962706092076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455614601) (lf 8486511196778003169364) (lf 114912455614601) (lf 114912455614601)) (node (lf 127008828350631) (lf 7231817312605183361044) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 125359358771296) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 855774097408770084) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 792716003695263766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632915856606773254) (lf 136348770959412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 1144014369366392884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122059885166742) (lf 693629115311538184) (lf 122059885166742) (lf 122059885166742)) (node (lf 140203706269886) (lf 1071941381092212762) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375596059) (lf 1144040758518464614) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 9372062982216054931510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913288357382577569822) (lf 5682272791614206427148) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260721) (lf 936838888352776228) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3539301) (lf 114361558040656) (lf 1630343)) (node (lf 26941055082509) (lf 15301640244) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 9371981942711529554020) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 8781388850795878055956) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 1008900880973856812) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027448521) (lf 16443179112) (lf 14027448521) (lf 14027448521)) (node (lf 2040053) (lf 936831191771381782) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 1116992772206690358) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 1008918473160097844) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12691900403601361141784) (lf 7453277314084833198088) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260681) (lf 96764002959392) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 774702702281457688) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8412697184591615311930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 765688905285763084) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 101166210678822) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 101166478983210) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 7527109335172172431384) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794375) (lf 8412724213885960978504) (lf 15503794375) (lf 15503794375)) (node (lf 1892579) (lf 855785093665898508) (lf 1892579) (lf 1892579))) (node (node (lf 1155211) (lf 3187075) (lf 909834883848290372) (lf 1155211)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 1103472078591655956) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089199) (lf 8191264177221939052564) (lf 2089199) (lf 2089199))) (node (node (lf 14161191059) (lf 94561490010123) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9150485875051465343020) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 630578716770140168) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 738675008263716890) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107127827) (lf 1035940073541779532) (lf 6107127827) (lf 6107127827)) (node (lf 12752224440) (lf 1144039658134208564) (lf 12752224440) (lf 12752224440)) (node (lf 990912328639266970) (lf 7674755336560062316552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 114355115524128) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3424597) (lf 7453340386469849055280) (lf 1089541)) (node (lf 127005875364007) (lf 9371900836136794882072) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 8412724216084984234060) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155788370116) (lf 936825694213242892) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 253969) (lf 10201653272) (lf 1071965570348154950) (lf 253969)) (node (lf 16040452267) (lf 139651667968076) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 909811795379175450) (lf 6375989323) (lf 6375989323)) (node (lf 15973613744) (lf 909809593067241494) (lf 15973613744) (lf 15973613744))) (node (node (lf 117108257235077) (lf 112159514787892) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115739) (lf 9371954890327439704108) (lf 34638576115739) (lf 34638576115739)) (node (lf 1098999269653364884) (lf 675614713043927048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16376365244) (lf 101165405372442) (lf 16376365244) (lf 16376365244))) (node (node (lf 6241394709) (lf 1026943869671735392) (lf 6241394709) (lf 6241394709)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 8191210142822503530532) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3293535) (lf 891820490707484740) (lf 13221601413)) (node (lf 11611234467) (lf 123156845821996) (lf 11611234467) (lf 11611234467)) (node (lf 110514207752328) (lf 9150611997831264501844) (lf 110514207752328) (lf 110514207752328)) (node (lf 135805189808295) (lf 765693303332274196) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 1105972) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 134701181108260) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 936849887629803542) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 900819990360948790) (lf 10671562903) (lf 10671562903)) (node (lf 855786745484361882) (lf 981886979388424244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108007568218308758) (lf 909801896485847048) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 1071946878649925664) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 10200973336) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 8412616119798322495546) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321423) (lf 675616916899020812) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 1071946878650351652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 7453367415764194721854) (lf 9740205138888510980100)) (node (lf 11068532859376786243596) (lf 102266795671606) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043708269824413548682) (lf 1103478674856214536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761226) (lf 765693306419363860) (lf 15973761226) (lf 15973761226))) (node (node (lf 5436088337) (lf 14630871130) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 1144008871808237612) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 1103490773510832196) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 765696601867157530) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 954865381221548043) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 981901273039798324) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 882806691161735176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 12348751904) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 7527046284777389129752) (lf 6644097059) (lf 6644097059)) (node (lf 7822338331541218279556) (lf 9372062984415078187066) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 891789696731185164) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 882796793409601574) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7674755353052736733222) (lf 90117)) (node (lf 11476983971) (lf 9371720692151699734552) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8486421118188385828936) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 828752500785184780) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110511187435657) (lf 3482023) (lf 891817186803892286) (lf 110511187435657)) (node (lf 103915460059277) (lf 125356540198966) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 134699301928968) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 909828289731313684) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 9150404810258172526636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027399313) (lf 134703462678598) (lf 14027399313) (lf 14027399313)) (node (lf 7986798647) (lf 909811792090497050) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462601) (lf 981894679258415176) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 1144030862041055284) (lf 17114325151) (lf 17114325151)) (node (lf 122610379350219) (lf 101164197412872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 891820483057057824) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3375437) (lf 891806190613872682) (lf 1597573)) (node (lf 125355399856260) (lf 9150485864056349065240) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 9371972920119112007752) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 101164465717260) (lf 1876069) (lf 1876069))) (node (node (lf 5167751181) (lf 3441021) (lf 1071964470836396100) (lf 5167751181)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769924) (lf 1103496267847827476) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 999880487445659668) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 630578721601978376) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 828755800259641370) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073868947) (lf 1008922874092453972) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8412553067204515938358) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 936823495189987336) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3227993) (lf 7674755358550294872112) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9371954879332323426328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 9371981929517390020684) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 7453160227091591118868) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 837753102634795032) (lf 1071967769371279434) (lf 647199)) (node (lf 1369121227842879504) (lf 136353669906516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448523) (lf 134703328296992) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8191093041535610290198) (lf 974899) (lf 974899))) (node (node (lf 116558232961156) (lf 123154362794036) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 837769590141796404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967005335) (lf 7674521149379438624776) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902398014) (lf 7453376403172240179226) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 9371900852629469298742) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690034767) (lf 7305577262904345001996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 891802892078989348) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3473761) (lf 936857586492899398) (lf 73735)) (node (lf 1417261) (lf 12214255668) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 8486511200076538052698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 909808493555613716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 12214951990) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 134701315194918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 855766399552307222) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 981884783653765174) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148511) (lf 954873077803057204) (lf 34638576148511) (lf 34638576148511)) (node (lf 48933972287513) (lf 7453232278088559411208) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 91265370996768) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8412634134196832010298) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 855785095410728998) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 8781559997477323096102) (lf 548871)) (node (lf 15235113123) (lf 954846689523826712) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101296848) (lf 828753600296828940) (lf 15101296848) (lf 15101296848))) (node (node (lf 900803497552822404) (lf 3375481) (lf 936853182003937342) (lf 900803497552822404)) (node (lf 103915460010125) (lf 109963645616186) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 666609718919331852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291535) (lf 7453340371076686266388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8412553061706957799468) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107603027) (lf 134705073340504) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 6272631660065350516762) (lf 17114783975) (lf 17114783975))) (node (node (lf 101165338640532) (lf 1144024265575612488) (lf 101165338640532) (lf 101165338640532)) (node (lf 140200551833775) (lf 1117012562409111604) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 108857557303328) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3211601) (lf 909820590197129258) (lf 1204363)) (node (lf 56628540203047) (lf 8412634115505134338072) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 8265096220299510841420) (lf 48933703852103) (lf 48933703852103)) (node (lf 59930162274341) (lf 7453367388276404027404) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552835717) (lf 3359103) (lf 936857580050448454) (lf 112711552835717)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989720716) (lf 1103472078725873686) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040911055) (lf 6051225692985136201750) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704425491) (lf 1116987274916986924) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 8412670155297269645356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 828743704423596040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 765696606027989018) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 1117009264881107028) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13356277955) (lf 7822338321638029361206) (lf 13356277955) (lf 13356277955)) (node (lf 794717) (lf 1071931485487562760) (lf 794717) (lf 794717)) (node (lf 3277089) (lf 792723700276658212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 936845486496284720) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 11543150636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99135754527523827993837576) (lf 9150566961834990714964) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108203214782563847118798886) (lf 6272586620770541846548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 981868290979348504) (lf 122052770775128) (lf 1187975)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1103473179177041956) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 765694405930991638) (lf 811091) (lf 811091))) (node (node (lf 10256524826167014998022) (lf 125353654517812) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1026920777309929524) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577716375) (lf 828747002958528520) (lf 16577716375) (lf 16577716375)) (node (lf 140204243271902) (lf 909811794104107034) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715013) (lf 9371954895824997842998) (lf 55530236715013) (lf 55530236715013)) (node (lf 69825364451407) (lf 8191020978444014092300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 909817290588504100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3424613) (lf 936859785516154954) (lf 1122439)) (node (lf 24741897609229) (lf 14227767348) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 9371972933313251541088) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 7010501419716539875348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 13422911560) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 918828887084269612) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 1103503966308384816) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 891795196571336726) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 1026920777309929483) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732412989545260630046) (lf 1144024264971190324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769369) (lf 7453250292487068925960) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 891809487940616224) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 126454038577176) (lf 6509830169) (lf 6509830169)) (node (lf 117111478853765) (lf 8412670162993851039802) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 7453178237092054122508) (lf 17114587343) (lf 17114587343)) (node (lf 3359035) (lf 936849888703545382) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 792726998811541546) (lf 286739)) (node (lf 10773132750418740527108) (lf 1035911484024455192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512067) (lf 9371900862525073948744) (lf 13490512067) (lf 13490512067)) (node (lf 1876195) (lf 765688908372852748) (lf 1876195) (lf 1876195))) (node (node (lf 221195) (lf 3473785) (lf 891820484265033796) (lf 221195)) (node (lf 846771849111306380) (lf 123157785346106) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 134699570364428) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 891794097059708948) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 16644137080) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7822320301741961707564) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7305649328194964455450) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1008918476045942860) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 1117015860944044084) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253867210) (lf 7674737322161552801800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 999910174259494944) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3342673) (lf 909828291610361904) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8412670144302153367576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 8265123241897275113548) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076771388835266596) (lf 891789699013197836) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 918828891648401546) (lf 3506559) (lf 108858631192646) (lf 918828891648401546)) (node (lf 16040468655) (lf 125358016593996) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 765696606900404250) (lf 6376005711) (lf 6376005711)) (node (lf 1949904) (lf 693636812966674454) (lf 1949904) (lf 1949904))) (node (node (lf 5704425477) (lf 109960223064116) (lf 5704425477) (lf 5704425477)) (node (lf 16711622809) (lf 8412697176895033917484) (lf 16711622809) (lf 16711622809)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 909828290133966874) (lf 2007261) (lf 2007261))) (node (node (lf 6241394715) (lf 1026940571136852058) (lf 6241394715) (lf 6241394715)) (node (lf 13624729795) (lf 8486421108292781178934) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 666609712812425228) (lf 15101305051) (lf 15101305051)) (node (lf 3211559) (lf 7453340379872779288612) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 104465953390654) (lf 13221568645)) (node (lf 102816082665643) (lf 112161729380396) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 9150593983432754987092) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941383) (lf 7305604288900155785236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 1143997877296545816) (lf 1302667) (lf 1302667)) (node (lf 1450157) (lf 126458870415456) (lf 1450157) (lf 1450157)) (node (lf 16040714439) (lf 1103496268921569316) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 792716004769005590) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 139646432870411) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844221082) (lf 900822184887795764) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135254830104726) (lf 693629116385280008) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162371) (lf 765702099425329184) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1144050653854679160) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 7822320309438543102010) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321435) (lf 7305586270103599759372) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 8191291207615796346916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3457383) (lf 114361558171728) (lf 1122313)) (node (lf 59926403915789) (lf 15435874356) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698520779) (lf 1103458883646619656) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 828753600833699860) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473609) (lf 14227767307) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 1026915279751774252) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101206735) (lf 1103489673596534846) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 936831192845123606) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 1116992772475125814) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325111) (lf 1035940071326974004) (lf 12819325111) (lf 12819325111)) (node (lf 12691900407449987383320) (lf 792708307113869320) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293449) (lf 104465953177632) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 6715389545532692463640) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8412724206189379584058) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 101164465258508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 1071957877524906022) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 101166479114282) (lf 1106053)) (node (lf 125905692565637) (lf 8412553050711841521688) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8486511190180933402696) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 882806691430170636) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 3219847) (lf 936856480538820676) (lf 1269899)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301381) (lf 1103478675661520916) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 909808495569223700) (lf 1958095) (lf 1958095))) (node (node (lf 10403111059) (lf 94567328546860) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9371846803936382615596) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 828753601236353050) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6107389979) (lf 1117004866834595916) (lf 6107389979) (lf 6107389979)) (node (lf 12752224432) (lf 1144040757645852724) (lf 12752224432) (lf 12752224432)) (node (lf 999919527894007962) (lf 909801897425715208) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326235) (lf 114356189265952) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3473749) (lf 7453367408067613327408) (lf 872488965)) (node (lf 819750800901554310) (lf 8412697165899917639704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 9150593979034708475980) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155788370084) (lf 76972793987084) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 385041) (lf 10201686040) (lf 936859779073704010) (lf 385041)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 134700509888538) (lf 7449731147) (lf 7449731147)) (node (lf 1704112) (lf 82469277925398) (lf 1704112) (lf 1704112))) (node (node (lf 83572884127876) (lf 116553870114827) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576050203) (lf 9150611975841031946284) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098995421161226388) (lf 828744803935240200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089087) (lf 7453340374375221149722) (lf 2089087) (lf 2089087))) (node (node (lf 1279072873855795220) (lf 1035951068658057312) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 855774096133701668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 909834889216999492) (lf 11074183301)) (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 114362699792520) (lf 9371972926716181774420) (lf 114362699792520) (lf 114362699792520)) (node (lf 1108016365720846534) (lf 101165002129428) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 425995) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1103512761596231716) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 101165136805910) (lf 2023651) (lf 2023651))) (node (node (lf 12282175639) (lf 918834388602028086) (lf 12282175639) (lf 12282175639)) (node (lf 1548475) (lf 1035930175722176564) (lf 1548475) (lf 1548475)) (node (lf 53332287332425) (lf 74772696530952) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 101166210138144) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 9150485882748046737466) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114603743) (lf 6051225687487578062860) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 828755801064947750) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3260783) (lf 882809986475393086) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 134702523547656) (lf 1679437) (lf 1679437)) (node (lf 15973761194) (lf 765693307493105684) (lf 15973761194) (lf 15973761194))) (node (node (lf 5436219409) (lf 15033171975) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 7527091331768779194412) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101206733) (lf 134703328460868) (lf 15101206733) (lf 15101206733)) (node (lf 8121147495) (lf 101165404782618) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 981886979388424203) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 1008922871206674484) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961290) (lf 891813890416492552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162383) (lf 12348882976) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 7822338331533634011208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 909804095509102604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7453376409769309945894) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 909818390100131878) (lf 155653)) (node (lf 12013854883) (lf 837753097467363352) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 9150503904843137646664) (lf 56629748359235) (lf 56629748359235)) (node (lf 15101313244) (lf 7453223273088327909388) (lf 15101313244) (lf 15101313244))) (node (node (lf 684626317392527492) (lf 3359091) (lf 7674755366246876266558) (lf 684626317392527492)) (node (lf 103915728511141) (lf 126456051843126) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 134699302060040) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 936849887495585812) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 15301640203) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 9371765739143089799212) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101206673) (lf 134703462809670) (lf 15101206673) (lf 15101206673)) (node (lf 17114800375) (lf 84668301180954) (lf 17114800375) (lf 17114800375))) (node (node (lf 101715094446217) (lf 1026930675263766600) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309487) (lf 1008926169741606964) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350171) (lf 7453340364479616499720) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 909834881834975264) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3457357) (lf 891806191687614506) (lf 1204359)) (node (lf 1026915284114751620) (lf 9371846792941266337816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 9371981927318366765128) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930162520133) (lf 101164465848332) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 999906876395864132) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 134700107235348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 81370840498196) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9371864818334892130348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076821) (lf 5534689829625983565832) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712106168) (lf 7305676349792728727578) (lf 16712106168) (lf 16712106168))) (node (node (lf 837756402512576650) (lf 1026937269984591883) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 7822320307239519846454) (lf 5033730115) (lf 5033730115)) (node (lf 761947) (lf 936823496263729160) (lf 761947) (lf 761947)) (node (lf 3178785) (lf 7453232293481722200100) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 909823887658270768) (lf 4630618117)) (node (lf 1400875) (lf 9371972893730832941080) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 9372062994310682837068) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 675621313871790100) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 954846692946640920) (lf 114356189331536) (lf 647215)) (node (lf 1369121227842879504) (lf 139652204838996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448519) (lf 16442392608) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 828753600967917590) (lf 1007715) (lf 1007715))) (node (node (lf 116558434312324) (lf 123154631229492) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559963) (lf 918834384642424884) (lf 105016045559963) (lf 105016045559963)) (node (lf 14161600663) (lf 675614716802023432) (lf 14161600663) (lf 14161600663)) (node (lf 140204310388959) (lf 7674737332057157451802) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 8265123229802647207990) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701915) (lf 7453151215494289850380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 8191246171619522560036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 188423) (lf 3490145) (lf 108863999901766) (lf 188423)) (node (lf 26941055131685) (lf 12482723892) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 9371972930014716657754) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755045) (lf 81369766297620) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581133446) (lf 12482723851) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 819749693805723692) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292496) (lf 134701583630378) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 7305793441184017317910) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 1008906381149601846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705591) (lf 1008916274136809524) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426865689) (lf 747672310840082440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 891806189405683744) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 119856968712216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 8486421110491804434490) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 7010456379322219577356) (lf 17114587355) (lf 17114587355)) (node (lf 3408183) (lf 882806693175001126) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 91266445148198) (lf 155659)) (node (lf 1351717) (lf 981868287690702872) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 8412670170690432434248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683))) (node (node (lf 900803498022609030) (lf 3408249) (lf 936853183077679166) (lf 900803498022609030)) (node (lf 846773498580123812) (lf 112162668904506) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939109294114897932) (lf 1103466580496564236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 855765300040679444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 15436177510) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9150422824656682041388) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745107) (lf 16442523736) (lf 1745107) (lf 1745107)) (node (lf 2089207) (lf 6493992588950267789338) (lf 2089207) (lf 2089207))) (node (node (lf 828746454143238280) (lf 1144024265844047944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371806279240076607646) (lf 1144034160575987764) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 882780299661443080) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 108858631045152) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3244369) (lf 936842186887659562) (lf 1335435)) (node (lf 10846928735012479320070) (lf 9150503878454858579992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 8412670172889455689804) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678076773038304280644) (lf 7453376395475658784780) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 774698310208405636) (lf 3383707) (lf 8191291226307494019142) (lf 774698310208405636)) (node (lf 11879702699) (lf 116561923440716) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 134700241453078) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 828747003898052630) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556974613) (lf 100059182432267) (lf 3556974613) (lf 3556974613)) (node (lf 9076653868811560468630) (lf 8486457131592242069548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 7231790284410349322248) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007725) (lf 7453277323980437848090) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539877081226) (lf 1144030862913814612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713411) (lf 8043699250522946633782) (lf 13624713411) (lf 13624713411)) (node (lf 6241820749) (lf 1071931485487693832) (lf 6241820749) (lf 6241820749)) (node (lf 3326241) (lf 882806693040783396) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 96764003287088) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 100067101294636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455614661) (lf 9371927890719907987540) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 828747003763834900) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 1008889888475185176) (lf 130849266532440) (lf 1302673)) (node (lf 11879702701) (lf 136354072559706) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 134702523777060) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 765694407004733462) (lf 811059) (lf 811059))) (node (node (lf 10256632912558071889926) (lf 126452897726516) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 1035927976698888244) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577519767) (lf 7305604282303086018568) (lf 16577519767) (lf 16577519767)) (node (lf 140204243271870) (lf 936833390794637338) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 9371972910223507357750) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756454942) (lf 666609717644263436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 8191264186018032074788) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3457381) (lf 111063023157322) (lf 1237127)) (node (lf 59926403964965) (lf 14630469684) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 9371981940512506298464) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059760200) (lf 7453223277486374420500) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 954857684640104492) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 134703463465030) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 7674755344256643710998) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 1026920779927552054) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732696719070832476190) (lf 954875276826345524) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66526426767385) (lf 765686709349597192) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 909823886718533664) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884619280) (lf 136349643374616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571875973) (lf 9150539925943575281722) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587295) (lf 693631314334793740) (lf 17114587295) (lf 17114587295)) (node (lf 3391803) (lf 101166210547750) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 855785095679164458) (lf 548883)) (node (lf 10773348923200854310916) (lf 1116976278525083672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181639) (lf 8412697192288196706376) (lf 13893181639) (lf 13893181639)) (node (lf 15369789635) (lf 7453277316283856453644) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3506553) (lf 8191246189211708604484) (lf 352267)) (node (lf 846773498580074636) (lf 125356808634426) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 134699570495500) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538181550126) (lf 7674755343157132083220) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403094675) (lf 17046683659) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 8265042159511796252716) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794259) (lf 5534653800828964536328) (lf 1794259) (lf 1794259)) (node (lf 2023607) (lf 7453223280784909303834) (lf 2023607) (lf 2023607))) (node (node (lf 3959676955) (lf 1026932874287022156) (lf 3959676955) (lf 3959676955)) (node (lf 12685090993) (lf 1144037459110920244) (lf 12685090993) (lf 12685090993)) (node (lf 999920078253867162) (lf 891787498916200456) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 111057654333472) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3375445) (lf 101166881636400) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8486457120597125791768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 8412697194487219961932) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304034852) (lf 909804096448970764) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 918828891447050372) (lf 83571943604235) (lf 1071965570348023878) (lf 918828891447050372)) (node (lf 11745452199) (lf 126457528238156) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 1103490770692259866) (lf 7449747535) (lf 7449747535)) (node (lf 1949872) (lf 101165136347158) (lf 1949872) (lf 1949872))) (node (node (lf 5704687637) (lf 109960491499572) (lf 5704687637) (lf 5704687637)) (node (lf 136351858475160) (lf 8412724198492798189612) (lf 136351858475160) (lf 136351858475160)) (node (lf 121510330671253) (lf 666607517547266056) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 101165405241370) (lf 2007229) (lf 2007229))) (node (node (lf 1812111373) (lf 1117012563684425818) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 6051198665889813790732) (lf 14832853205) (lf 14832853205)) (node (lf 3227943) (lf 7674701308757696561188) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 999903583229689918) (lf 10000375941)) (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 114362699792580) (lf 9371954912317672259668) (lf 114362699792580) (lf 114362699792580)) (node (lf 135805726941351) (lf 7453178241490100633620) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 11543085067) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 136354475212896) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 134701180977188) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 891813891356016662) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 837769590141796363) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844155546) (lf 918836583665713204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135254024700054) (lf 101164196823048) (lf 135254024700054) (lf 135254024700054)) (node (lf 3187075) (lf 855774093314916384) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1144050654123114616) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943859833552900) (lf 8043681238323460374586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202833862875) (lf 7453160222693544607756) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326257) (lf 999889283538681892) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 12348883032) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 16643981364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698537163) (lf 1103463281693196296) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 7453232284685629177876) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957257) (lf 14228217940) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 1035922479140732972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556937) (lf 134702925807678) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007253) (lf 82470352125974) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 918836583665713163) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325103) (lf 1117004865827602484) (lf 12819325103) (lf 12819325103)) (node (lf 103972048137830297449857048) (lf 792708308187611144) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326217) (lf 108863999754272) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 6862963498122637312024) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 9371972912422530613306) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 855760899175350284) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162431) (lf 7453340380972290916390) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7453340383171314171946) (lf 1138821)) (node (lf 94569074278532) (lf 7527172385566955733016) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 9150593976835685220424) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 891813890684928012) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 3375485) (lf 936856481612562500) (lf 1400971)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 134702523645972) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 8781559987581718446100) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 837764092583575563) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 7305541231908302716936) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 7305658335394219212826) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897410068490) (lf 981901276059746388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12752191664) (lf 1144050653250650164) (lf 12752191664) (lf 12752191664)) (node (lf 1810525) (lf 8191264170624869285896) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 6980042784) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 7453376415266868084784) (lf 1409359877)) (node (lf 1035923583015338118) (lf 8412724187497681911832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745221) (lf 9371954907919625748556) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099004218327990436) (lf 1071933684510818316) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647185) (lf 83572212269080) (lf 936859780147445834) (lf 647185)) (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 134701180551200) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 82470351667222) (lf 1007735) (lf 1007735))) (node (node (lf 954846693886673028) (lf 116557561364532) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909034) (lf 9371972904725949218860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 7305793443383040573466) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279072873855795212) (lf 1117015861950873696) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 7453367401470543560740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 936856486981271620) (lf 13221666949)) (node (lf 12550791339) (lf 126455380754476) (lf 12550791339) (lf 12550791339)) (node (lf 114362699776136) (lf 9371981933915436531796) (lf 114362699776136) (lf 114362699776136)) (node (lf 1108016365720846502) (lf 855765297221861396) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 1138740) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395921) (lf 134702523793446) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 101165136936982) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 918834388870463542) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 1116994970222805044) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769429) (lf 74773770272776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 891803990382395424) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 9371846811632964010042) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 7453250308979743342630) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 7453376422963449479230) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 112162400469046) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1103489669972656136) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973564586) (lf 7453277320681902964756) (lf 15973564586) (lf 15973564586))) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7822239236948668891180) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556881) (lf 1103503967650562116) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 855768595756744730) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421438472) (lf 1026922976333217803) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292319) (lf 1026937269984591924) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 909828288926007304) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 891817184522125344) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 8264916047727113371672) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 8043699260418551283784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517664) (lf 76971719786508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 7674737338654227218470) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 8191264187117543702566) (lf 286725)) (node (lf 15235080355) (lf 900803493190074392) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 9371864833728054919240) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958095056) (lf 738667310608580620) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 909831584239665214) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 666609718516678668) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 101165002588180) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 15301959780) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 7379535393577343860780) (lf 101717107957927) (lf 101717107957927)) (node (lf 8265082710607389065360) (lf 134704133767248) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 84669374922778) (lf 2040055) (lf 2040055))) (node (node (lf 828746454143238280) (lf 1035937874518523976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309471) (lf 1026940568519524404) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439179) (lf 855758701897170952) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162391) (lf 909835981346619424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3490125) (lf 909820589123387434) (lf 1335431)) (node (lf 125355869642884) (lf 7822338305145354944536) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 9372062992111659581512) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930430971941) (lf 7453340366678639755276) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 112709673787525) (lf 3506557) (lf 909835982286176326) (lf 112709673787525)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 134700107366420) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718383) (lf 1071938082557329428) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8043735273822407524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 5682263782215928414216) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 7453250302382673575962) (lf 1040507) (lf 1040507))) (node (node (lf 981871590588432522) (lf 1026937272601968724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 8265042165009354391606) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 999873890375893000) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 7453250307880231714852) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 909823888732012592) (lf 2483200005)) (node (lf 32438613270563) (lf 9371981900930087698456) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874249) (lf 8265123246295321624660) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 675621314945531924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 954846693215076376) (lf 1071971067906162768) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 123159932829786) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966989007) (lf 134705073340448) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 7453232285785140805654) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 125353386082356) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 954863182198259764) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577716423) (lf 675614717875765256) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388927) (lf 891797395594592282) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846487) (lf 1144039658738401380) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 8412724203990356328502) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825498701903) (lf 7674512144379207122956) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391789) (lf 891802893152731172) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3514795) (lf 108864000032838) (lf 319495)) (node (lf 26941055131661) (lf 13422362676) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500821782538) (lf 9371981937213971415130) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273498697) (lf 81370840039444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 12483387450) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 837764092583641132) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632502259728) (lf 1103489672657010736) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1108019663920054450) (lf 7674737329858134196246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 1008906381418037302) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 1026930672914726964) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526963769417) (lf 747672311913824264) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 909820588183601184) (lf 3547567) (lf 3547567))) (node (node (lf 6509830175) (lf 123155503644696) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 9150503897146556252218) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 891813892429758502) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 7305703380186586021930) (lf 286731)) (node (lf 29140078338083) (lf 1008889885857579032) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106405347334) (lf 8486457146985404858440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3424633) (lf 104460584681534) (lf 1138699)) (node (lf 792728653582860428) (lf 116560715481146) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 134699569905676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493358686254) (lf 882786896731209748) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 9371783753541599313964) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698586323) (lf 134706147213400) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 828752501724708890) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338640520) (lf 954875280517398604) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819341497) (lf 1026943867054456884) (lf 12819341497) (lf 12819341497)) (node (lf 122610245001371) (lf 882780300735184904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 936859778536783904) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3260753) (lf 936842187961401386) (lf 1597579)) (node (lf 10847144907794593103878) (lf 8043735262827291246616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 9150539935839179931724) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280612) (lf 7674737324360576057356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918813498284261508) (lf 3408255) (lf 936857581124190278) (lf 918813498284261508)) (node (lf 11879702695) (lf 119860458373196) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 134700241584150) (lf 5436465227) (lf 5436465227)) (node (lf 17114718415) (lf 7305604289999667413014) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704458261) (lf 100064886702132) (lf 5704458261) (lf 5704458261)) (node (lf 12416639129) (lf 9150539918246993887276) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726246480931749908) (lf 7305577260705321746440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 792718202718519322) (lf 893021) (lf 893021))) (node (node (lf 2214813717) (lf 1008926172627337306) (lf 2214813717) (lf 2214813717)) (node (lf 14161584323) (lf 8265060179407863906358) (lf 14161584323) (lf 14161584323)) (node (lf 761941) (lf 5534689831825006821388) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 909828290805055524) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 909831590682116158) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 102266124582956) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 110514274869385) (lf 8412724220483030745172) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 7010456383720266088468) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 139652607492186) (lf 1450159) (lf 1450159)) (node (lf 16040714443) (lf 1103486373316771876) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 7453277321781414592534) (lf 679987) (lf 679987))) (node (node (lf 10256632915856673923078) (lf 136348502523956) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 1116992771199516724) (lf 102816351084699) (lf 102816351084699)) (node (lf 135254830104774) (lf 7453178234893030866952) (lf 135254830104774) (lf 135254830104774)) (node (lf 140204243140798) (lf 84669375381530) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 9371981917422762115126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913288357932668928030) (lf 8781316788803793485836) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244337) (lf 8781559996377811468324) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3506533) (lf 111063023288394) (lf 1368199)) (node (lf 59926403964941) (lf 15033172020) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410282221763) (lf 9372063005305799114848) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621361843598295112) (lf 8191093040436098662420) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5435957261) (lf 13691347020) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 981879282806980652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027448525) (lf 16443179096) (lf 14027448525) (lf 14027448525)) (node (lf 958517) (lf 909809594007109654) (lf 958517) (lf 958517))) (node (node (lf 18143619768329) (lf 1035927978913873974) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719070564040734) (lf 981896874993221684) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12691792317210304249880) (lf 7305703361494888349704) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227913) (lf 96762929217568) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 9371900854828492554298) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918371161129118) (lf 693631315408535564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440955) (lf 999900283486847014) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 909828291207708714) (lf 548899)) (node (lf 10773348927598900822020) (lf 1143997876691959832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486189767) (lf 9150566955237920948296) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 792710506137124876) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3539321) (lf 891820485338775620) (lf 614411)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 134700106776596) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 909808494495481876) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 17046790270) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 8412616112101741101100) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 5682227753418909384712) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 738675007189975066) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 1026932874555457612) (lf 3959644179) (lf 3959644179)) (node (lf 104466222612656) (lf 1117018059967332404) (lf 104466222612656) (lf 104466222612656)) (node (lf 999920078253801626) (lf 891787499989942280) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 1071967769371164704) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7305766433879904206896) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 9150539907251877609496) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 9150566957436944203852) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 909804097522712588) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 139275) (lf 100064886702087) (lf 999907975907491910) (lf 139275)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 909811794976522266) (lf 5302214727) (lf 5302214727)) (node (lf 15973613744) (lf 891795194289324054) (lf 15973613744) (lf 15973613744))) (node (node (lf 117108257235091) (lf 112159246352436) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 8191020976244990836744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 999900282681540634) (lf 1810621) (lf 1810621))) (node (node (lf 2214764557) (lf 1144034161448697946) (lf 2214764557) (lf 2214764557)) (node (lf 15235342531) (lf 9371864823832450269238) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 6124985642184786214924) (lf 14832853197) (lf 14832853197)) (node (lf 3260711) (lf 855774095059959844) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 104465953521726) (lf 11074117765)) (node (lf 102815948431523) (lf 119858310889516) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 8486529211176512684116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 693635712381304852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 11543863340) (lf 1695883) (lf 1695883)) (node (lf 1450129) (lf 139653010145376) (lf 1450129) (lf 1450129)) (node (lf 1712209) (lf 1103503965503078436) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 909828289865531414) (lf 2007251) (lf 2007251))) (node (node (lf 100615985504407) (lf 900819990092513334) (lf 100615985504407) (lf 100615985504407)) (node (lf 846779546229620890) (lf 954865381221548084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135254830006422) (lf 891787497707929608) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195139) (lf 909817289648668704) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 94568200896536) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 8265042167208377647162) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195679) (lf 675616915825278988) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375413) (lf 90166933520420) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 130854232637528) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 17046683700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 1103472077786349576) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 7453250299084138692628) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288604689) (lf 14630469643) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 1116987273641361452) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14027432137) (lf 1103503967247908926) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 1071939182068957206) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 954865384644313146) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325087) (lf 1144026463994478644) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 855785093397463048) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 111063023042592) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 7379472332187444281368) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172896167502018) (lf 9371981919621785370682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 882782497342226444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 7453367402570055188518) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7453376411968333201450) (lf 1204357)) (node (lf 125355869642914) (lf 7822320290746845429784) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 9371954905720602493000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 909828289194442764) (lf 1859779) (lf 1859779))) (node (node (lf 1663115) (lf 3391869) (lf 999906875724726340) (lf 1663115)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 1103489670777962516) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 936830092259754004) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 900814492534374444) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 8043699245025388494892) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 7453115184498247565320) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 7453232287984164061210) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120407194820755) (lf 981901276328181844) (lf 120407194820755) (lf 120407194820755)) (node (lf 12617973936) (lf 7527109351664846848054) (lf 12617973936) (lf 12617973936)) (node (lf 6510321755) (lf 909801898499457032) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 130849266401312) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 7674737344151785357360) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8486511163792654336024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 9150611993433217990732) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 675621310113693716) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 385035) (lf 819738704125280280) (lf 999910174259609674) (lf 385035)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 134701985955872) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7453223278585886048278) (lf 974947) (lf 974947))) (node (node (lf 116558434312338) (lf 119852807651339) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957909018) (lf 9371981911925203976236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1098999269653250196) (lf 7305586267904576503816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544902529118) (lf 7453367395972985421850) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873453092876) (lf 1144037459715145824) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329612) (lf 7010429357724455305228) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195179) (lf 7453376408669798318116) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 107764488273988) (lf 13221798021)) (node (lf 12550758563) (lf 136350985551916) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 9372062998708729348180) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 882786895388737556) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 12214919222) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 136354877866086) (lf 3557187619) (lf 3557187619)) (node (lf 53331750363153) (lf 101166210834470) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 954863182198259723) (lf 10671546515) (lf 10671546515)) (node (lf 1548461) (lf 1144016568389681204) (lf 1548461) (lf 1548461)) (node (lf 53332287332377) (lf 7453223270889304653832) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 909818389160312864) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 7822338323837052616762) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862863) (lf 6272586616372495335436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506485) (lf 828759099599880230) (lf 3506485) (lf 3506485)))) (node (node (node (lf 84122371432581) (lf 3309935) (lf 7674737351848366751806) (lf 84122371432581)) (node (lf 103915460059301) (lf 116560447045686) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 15168258218) (lf 792714904183635988) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 8043600165833586163756) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432081) (lf 134703328591940) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 882790193923620890) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 1144016568389681163) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 1035944469373550644) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 936849886690279432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 909831583300042784) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 8412490000317058220056) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8265060189303468556360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944727638820388896) (lf 76972793528332) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326271) (lf 891803991590617126) (lf 3326271) (lf 3326271)))))))
set_option maxRecDepth 524288 in
private def p37076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe41b55245819a034c922525785f208ea87fc5f721fd49568f3882ca4a710d43adc0630eb51d863b0840e85ff099416142fb85fe0bec3b452518ef6031a927c76f111249363e782c8844f089c11748879142221c368517984c645e2925c063007e01d2924c2d30735491e19d836aa48b1274057524382de03c414d87b8a483018c020844100ed48fe07982c8a47b17dc273518d8e7a1a4a3dcc063239e216c3dc822d0026001c8c651cf80c61dcc3c791cea477018c0b7814e8ff721f43fd5199818e46640f64797a38e1e5a8cec019018e46743ab48099112202291cc1fd052148de08991f8902f200440b523583fa0872919c77d018d43fe06384e721fe1dea918c2b30d6548be1698290a35f07ec8d7522d833628ea915d1e70ef148a6088814884930cec124517380de45ca913c0950491485e37492168fdb22843f65225a38e1ea2911c87d0f85488613182c6a43f026407f828723214876157823aa4371c6c90cc731111a228444f5205813648128e5c0cd01b2472a38ec6e90a1615942d0871ca2e70abc8b952178df21c6a90ac24b2327464c3e0484991422122909d1c70f81484634486b4911f224444747838f06031a907c5010c1520de4508836a41b1bbc16e82f2a3b707d48ed9180a41709443df889b0f9a0b22904c2dd05e1481e0ed838ca40b04540d5520385c60d9419f48ab915a22ac8ad5201899203928ffc4d50bdd47f607e87b0a3f707ec10e5179819a034c8bc51f980da077c1868164a3ef092c8fac0c7233a1efa3dec8990f7947ce07e80848eab031c3bd875523e31f2c16451ef812e12ec063877b0eaa1f2c8f6c29f059147ae44487b4a3d31ea48f3c8890edd43ae03390eaa3cb01940a551c180ca47023f5c8ad0fd5478e070838ca3c31bbc17891590e3547363df91cd058943ae01e80748eef226c3bb47698da21cc487588848e871da43a151df8dd21da48ad51dd812a019c0fa91d323b7092c3d991bd91361efa8dbc06723a51ec604c91b68ec3205c06387610f091d7e3d887b90eaa1d7c3b58815237947663bf80c68eb7031c3bd877f0eaa1d6c3b58811237b46f403c51d7911220428eac7b910b620528e9c1f5045d47461d38410a39f01d40028148a39b226c3e651cb809e02128e4c09f098603928e2d1c5018d470e8e180c6a38f22243c551c58f1622243bf51c38f02446c0a451c1818e1dfc8dfc75b0f1605423e9c75f0fa546f6004840aa37702648bc51b991321e1a8dbc04d0159465e0329196a36b059c04251b380ca00fc078816f236301d48bdc0c722f61daa8d7c2bb00de0c2c11d51ad90fa1e628d5c44d07f546268c487b0a35307340a451a785760ca28d2c8990f61468e03580848f2b226c3ca480d913220328d0c0c70efe1d6c4088408a33f031c3ca919d91361df28cdc0c7233345ec3d2519782224656063877f23271d6c3c5814aa323015c056518f830a02123c6c78d10fa1eda8c6c14900ea462e3c3918991321daa8c3c4510a9d46163af87b8a307013404242278f72031c3af8782843f087c01082268353026c0d441ad813606b28c0c1f5045906b608d81aca2ff0b0c8bec0c70f9645ee44c877aa2f301540565177819a033c1c6517580de0aec8b9c1fb0475022e035808aa2e31be43a090d90e3145be011916d806a087287ac05321e945ae3a0876991561da444ec89d0e6145a604d81aca1b71be486d51678d3e1d328b2c715065e056c1738326a2c71bd41f287e98b7a14da3b3c7670fd1452e8a587eaa2c31bd43914765840a081c373471d8a5620f438e8765112945162d59144a2bf056c194515d833606ea8adc6f9229d456644687d991421f628abc7150e4145568888036a2a707f402b8220a2a31c043a147e3915a1f8a8a7c7270e854536455914b915a1f5a889c2f30fb71cc488987daa2931ba438e51478b6e1ce28a2c1eb0bf9450e27f86b69073224441c514182421b9a89fc05b0441211e45688468e431bc439047638ec61f9c181479f8f3e44f644887daa2770b5c16780e4a2730adc13051378b7a0fbc25151358b6e11cc25151338bf644c6447889110c118e63798638a25f007c01983f8a25b07fc0fe835684ff07f413f8260a2570de41a951298a921504092512780d6040c04250fd876643f2890d1211b4610b46ca5121a24236942188d92a24b0d741ab47f591321fd2891c35f0e714486221842b1b2d447e0388711083d4476409911b90fa1e3288cc0d701ba00da88bc6eb0c6a4456398886b22272244451511183fe080437345518e22154403884cb083d443e3838720a21b1acc35d82b32217135407251098b76129a883c6db0dc2154a882c4af09c9214644c8850a20716ec25547258de21c92880c06b0206022287fc899105143f604f84cb08f1155e2ab86dd0aa143ee3008738a1f3154c2a8871121ed43b604f83ad21d943de2628071089a0eac20f50f580d604142298088a1e7131c2f750f180d61314228841ea1df01ac0828453010d43b624784c308f143ae456889ca1d3080c13050e78dd21c6c31790e5911a21a6450886884eb09d4871c7310f92220c45250e18b761ce286fc657219d43762cf857ca1b71c6c3a090d99116435e45688aaa1ab048c0d350d38dc21b7432f865b057a08ea868c6e90dfa1c72289c5110a2600da867c203056a090a38cc6e90e31) (ReplayFast.packedGroup 6 0x3cc14e87ab10fa1f4416447c991061f223d3d2cd02961e9c3f4923f1a9e3c0c8758e5525d30604799523f83ea025414e806d06761ed412887bf11361f349748181247e35f2974c29d25d11fa678f8f5f035e39d40c08fe88f4f1e9c3f48d4f1e0643ac72a92eb8226476a875c0f3053a05d492790ea8fd307d40338095053a01b419d82510f7e226c3be87cd0f6a4bac08981650fd203cc8e95245808210fc03c51d3853a0b223f4c1e1019a044c02a81cf053a02646408d591b3a03dc95180c71b3212f46c88545027a02bc92287e88f6b0a7404a81f5067609443df889b0efa1f0444487b50ede1d640e78067021e06bc6ac80f3007a031c8e9801900f212b432083a1080a108420f8f86a5d70a7404a81f5067609443df889b0f9a4ba691f8d308f4f025414e806d1ac63c7c7af80f3039e0cec0d78e750226059406681e1200e1e9c44d87bf23211e9e031877d0f4e1fdc063836d0b8e07b4802c17b20094b9e07990eaa5cb0d7c14652dd8e721b5433f52cd82964b3479692dd1c2b38540d88f6ca5bb46d481952cd82964b3496e8f271ece4b94708c1b11c214b968da9016a5bb0a7404a81f525ae4b746f58f0304ce4b8e12587bf11361f3496852dda5ba4b8670f92df83623dda96ed2db00da060c0b291cb25b14b6e08992d9a5b206c40d78dc4a5b337ec0da8e62a5a30a7496852d7a5ae46d479952d781fa01b48da808525ab3ddc969c1af1d054b4607b82c2a59b3c7c7af9229253f06c470652299fd246d6026806d253d052e0a592291fea40e479d901d1dc23dfc8da92158362389a8dacf3b02220734049929d009a03f403591b524294a7607e929ca42b07d414d8067242948a69148f2d1fc2404476792c78126073c19d811100ce0a9c0fa82fd258d48a63c3922124524b0679392959c2206c47b35229a4523ac46ea81b11d7148a60fa8095053a48a46f580ed259548a617e81d303ea0254033829d06764b42910cf1f1ff738340d88f5e8f6312f43c5d00308a23fea3c3c06b01fa01348c0878b1e4e3b248da80fd053a46fc3c388990f963d9c07b92210f611e2e914878b1d61463e02680fd00d646d23c5c2fd03a607d402680fd053a3c0c8c788890f163cca8c7c09501fa1f0494e824a8f17019c035878b2566463c72a522983ea025414e833b04a21f04444878b009a03f403591b5009a03f403591bf1dae3ae40d7918f1c8546fe0e7806705fa48a28c0d1811e3d464e0329192a303013407e806b236a3b1c0888065039e3f7419d80fd053a464c8c8414ba37e46047fa90391e7640746c28ee10222073407981f501260a6c0a58f7ea4c704440e6876b11321e1c92e414ba59205bc07980670132098c1328fb300ae02b408090850296421c3c3844511324a52923c0350066089489b81428ef74a8c25985f70ef6226441484e48f33024c3cc5181a37e46047f08fdd1ac63c7c763833b039e04447af81af1cea498c02a8095053a094412681ef03e6098c10e8fa4a323025404c8251049a07cc13191911f49482e90581cf00c60a74914878b11121fe4923520b82e640128c0c2a723020bf47588ecf1a823b2404980f3067607d490551db80aa04ea8c0d1811a9e3cb475881d324863c0a8dfd2cd237e476c7f08fdd1ac63c7c706829d012a0cec0798267049a1efc44d87cd053a0b1a8edc2fd25823ac28dfd2cd23b64b3404981cf23023f847ee8d631d8e383414e833b00c6044413391bf049946060e7809300ce0a9c8c090111d9e0cec0fa92d182224b1e12891bfa37e1f028c0c2a700ce024c963833b03ea09443e088890f6a4602963c2a7039e3b246b580f3258d4b3e8e387f8a59b3fd481c8f3b203a3614713829b012607d407992cb84ce4b268e6824aa3b73c7c7968deb1e4e019c153809104ce476a3ccc19d0f320942963c7b902e6409a962c5ef258714542cc52238d321d423ccd2230f314b0604982a705fa3b3c6a08ec91baa03cc19d81f504ce473412852bfa39e1ff642d87fca5770a9c03381cf248e4aec8c052bd854e073c19d918106e24aee3da88890ff14ae617e8ed69043200441052b780a2449a042c04f01094ad626484a6a56704340b48148a56300cc1ff52af8136077492b52ad822a00da955c1fb04454aa620c85548f03031c3c0887d10ae17328fad1f504a143be02990eea54f01ac0288088a54b131c35b52a381f612cc06352a18f02031a94fc18323e54a7613187b0a537041c26280e4a4af041c26380e4810b05fc042477f80c6031c031877f11121e2c92b8148a53302548e05297901a1daa936c0c724da1dea94ac76b00f94a4e1d38468a5230a848c0528f820e4a2a946c80f103b226c40e528b813a0ab4072528980c6031c3bd88990ed601e4003822685ab0b5407247a58f0e22643d281ec9023031c3bd877f113222243b5881100ee0024204528780de0abc072528589ae1aea941c43b09c14a0627d86baa4ff01f48f4d1e903d949ee0e7809324f549f617e87b8a4f7044493cc2fd238149de01d80a4a4eb479c3e0527381e612dc929526f895e018c1d3926ea4e3018c937c42f0815499693280c6a4db226441484e2a4d703fc35d526980c610bc207526789fe0392932c77f23ce01e23c2c785018d498e3e088890f164972930c73d0ba1497e39e8370a4bb018c0b7814aa4b7044c0a152598482)) (q (ReplayFast.packedGroup 6 0x1d48c590e8a43b1c342ed874aa07301d43fbc76b065746e48f2424d8fc61f5a063c0c7049a0cac7969011207207d4151833b05f21fda8c0c04f23450cae19591812581482e45188650bf54606126829b065607d48c091bd0f9a482c7818deb01d64be2905c24d018e0be40fa829b065646043e187fb2416458490ac1b11efd482e8b08e26a303092c8c082671bd5477e3db911b02a14606128824b0676099c713432b849a031c17c832b20723cb495d9010a1d7044c0c0813a9f4f05bc874432b8656093406382f921d63c9c6b58f67114206bc7648e7725de40a417c88a11d920a6c8c0822d03e23e9a8c0c2f911423b2407991850ee6492c7d3d1811f4d475638a832ca1d7093414d832b018e0be40fa90eb1b0a3cec7bf88a1035e44e47708e8b0f6646f412582651f66056c8c047f7a2c209448de87f6a1d707d414d82f922721ecc8de825104960cec1328d4f1e063c5487588a11caa3ac497491818226015c09d4ff58e2a0c923c3d1c702a10cae1958f6d1e5a06bc73e90df030a40ca195d2d7049a031c17c87871dc2407479d91390f6e446c8c790e886470c8c36f832a9c1b4754205424d818e0be478f8ff51fba3f8419d82a323023834133824d0f861fec8b05191822205428c0cf1f1fea073c7ee82a306763f8406382f9013246046b1920b1d8e01b47af836b035e1fdc73a91bd00aa044c128824d03de07cc13180371f4a464405a810123bd46067fa8fe1245246023bfc06f0efd482603792588ef703ec3bd518d89824632901c06324fd47ce14c92c8a3bf008c923422780ce089a3a1c7270e85477604b92728ebf01a43af51b3838e46ca2a8c5510aa5474603392bc8493025412451a981ea4a0a8c1c4b3247945e604b9292a2e313049305151854e49ea887c4b923a1437639391dea1b71c9c86d48ad838e4aca454c1032305229e038929a914b071c92e48a1838e490a44fc4b124e1226e048927691330a848ee48918e56480a444c05b0439220e393917091031c9c8a8407980c601e203ac06300e901ee031807a80ef018c03b407d80c601f22bfc7290afd15ee394857a8c631bac31846338dd618ca116c0670459029604880a4849f0254127424b812a092a0cec09303391036034840c881701a42054465812e1192204c069081110460348410881f01a4207423180ce08c211ac067046908be033822e8467019c119415180ca05420a6c0650299053e032814e829301940a44463812e118a233c09708cd0bd637782f485e71bbc17942f78dde0bda296c6ed0a5914c637685308a5f1bb4297452b8dda14aa178c6ef05e1094604a825088d3025c234471b8dd21c6a39fc7270e7d0cf6395833c8b031ca42c0457d8e5215f243fc72921b90d0e395834286831cac1a0433f8e560cfa38fc6e90e3d14a637685288e831c9c3a0424d812a093231ac6eb0c6918b6375862c8c5f1bac317487d8de2443a042c06d01091f9e44887e690d7224443548799142227a3e3c8a10f8d1e76450879c8eb322243ac48439112210a433c89924a11d4e44c87529037226443c48039132206a3f9c8030fe51f8640187e08f47200c3d1486590ce2192426c867109920f6433883c904f219c41347a190ce1e82439c88310e5209644188249033220c40c486d910621b2368c8ad0da12006400888090ef200443b485d90022172419c8011065202e400880a90b7216c43f487590b621d242bc87d10ad211643e88448f5721f43d5475791361d5a403c89b100d1ebe44d87ae8e6322a439848a3914e1cc244fc89f0e61221645287308ebb228c39846d1910a1b4200cc75d00311d663ac80188eaf1d5c00c47538ea600628b0c33b039e0a8c1b5513980ce4a42874c11100ca46a286fc0fd009a468a86ac06f2439433e3779208a1131c1c8b05079813a44e213fc09d04fd11e604f8478816b026405a40b1813202c231dc6f30c75402e03790de847701bc11d424380de090a11fc06f047d08f6037823c848301bc1204261813a09823dfc09d21d114e637a8538883f01c420f416580da0592043c06b010d0236035808c815f026405740ad813202b2059c099016518fe379863e8c7b1bcc31e453f8dea14fa29dc6f50a7514de37a85368a7b1bd429e408980d60222391c6f10e451ed604d90d4834f026c0d341a5813606920d5c09b03551e9e0c092368f170144880477d80de433a3b7c2bf2401052e03584ad01ca0afc80584b5097e1e2a063c14b0f4e3fd479d8f7f242a40e47bf8f3b038a407404987b51b0a06bc74580c70302413a063c11301ee01b40b281e1211245e40fa829b00ce092c8ee87c10f7e1904444889b0ede1df406392a3097a421483e90f720f2491484347b58f6a060c82747b5809a01b48f947a782964b343d387b51c2b385479647b5853a1ed478f8deb1e4e3c0c048826703ea4b8a3dacffb252a024c14e806d067607d43da923f25b609443e087bf1112226c3b787cd25e24bcc07992f525ee4be613382c4a5ef37ec0bd8e34a5eb019c03a803902754bce7318dc504ce4b42978cd590fd306c468f47a782961e9c79690331eda06bc73e8181035e4bac73e47a7a59a052c3d38f271ad6073c7b381af1cee1fa4977c181202d49fe2fc844524fd4bb630f80368fd3044c03681650fd240a60bd90268fd3078481480f30fd207b42fa90268fd3) (q (ReplayFast.packedGroup 6 0x6bc6e287a701ee37540b78e3724c601f42248e349ae338446b881b11c0a37543d38dc502ee38d2702c1b102e238d26b8c09301ee06c468f92d903ea013c0c28d711c0a4c548f94d71841a099414789d691333c0c0ca8f6686571dac8dc92bc82973c7c0a58fdc8373031c96581b91fc23cb48088d711eda39f419590431cfa03c40e28093113239b408890389133040415081f500ce00e4020903b093a02c4131824b11321f048de864123ce48cc87b807d080e40f273ec17502de39f43d38ece865703c40e2832b1cdb3b3c3d3930e86570444195876b00fa111c8234019a236006265cc4c50a0d06e696580c703723c9c6b58cb91cee1e9c76481cd02223d9c0b7902b0f4e3b2407987f700fa11248134cb99e4e32de0d78f668ef7040424f80ae837306e40808e6c8eab015493d42698fd622720dcce6d01ce4c4c0fa92cb018e4c443aa8cb71972353c0dc8e5500aa1e9c758816f25d2497478a8263200506e60fa829906c205d4973876b234a1ef4116824b04a209a4171833f0fd606e444e47559cda4c440739313018e1d540e2877b02ce3f243d38e9b239a039c90190c09d373bb485d8111217a112474d807c9f93059c0d781c501ce4c649018e969d3740243b5477b81ce07d474d87a70ef605bc93b8ebf24c2098c922477b9d364ba489b8fc904c61e9c02a81c501ce033406780670532025405a847b0ef6491475f8fcd11420be4984873b0e924c2c7e74fc9a26e098c97492451f913a6e98c8e9b02ea05ec74b4e9b9d3647360738299088e493c03e4e6da62607d4965931101ee39b46a792ef1caa01548e64e6da6024c440b393130eaa49ec02a80571cd94c660d78e94a6034c4c0fa92cb018e4c4407b93011a9e4bbc72a80550f4e3ac40b792e924ba3c5498ac26325054bbe0fa829902ea4b9c974876b1e2a1ef402b92eea6034c4498980c70eaa4c0400f805500ae47e4736817502de390a736d2e9035e39b2988c1951e054b2e988804d01fa4c547938f67234606149655225a44a479298bc7bb102e103298ac04d01fa0a6498981f5262a3c0c8d18167030a060c72a929d1d62043412581c723254c5603987549d3706bc74d531382963c7a988cf2d21be06147b6930f835e39f2965c1af1ced357e0ca8d5f029549ee971913781ee49826afc1f5009a4b8c3d8c0f724b91d560ca80f7038a052c0338299012a031c96580550f4e49ec06780cd01fa04046a08d9902221d540b391371b3617e48cc81670f4e350425984b50f6236746d0826304ca1d246af838d06b644b410e475580aa03dc0e28067053202543aa87a71a8212cc25a8d9d1b421d24984913702e2366a984c38d06b60d5c97fc2ed027549ee063814b032a4b2c0e2930924f6059c3d38d410222015497187b183ea0a643d8527b82960654965930901ee320493d92ff1abd4c2602a9307830a468a965d30725964c247ca530d8a923502985c4b50f06216c348530982ce07d414c804d03064bbc0e287c1238e06bc9598e42a60f03f47ca513785f20c3489b8d40a597437c7cac1af1a613d5e3e081cd02221e1a0cac14b03ea3e5407981951bf60a6404a92ca832b3e54079814b032a059c7c28e6324c2098c13292451ead4c163e982c8a60303cc0fa91cd853202b413191cc9f0b05e47c841959f2a052c06381951eee4ba47ab805701e60a643d38eb9039a04447c8930104c63e1408093051f1d3e163d38eb9016204440e693051f1e12747c2804120714c1608881cd088a4c0e3fb807ca60307d43d852ff80ae4914057814505164bf62de8738832b3e549748f5700ae03cc0a581f500ce0a6404a80c71cc64b9c3b591a50f7a08b4125825105f2098c19b8195015a219c06780cd02020e347c784b509663e5c3a48f92a5f7444411252f9a31244e297bc4d325e70eac20f52efa5c6092a974c0f3259b0a6413290069f2b052c0fa80951f2a37ec13380ed23e53e567ca918f1ab14a4e8608647214d3e5694980ed1f2a37ea93fc3a308153e5694980fb017a02e4073814b0532031c04c8d591f1e01ac9668f571f2a46dc3db87bb223620043478f97057e132407281df25663ae27cacf950c8e49fa966c1f50532099412587c11eee471c86f81850306398c9668eb8a5c7098c05652d78e1a1d2a966c10f23c94a4e0a581f5012a4a4c6fd826723e54b260ef92c18226059295ec1cd256704448f252a38a021aea94fc2bf2537134c0725293829607d46ac929d24b94a4627b86baa5070874100867ea4ff3e1c22892a6a4f707d493bc29904ca4732939c82909c149c688d91e4a4c307d492ec2992399496688a8632a48700c41125137a2721e3487450039112087c01880ad028602d408091369d8f46e4874414b9ebe031c0a58d63253e3fa40d78e750f4e400c7635009a3722292801c16f00aa03dc921826324c601d403e80411fee40248019251820212740585009888e4022923c3ab07f9491602a8145027602b405a8031020244dc112524381ee05bc04a924300ea001c8f95243853203dc91fc7730fa60b0a803c1f3007e092c93a807482973d7c063929f1ebe026407e90df1fd2059c07b81c5053202540c18ec700ca04448038fa5254e052c8ca5007853209940f987b1a326092a0a5c14b03c6401c25987b0a47b025413281f323e547368e6824aa46f0ec41d786e6a453) (ReplayFast.packedGroup 6 0x46020cbc5bb094502de10b80b7032e35ac0788f66878746241174197816e101c06340b7842e0f0c0788f03042e0f0c07480f11bf6085c1e180f1018e101405b8217078603c40cb81f501763dfc19d82510f82471c8df8eb902263ddc0c091da816f085c1e180c7016e03c4202c3931eed02de10b83c301ea03c40cb81f5016e02ec0338f7f1cc63e3c19d810f007a09443e091e723d61d641d0807b236e108420286411f0e1d4e262841e8787085c0cb80c70786353c3a9903b1e751d4e7f08deb01d63c0a1e1c217032e031c1e18753196e400c81e8c8099c3143429b4cb78ea6400c0738085017602e47d281f51dae04447e647538ea64b62640ce1f01d63dda3a9cd3101320ac4073804d0726437c044818b1baa13c47bb80f920d50f0e65b8197042e039c0638fcf0786347c81e8e1e8787031c0cb8217196e0f0c6be80bb01ce3f3c04287528787039c1e1828900aa40f46408d5901f236643bd8738996f065c10b80bb018e07d496c8cb7067609443e091c7237e33846988f1f25a91d4e0fa875303ea36146a0833b237e484c12847539c3e47f4131824b0f82413c3a98ed69a6334c40d78d5899c33ae40d78e42996f3a2c0d78f7e842f031c10b8cb70726405a65bc217202e085c0cb8cb71e4e4a5480e82a71e4e073c93e8ec91ece06bc73b805521d532de10b80c71ad6101e80b8f27207a32dc73b4217832e031c67082172076101c7a54faf8966219a7a5c39325c1101e15084070ed607d43de824b04c60e4c7bb92d31e7f03fc8dd4dd580da077c0724407a4960e4c90f8fae842f33840cb80c71baa3cec10b84071e963cfc3b54f4b9bd63c5601d8074880f33846ea80c7032e085c79d8deb054207d4203927d04963ac41358f151e663c0c0db8e2d1ca93cfe15081f5234a1ef489c836304a1085e07f82a103ea487c78a90072496098c3b680b3015a1ebc403847b00aa016472a8f3f042e3d2a7d9c3950e71085e01f86290882085c09a83d69c4f1c342ed874e9bab33840cb80c71baa03fc7138eed054207d419d840704a13e5622280771d7f1dd441984e69c5b016c8754e2b83c205926eaceed1ba9101e150809500ce1f048de91e723d648cc03a807d236e12b4020803b0842101c3208e2b25e638b26eac0c7032e33846ea8ebf1f2a389e90a8e269f2b0a840fa833b25b6094496c87c123ce01d401d8e1f03024bd275fc2a11d7e3dfc0d78fb31d153afe15081f5012a019c19d82510f8246f490f91e723d648cc925807500fa46dc25680410842101c3208fbd25e63efa6eacf95054207d47fd8ee1067609443e091e71d72492c0d88ebf243e37527fdc2a10f720bf47bf81af1d1606c47138fb3a376098c14390071f6533860cb80c719c23fec81d50478d5e1d2a821c1b71bd540f60819008a0770e4c7994ffb9ff6040c07f92f09ff73fec801c3931af93fee8018ffaa067060c8fc801f2345400e80192dea023184c31c5003814240427fdd0031ff6021496c502b8d3219f27fdc1df05620a840fa80671e3e3ddc0e28ffaa007400c70f9011a5b240260279306a0070e4c80182a103ea0f0c131824b0f82471c9598ed6a00707140e68eb89ff701ac04a809923fa039413184ad23ed33860638ce1020603fc9788d4e99c3065c0638ce11e76353c7818fe11bd63fec75881b7010a39527fdcfe11bd63c0c7fd81b71ca93fee17e8fe11bd63c0c0e48ffb1e2a4adc0c28f329ff70a840fa826b04961f047fbd1c7029d3f8678182a103ea47f4131824b0f82471c7f08eb11e3e3cca7f0c06705fa22b472a8fa51e6533860cb8fcf19c13f760c192b69f9f028415081f503624b646ac8f7f067609443e091c7237e021475c4fcda3264a741254f1f80d6060c4544ce1818e065c15081f5012a019c78f8eed19c2361468f833b013209443e091bd238e48cc8df84ad1a8201b407281e11b3a12cc2608d991ceb1ac46d04ce1854207d473a8ce11c4d39d677682a103ea025403391fd04c6092c8de92331cea3dfc0d78e8b209e3e960358fa49ceb01ac04c84ad01ca07d415091fd04c6092c3e091eb238e01340578e7509ee022273ad1bf1f9a078473a808509663a640d78f929f9b01ac75c81af1c8644e495c8fa5830a22a27cac1cf039a3b8278fc0c7056619f2776c1cf038a3dfa73ad0851f1e46fc0d78eed010a3a52670d2d9067602141288dd50f821d4e8e391be878747f40568d5900aa3e52127c2a523b108560718506832f4884063814b1ac63c7c7ee8f5f01e203fc0318093035e487c73a8fa500aa07cc01f80ad015e01d4131876b0eda1ef43d7824f042a066c0cb87530512338439c85bd0b6e128455d83c31fed052e78f8ffb018e3c7c7af814b1fd10dde1bb80e49f930ac40f192569edb078c3aa4f2d8a1a458a767c5f909c13a6e1d184089cfb1a6c072414b80d622a40c281af1ce9031e063814b2065385602f83f88edf077c036876e9c0b190420f414b818e052c80b4d71845e005c2054d5f853619143474755857e442a0dcc6130cfd06563c682328297031c799814b036206520a5c0c71e66031c70f81950296031c0dc8d7d0eaa22660bd906c8eab071496980f70eaa0404835920320d91ec686184c1217d06e607e8d5e818f06e470a81b9018e052c44c8d711e4e37ac0fa82670f6135c67028d709cdb0b7419e4e058362)))) (q (q (ReplayFast.packedGroup 6 0x93637e82e305e60934181531d933e15744d7531b92c215744b35053813a026c79a90190676414a98cc35f05a60e7a98ad0870a514c4e39b839ea623026404d8f351c4606c47bc530f8d321ada986c8970e35393e72781b71bc94c2e0d781b11b7d4c260da8dfc9ee738640d88f72a60f3cd40da8e22a6030ad4101823ca5eb11043148aa4a5e74904978d18b02914bbe15792e8a5db2afc55683c7153d0826104820b0dcd4bae04a82990f054ba60fd823ca5c312dc1d38411251a11a296fc4bb074e192420852db8c92103a96cc0970972219a96ac2a703ae4762969c173029d4b2e2f985cea58f076c1a681a4a5730ab413d92b383fa098294ec7110c361972455c8ab11154396872871aa4ef01b493b529588fe11f46e05293a43243423e0c7c1081149ee6e481731b5d49de0388556a4eb12c42178d319a62103a931c05b0281498643288a2a4bb027415b80e4a48b10fc910c5270add485608681111b6146560329194a42749d4913520784ce47de0fa9226a3eb017c01b51f385a20d7c0548290a3b712fc321840aa39b038c068823d00420222887c4cb221d47160e391c5029d21862d385fb10be218441b888f0a6214ac21386c10e3102c607f80b0a37f0dcc1728350a3270d9486890d9229d463e307862ea31316e429b4145822a069209fc145003e04fa89bc50f0a6d443e1d9841e88030bd4366863287ef0fdc0118400a217040405850eb80b2125c861c3ad07f11c8639086db0c7542fe16d87e105e1421e41e88a2a10b17142cf85fca09f16d42878538a08720dc434862d0d9614a281dc50f0a7940a63798738a03b1a2439f501787de14f2803c5672291401638a8558a0071c541934ffb87d23f86286853a9f9f1b8431d863900be0ebc1fc4fcd8b723efe28685389f7b0f9c8084fa588e6052a7cbc7ef227a48327c9c6f50e713e3e38a815b064d3e1e12d91249f0b184c33c4f7f86c20d4a7bbc5b708e6164a7b3c71502b6154a7afc6131e970fa431c4f3b8c2e00da2bfc5c50afd3c9e41e8895229120e642588390a553c7e37c91489e07223c29586c122913bb61df862c9dc3185c30a80369daf14542ca4ec98bb63b2216ac2cd05a93b2634c92d69d730d7439c4d9d8b423672758c6a701c93a7609a81be9d331c347214e8b84b619ea741c6130c7539de44e82dd0fd60d0a73ac25b06a1398e1bc8e429cab0b4c35b4e438d321d32708c2dd068537ee90c91489bd7212c44791489b43131c28280e49b3b142c2c04d99856e0d349034d9180ce20548eb918523b2003c1174d85812e12ec4334d7d803e08726b5c5b70b31358e02c80ae9ab3016c1114d4f874e10d46a0c40b1a634a5c03c4d1f80ca443c88e8150996f1bcc1114c81808203cc22080789153186433c4899853a1e0c3f4c7fd06d51f0e0768481008a02923e0d29700ed1e6602680ae8bc700940d345cb8bc614542c9440583b2046c0d243718b1a1ed2165c70d0e99085e0e982fd0291052e28a85b30ba6164a087c19102c9031e0778045090a029205bc0c7016e043c0a58d6b20523d9a0a5cf271ece059c03588a91c21043e05b80c70296043c10b80f101d237ec7bb8f0302ce0dc416592eb1d710b2e96382ca86e33e1473142cb87263dfa10bc10f016e059c06382171a9e3c0c03580eb115237aa10bc10f016e031c10b82cb1afa043c0738cb7016d0b2e81e81e91ab1085e6408d30821f02dc10b810f1e0605ec7a4410f842e052c05b80c7021e101406380b70296085c16583710b9605ec84382cb0b9605ec77681f500ce101c35887b08b973bb40fa80671efe3e4c20384c10f310dc677680c7016e052c10b82cb021e172c0f083708f4f188497645cb854207d40b385cb0226059417c85490f4e05ec843833b04a21f048f5929304691e9e77681f500ce3dfc7c38407097e1e663588f96880b1e9c20242cb8596043c3cc87a78f4e22647bb479985961016202816f07263b5a165c10f1dda1fa43cc81e10f8607d40338407059605ec85d84b3217d1e66776837186e21e6468f46538c9a194c3734d1f83ea0a8419d82510f82471c68f8eb88fd3059c2e5811302ca0be495d87c39efe05ec84345cb8b961e660bd816f1ddd172e75c81731f210dc67bf816f1dc1043e15081f500ce043a165cf8f09663e4a087c5cb1a82059c1c98eed1ac60dc419d8407059609440f087c30ff60db408786b10fd1172e74181751eed0dc66a081671dda358c19d8407059609440f087c30ff60db41b8810f821e05d43cc85cb1f250dc61b88e949ac73a2c0ba8f7e859701b419d840704a212b43e187fb22c20be40b2802b003e4b6c07f80e5059602b26a0cd411d7205d47214d4182d605bc7314d1f82220bf40a847e99d163a7474c81cf0982101a1b8c4b31d31085e0a580b7018e085c6a78d591a6235f46a78d631a3e0a840e281f500ce059c19d8407258e09446a087c10f8647ac3fd87e903ea0a84089837100da12b4083809901ca07846ce84c11ce90dc606f82b302ca368417c82350d160dc268fcd7d1b32347c6b1c3931b09347e0e281f500ce101c25984b11b3a3644963930c842f031c10b80b6996f059c8c04217996e059c10b4cb7996e3c0c72a81691d623ccc78f9042996f463c96c4c8182ce01ac45492d8829702dc0a58d63200a3d7a203c09505460cec8fa42178206) (ReplayFast.packedGroup 6 0xb8c4d986850e6221e43f9888d0666434449a931d0336352c448836104d226b249ac09f013624d428a89ad21ba166a199c24d06c6235c49786e90b561cac4d98685113a435c39887f305c61bf406a80d3013e0274199833f033627241c6850d0e1a154c3a4867c939324f42f880d701a6027c04e8e990bde26dc88387410d121a02199c93d06c20ccc0cd8e991c4d0cce1b1892f0b5626cc1b0893d0be2093406b80d3013e027413485ef220e19fa134c8d705c61a141348623049a035404c801d005a026c386874d0d52090c11083329367027c04e81b90be2035c069809b134e24f442789b30bde27240cd85c51e6d24be2d588d70dd21cac1b1809f013a157477e8f090dfa4524446888b10f2435c342884f0cfa272449786890e813c262ae809901364c7c9838eaa9e071a5c35a4efd813e02740dc4e4d9cb639340d88dbc9df307ac77d4e29a44a07b21b1c36312e6235a254c4a9094e13d41fe4927813e02744934e0185e637c63f088972291249e34181b9124d37962d885a51321378604c801d013a00b411182929bbb21b43ee49d585b604b417948f985b60bca1b1c36311cd23be38892a8919722f449e88cb025a2502471c46123390d8e04c809d01360d8c4718df120a624f42de88f911de066c0518dde92db1ba41b290da925f25b41b289c891c7093443e8913005a098c04f8099003a02744978393037219f4110869711c60cec4ea890d920e199448649d59c5209ac7dd48e384c600b400e822101aa08ec04c809b11c60cce4ea826b06663c424eacdd11bba0bf46f2492f86c61cdc06a80d3125e0e6a3edc7db219d273644687d9219d0d8e77c8099013a026c1ca89cd06c6275404c809b04d609946f04363871e066c77e83631be127361c7839504c60074016821d139a066c7008efd06c70cec1b14efda0a624f447c48dd91ba08444834e59813e026427d84a69c93027c04d85d50b2d37c604e8e491be206c40da8e589be3392404c809d1b7206bc6f84e018132027470081b11ea53be604f809d25b93aae2d386e90aba228c3ae883d1e0524e604f809d0d0a24e24dac50b0a5524f604f809b0b6a26d2463c14b12c522f649e88bd026a231a49ec12f025a24f272ec52b1c970bcc659c7e1107d27566ef82711e41273604c809d0136376c78582671e1926d6287859893070074016821c92e7260c72e44838132027414943339e120bf4755424d81a600ac0b2824d09060ccc489448381aa034c473824d13aa32cc1c689350e1a1c944b989b505c616940cd833f0fe2213424186c10e0615f44e685c10d3e1d2a241c8e713aa0934069872512e60b8c06a8cb3071a24d424189b4996700ac06981651966026404d8f731e6132ce0c0836293ab239c069802b02ca09341b08e4b12e60d9474c89d484d31cac04e809b068632cc1344e5d86be026400e809d005a448c727ccb70525392e1998724922f2214436862c849b239c126884f11c60d9448b4e498132027404d8ddf1df206dc7254e27936e0d944b14d4f896e353a6fac6110dcd265e00e802d0445260e39b8099013a48ba49cc1b9132d24d604f809b0a2a17942cd47638e5621e2126c0d501a609343b1892f871a213e04f809d20551d8e01580d302ca0d8c39b93288907051c3b1424d81a63ccc473814701aa120c7df824d12c60b8c4278361071a248c98e87678dfa1d9a427cf3312c63efc1b18365136e389c98e892f0132027419d8e13036a39e21b1c09906c64c2c72e81b51be90d8e04c809b1269093606984831f7e239c06a824d0c0a248c2e0838d06c6066c49780990136066c42789ad06ca24d67278efc909f066c2d2850b0ac215f442787f31122483c4c6436392c2066c4978561241e2562126c4831f7e239c126931b033624ba126c0d300563efc0b28167028e026404d89390306066c4978935134625142b081351b62349c1268e49007603a403b836323d124d60cd86fd1f7e24d447a494b8fc24c32497c099013624bc72b49358aba3c9c49a49398336026404d8efb1bc606dc7264767860645243b388968ec7066c19f87630fdd24d62cf80990136142c2ae852b125f3c140db8dec8907034c0158f3311ce05940a380d5024e06042418361071a248c4c190530a1a14dc98886e90e5624d44b3892f0b4a066c2b382dd067e25643f983e507d21cc44ae868312d924d6374872b05c609344a285a50336159c19f89350fe60f941f4873112721a0c4a55053805600740a14d4b8dd21cac2cf819b04d20cfa4c1c12712c609344a049238bb61812241c02b01a605940c081271e661ba4473872b028e0074995848312c60b8c1af8923028625042868537049a0d9482982f3136e1f8471389af0b56159c39889830d0e1a141f283e91869120e6a588e70336120c0939326890700ac069816502fe0604473816709054c7e04f809d0d0a4c7a6a5c8e70b4a066c069802b02ca060447382e3265605fc09386e90e56059c00e835f0286143429b84832226026c04e8f230132378c00e802d1236028c13589391e1e0fbc11244838136414c2418d4b08923ce2995c02b01a60594994c18107314c9e374872b125e1694992c2dd222543762e0836521b94c8e2e2857c9e67027c04d92c28907027c04c809d01363bec7998de31e46352c24180eb04de4c8601d80772456226a98fc1b912d9)) (q (ReplayFast.packedGroup 6 0x1084014801b0ba63f341fc8d29093a178c68c41f980d634d20fbc1f903ee1b42430c81323ae446c8ec800d23c9198643085f111b201c403586611b29218643e88608cc321f433088618ace243a330c8d92622108443e80dd019601bc0358da31b4e35949868507084e191c23d8d8d091e366c33089cb10c24cec1f789a8a61b2364986533d8c2218ea99dc6690cd6270a99ac6e10db61552998c60f0c594c76153927ca16f1c448ce48d9a66a4c440389331216e11247c580f10882112421080dd019601c40368ee9212642ac0b7850708f61274718803b00ea1db43bb889b004a006c0a1826300e2006c01383ef044a23647e150b7884221f406e80d9019601c401290af216e3414283931d0ace156c21f89ab212e4ac42998535091e17bc6b5933992ce0692998c429086a10cc8508433086a3e742198421266210d406e80cb26224314283849d1c7603a424790c1096e025c24d8d0d00de40340368ef500c205bc98f9327211d4cd699a9337886a10cc752530b8fb20bda330c3a7096e037406c86410cc217bc2bb930b08214cd60388e919d26112474853338b7a3efa998c071265f4cbc224843320cd4cbe832843520e94b8e012801b02853c0697182c49bd337a478081b51bf137a60db81af1bd14cb68dc81489c8b05bc722532b80e201b475b816b1cc1405e28685bd202d3dce3888f72a6531be439f46638e221864331531b88e619e2988d31b088e1114988931ca64f0e3c39c531f85fa0a9c8e2531d80e242ca98dd31100e201ac98d85f91aad4c6e988806b00e23652988c42f085a10ac986c06b1b5119863858660a6174a342315307874e118a96ec1cd232d178e06c85e2a5631c348ce52a9911a35263ec82f09a4f345c6948d199a2606c46934d179a2e34640da8d489a2f06dc0d78d169a83005c0038d40a4c3010403b925f87a2201c3b6522f8b3e1d0a912c76b101a10228efc07100da15528dfcddd05e1464606e80d900e201b48c885eea33b01c4036850d0aa9464628a8554a2c7458c036806b1a7736040b88d3aa2cf05a469d516380d63552720d16302de05d472051639cb605ac75a5119a3be08d286ec10d23291986038806f0d3e1982861c6990d69414e1ad839a9dab01c4036806b1daa35ec0b78f749f77089c00b84109ee701c40378f538c22197a79bc06f00da0dfc1914f318b1211e2727c7351c9d3cbe3b88813085e3c9e204800900ed3c8e33a86770cb53c868c5814e8ebf1d7c1174f1786ba0d4a788c3a3084a1022787c1f11e1b0aa41174f0b809a03f40434f09a232107a77cc4d3083d3ab63558e5d8c32196a72cc4971c930eb423c4e278e1e1d322c6c58d22d137963b2823a9ba315e40ce4d4b83ae0aac92f4b7d839a46424e4c58f21f926e61508234936f074c0a849b381fa02224d6c24b0f8a269e400868e93470fd402d863c933f19c4373499386b646fa481c903025a04d45194903942204bc5be48d99206084446c499180de08f401680e4931f2234434862c92cf0d6c39c49638d3e1c2c3a5483f8d0e122241dc50d0a5b1c5437344018792100429686cb0d9e18cc6ee82f2880320ec41f886d0fc210024b0c7150aa5257636086c31cb92566387837f0e9d251637c87188a471b2c29186329273184431c4935904e21ba473c63b0c72017c86148dd8c26095433d48d78d0e028c44288250919232e38a854e918f167c2e2857a91830f741f68036916f007c95847db80b202d23d1c6ef0fb512a630884618832197a1e1c97300310d8e1e1807880330064473426f8dd2159c2d58dfa84d31c2c8b34133814609da00cc0190266244a123c02d047504ce1b18724825749842fe401986c6093404f88d704d209bc4b384a9118e25842d7931f116e1ba43958099011e027404d819b0e6222743d188471b3a1da44ae80a308c2377c6e881bf037a091c099812b003222b23b4c5bb1cb112a649e89630336027c04c801d013a026c7918de304d64a0c787426f849a0d8c46b8269095224f413789af0b721da43438e5912711da649e89410b721da472c8de48ed31ba439587310fc24834093818b119509be37480d501320274016809b0b4a066c171872b1e46378c756826f0e621fcc19f82fd04763c6a254c8d704d21ba4395809f013a12a44d185af037226e434287310fc223044a244a991ae0d8c46e809f0132027404d8769037212a44d3898f0d0a028c2d88de30336267c724859721ba26b23b4c8d706c623742d784a905c61bf4374872b013e026404e809b0cfa19fc34486e10c1a16643b486870146378c34c889d0336389c4db90d70e8112a604f809d03720264017801d0951237646b8269126a16ec2d9859d05c61bf439586e906c6027c04c801d013a00b40dc867f0c1a08843b480a311ba380a3b4c939131e1da42858990926b167417186fd0dd21cac04f809d134624d42db89af0a1606e433f89b90c1a1a143b4493586c6264c05189a3013e0264017801d013a06e44dc83ff079a386a497c83d0a51230610890ce86671a1c49c426991ae1ba43958363049a16ac4978269263e2584398893d0f46258c0cd850d066624d404d8ef9118124d62868099013a026c6f68f290146099c135895d1e5e3c5c8b1878b031d0cce2d5856b0ace23044ac916312ba028c0df8127031509a649785ab0be2235c374872b06c6) (q (ReplayFast.packedGroup 6 0xa2c1418721004e032c00d80af015a0e3c90f827d088e10ec0388cb51a3a125c4ce8fc7204a025c6484d1d888e10ec0389096996b01c425984af133a125c2c79094933b01c4854438f838e009406c81a5088e05d4078807113420e3c65a899d095e42a21c7c0cb003602bc06c8025034e16dc0388497071e1ce265ac095012e407c1a6927d20f92686038802505360a9c1509037258e403a4cec1c702ea03c401e806123610d160d780711e8d0a2e1418721004e01c439b899d0c0e0d140d7828b088e26847a34c91854246ca145c0711c5e0a2c7a249a18ba6178a4cec2831342009c4ce8071035e3d124d0c07105160d14717899da62223f21a2c1b7004d0a2e06c80cb004a006c69180ac85070364038806d004a0a0c0e381c503923abc76f83450506071c3908027051601b4038842101ba032c2838eeb08823b9424e81b71ba50a0e39080270842037406c80cb00e200944ce85070506268464887390b6e069c6f44c9180e206dc64849a181ba032c210850700e2127424f873919f21104682428385061c84013817501e200f4038806d00ea1dac8dc81b71ba60434452428381ba032c210899d0a0e1c84013849d09260a0a4cec99d0e42009c0ba80f1007a1ea48f38074933b17c4390802702ea25de07881ec851703640128071004e1c841458de9034e16cc0db807119221ce2145c1af01b2032c012801b015e16ec24e849305060a2c0a5c14b034d0a2e0388cb50e710a0e065801b015a06bc0ba80f1007a0364038806f00da0184012828305160d740d28f431e263c9479e8f1d1d5e0e94925810d12ee1db2390c721004d25de04a81f50ead1c86038806b1b2a1c842ad806b00e201b469f816d024e036401281891aae23346a68d370aad1c860358071024e0364012872112ee069c6a6497780d601c409387211342347463f80cb003602bc0568ddd266626740cd8eb912ed3776038806b093e12846c984371b11355e0358071035e355a4d0c06b00e2178c0da8d4c8e4301c4036904f0aae174c43e89a10ace26aa1a2c345034900a6014801b0b721c826d6c5bd0a7d367e17c814e9b370bf44504d798e2215626bac271014935ce40e84649adb21742e64d658fc20bda6aecd5d1af610fc82c4d5d886610946bc4027804e351e2e0927693771c6c494d15905e5233e43391950ed6001403a41f9886210f46c440db80e201ac06d912103f210ac6d248899112424c2249096911310fc22090b28cc310a421a843321410e3e680843b19f1036e21980da83f301c403591211b51036e21784352189009e21081f90cc2036c494842f085210cc467838f0c16108421784290866233c4dd84350e7201bc036802711123f5c7ce900d1dea00fc078816f00ea1dac8d286b1219a192478748cf919e427c300909a937b07d4113438f81b624a421989bd086a01c4037806d265e3e748068ef5209a03c40b781c7053649f41c7908e9397377431a49bd884210a42198739137726f467d492981b601c44e581f90cc2036c494807100de01b430089bb20ca3ba47ff8f8b1a0603c40b781c721661ce46a39041053649f41c790809a8f01c401388891f8600fc038806f1ffe01d43b591a50d6242d43228f0e9a670a848db4889850a22224ddc06d00d626ec0c78ed5117126ee06d84490cc207e4494860100e23e34682873913760e3c84149bb80da01c477581c702de03c4037931d200124a62108071216210fc2229095215a26ec30240db8cc207e4210807100d6036c6998d951b2610dc4948d889a6701ac2108d331b46108c4948d8c9a6701ac210842b084a24a46c549bf9156485a494c60b119f00a400d85350e4316ec1fc40db8cc249dc038806f00da01ac06d8d7b1ac236040c791630862176c39288d311a21be490b85611116231486b90b70e7e192446740db8cc207e493b842100e201ac014801b137e036c4948431087a36246b783fb0e423472691c35d03491c86035807118fe43ec6ab872101b201c4035802711120d740a281b11a991c8631d8721121e18443348908925324a40358d6f1a4524a6037806b1ace036c038806b1aa2365c048806d00d601846a38d5d02e2071c0758d330d6236b415484bf0c9224a2699c06b1aba03ac0368d4702e203640128d750ba6069c8768d329aa301c40358d2f9b2e10946c74929a32a218400a841081b701c40358d9501b636342138da881b701ac2108d6f1a4200a400d83fb1b5218046b9806b1ab6036406d835d028a354206dc06b0c0235cc6ad8c831a5e01bc0358d6500e2365432380db004e24a41338d6d04c20d1c6a8c1b11aa124a67b989289ae701ac64187389adf032c00d80ae9aa714348c44d378ba6069a699c06f00da01ac2188d471ace35746cf8d530536071c04b84b7232d34be038806b21f60e546ba8d6f086235ca696c171038e07b24dfc4fb0cc126f6014801b0dea1bcc1fe49bb8052006c24d853507f126d62d089b4928737c49064661937e198443e89bd216e26ec3348942937f4b8c0fc49658b7a33824a1c66110fa26f4958919d128626fc38a921712ca346644687d911f1272e4e58445088e42ca4e5d0ab089242ba4d4ce531cc206c46e141f983f201ac0388e911a5d07e699b887d00d634dc33081f911b301b4035818883f301ac0fc842b084a34cc69688d9119a15b44de48d980d6) (ReplayFast.packedGroup 6 0x1d3a9a4d12506a2076c0d35115a22a18ba954c2db25514d1e16986baa68b1c443735343a41a0bcc16d8ba2a68319a456c5275a4ea4522956c09f0a6e14e41d692aca67f0d7c8cb4b978dd21bac5cb4989804e262299dc19b1c214cde0828088a65f049c179532b89f20392992c4fb0c054c460ad8556a61b1cac3779324a2b348348ac9216a6130eec1d68638a433082c0fe863a9bd71be42ae8deb2431458e8b188b0a5cf146401b514d91f245343a052db83b2046c0d352d5a292425644687d9106e42522ffc8650bfd44ae393912aa5a3223438d52cb911a1c7a958c387064d49d6985888ca433142c4635213806e0bb4903c5190dcd480e28c8161200947ee2e289bea3ef1a2435951d381f649b238ec12f0e3947160118222a36f133c35b51978de21ce2898d1310e3d452e708914b219d464e45591489a333464868518385b604d449490d0a2e3086c31e5163911e485a8aed13d05e544ae43c888d242d448603291c4a1b71c9c43c90cb911a2512499c027126542de2ad855d184142c644687189cb73a1472d85f71d1142b62988cb305ed342e08a8142998f342c2f985f9198d425e1b0839a9d47399474f85f71d45425629590818d9e0bca73bc72b1ced41fe39386f91bf541f690c871ea0b31be437e8b509a1733142fb8d0aa09b156c2ae8b68a07f15742af8a1491af16c446b50378e02464a087c1e1021d101e0e78406a04303d49014e2f81ea38ba390c6650e413cbe07a8f2ea03f03ec164500f80ce4b526bac4b32595347e07a92749113075468f434589ae0d123aac0990ea9010e0218d748cc319844444dd183a2374241dc6f51075403625f92da8aff167c2bf4249854609227ffc0f923053ff607b91d29faf12ec2344fc7896e45e27e0c1d722e13e2e37490da9aa312bc6a84d4383ba350a7c4c1dd01b5347607f8d1c8bc73f342f14f83820202ba456c0651159226e074889a9efb0d6c895458d83ba1632493c687124d26ce02689b286e307741b8477b80aa1dea3dfc2b50f7d3dd6324875e9ee7024c04a8e109ed713547b2c2b901c93d8e39388849ebb1b7c1a84f45842209da7a1c1fb04753cf62e986029e4b0dfc7134f1d855e0902789c031003e088a408c811000600443e04f0d83f608fa6a0c011081108c66a082309e0b05bc98e4f01a31601da774c05123f53b9e1d1840c9dcb0994968475f9a821d7a76fc4d503c61d242f749b983ea26e276ac5e51dad3ade02d814299f333e49848f049d5f041c3044345885e0d12748c7130c22196a729c3cd07922a722c6c1230b191d5603580fd0ea938be22285f909cd37e63c6814e8f3303f43cc4df1809e044c0bf813c844307f41104ddd8a1e16520a2c1dd0289374e2d2915c9adf1b9c91b8d578c3a00da6a8c3a508fa118a6a6c38d06b60d5a025c04b087218a41e84d43899a163c2f74d3f823647e269ec61f08e219e269bc0230275348e388865a9a43096c1464797855e08f20cec7970339347613e8d1780b202b268ac437090a011407784b107463c4440791d7100e20b41e7855f09c1263e8eb8408919b1a0c31647218df6183c4c7871a8507183c332871b111a21a4443872d0c5900a63248f0c804f01b4013828300521c8421984351de91c86036806b1a8a10ac2128d431a7a1c8468a806d00d606dc69c48c98b7a14f245ac5a10a1614a23abc73f21b245220fbc1271f99036e2c781a680c3087431e402981b6009c014816b050610a401e8433021a049c037806d00d601840c488b51a8e23347e685db0ba6231446988c90dda142c39385a10a5220d4423857b0afa12dc1d381cd23ca1e243c88757102e104437f81f7035e3d8a67cc1b7035e37b2466c283086a10cc86540db81b600a4013816b024e01b4035887d0312234206dc0db00d6009c093806d005205ac0c488cc81b7036c14180290866009c21a842f0e3e225443286610e4238ec0db8cb58b5617fa06dc0db0505178e03680710aae037406c904f256217ba014c28301b6009c014828302da049c038806d00d606242ab8d170ba632d439085e319f1345e466887d0ace234267cc06b1a2d32d62188d50805332d403580271ab60a0c0148da9084e363439081b71a4100a60358027024e01b40c482830842368c21193111b1a2334014860a996b01ac01381691ab532460e389a1821a47924cec1d523c91fa62838fcd07f11c86065801b093a02ba1a2c345087611048574345a122111c84b428b888233e2141c721004e01c41418f75068a3dac3f48d6f00e20a2c7c647e980e201b475b810d00de3d74093932b01b200946f481a5066e0e4c7be81d3054e0bf410b87e90f1d0d16013807100da0a0c75b810d00de3d7409387212656036401292e705361dac3de91b9042e3df41a28df91bd24b1c0d28f65066e481a1a2c0270e420a0c0388127265601bc7ae92e70ee61f4c14d80f30196006c780428b888e11047c4849d1f050a0e1418721004e05d407880d9019601c4037806d004a006c0db81af05163ff47738e2f1e8a071c05681a504c60cdc1a2921f04fa3f04810924b03e20a849094345804a03640d2833700da01c4773806f1ffa40fc4d092e724fa1dac83f87bd258e47dc810428b8e4201c403684471dd61c84223807100de40040138721088e0d140db8071051638ca1c7c5b7094d0a2e06c8025034e))))) (q (q (q (ReplayFast.packedGroup 6 0x428aa30c66915c1517ea14852d8a2a14b2a2ed2c50b2d516e15682b30cf55166309933d0d2e4ae433d5457855a09829f5c0cd27d550b6309863b285a515602f8638a8a74f5c2ae856115454fc637181ff27e1436e0ec811b02c935f60188d7c9c8b0eb401b4d458dd2436a69acd451cca391469a46918d2220043ff5451a3ca00344334f3585a60a5275dc2bf071935166ad8d4502ea3aea6adc16902d6356a5d2cf35035e3de21dcc3b908f129065208567174946468c89276a89f056c8af9003289b0aec11e544b89a2107aa24c6131f0a19fc0fe942ea88f109c6ca4ba98ea63be435c4ba5974a2e9c2ae8ba8a8571aeca1586b4a88b2aa4561855b15a9510e5548ad509b62adaa20c71328521b9aa1fcb9d215a317aa1ec03d00ed50ee3438278a8730ca408f86e6a86f078c2ab543586121552a19c42d088e35eaa18c715240d50be33f869d04c12c4e58a855d162550b6309867f246a18ea6fdc6e9179e37eaa14c2e72851494602c925096332c6459b855b165d50ae2648506a8530ba401b5427898e141a474c02711d14fb615e823ca7a34f4450f856b18154f462b2855d1441436637c90d88eaf1be43ab4a23a7a2288c9f68c52a84b2304a0cc7150a320ba437354178b820dda62ad419282e3152a11cedf0bde07848ea542182ae0622a0fc15903c9457e38a915ea83b2fbc8678b82a837056c1914e778dde39da5e4cbc9178150666138c5f0ab631baa0bc5610aba307a408c069102122c60b190048fcf1f9c4585415822e04643735413939a485a203c1f5080d458e2ee81630ab10dde8b1932886eb0dd41bb5411a82215842b289f6a8232c4c2b689faa81f1c4432e49cb93960bc2a06c5551c56153aa05c45b2696468a9e0c21127813016389865c92c70f3460245db8bb6258aa04c21114a930161e48c04a80f177c3a8540589ea182a276c4fd09da0392519c56b1465500e16d8539024e444a361c6c30c5d500638886e71aaf186c6ab53ff8aca279a9fec3df0a794fd6367857c90d71a1443547ad90661eb27bfc88d1116212486b8f7f0af94ee644590d722b60d849dc51938df2464a435c6eb04221d74435913d05ee0bc409386cd27ea14f297dc05f25f54fee20c84548d3f1a7c4b186b51f921aca9fcc66515a532ce659852ea7cf4f9c3eb53f784222982921c05b24854fd61df8632a65748cc40e8d5089d713ac995529b80e24a6a9f9c05502814fc631c93ef80be087286cd14921b21d029f6c56918214fae0708506877b145c20983bca0ff1ba483f53e98a2e1b9a9f3c8470af91c8e460863886630cc4391516d80be45b41fc53e58c224f6a230c71108c14f8e15e823aa7c30b6c889538d8aca4e329efc6110c794f761978f8ea7b71064691538f8b821d3a614d38f185144ce8999148a7b3056c8ea4c47804200d41fc4c29988e16a42cf8c28988f30ac2d18c469beb1bcc6fa53238a164c8a9ebcac10cd22a7a9eac245014209da9e8d3d114454f4e2ae85610aca28829e8c55f0ac6307262acc550ace304a826cc550ad628e25e4cbc90ab62ea25b1cb6316d22e4c2ad8b8096c74f44826856716c54f465b2856116f529065dd8561174d288e5208a230ab628da9e7d3cb06a12f3e37c86fd0df62f3a83ec6e920f94f361a98355013a4f2e17582ed006d444e3779112a6af4d5c9e353c986a219cc37353c786f21d3a9e2c6f91c014cbe28486cf265e14f29e1c20d23c104ae0f5812aa2bb457435e86c91c014f0690b91bfa1ce22343668d488d871b0c8df53bf8d0a1c829dec68527394eee1088a58a7730cd41cc539d84224e729dbc7130c3a1b9a5c2c5ab0b4a2e128aec6e922b94a4e374929317994ed637a85bd12cd4ece3748dfaa763136c2fd53af8422295a9d6c6e306a14eae172883aa75301741fd534d824e23e28aed34d0eba1b0c8ae4c438df21bec62153a78c2e086431d4d6f8e2635ba9d2c5ab0b6230f29d1cc6b0b5231029d0c5ab0b622dc29cfc5b50a1e017c02d853c9097171442588b10afe3dfe8ad81931efd4e7637790bea737084455f53998b4a16ac6235397a2662512497c68510f121be497886ea72b216c40a539380be0ff29c8c3cd20854e3e2d085ad0b4e30ca9c6c13125a94e2e2ae8bc6a6df16bc9b7536d8b5e4db29c4c12f142d4c962dd9324a70f1b7c371865aa70b14043044e4b9c9614c29c1c87510294e0616d87030da14c5637d8b4c972315745c84f3b8c7e18ec1f98f3aa46348c435d4df58e2a37d2954c6ed2629434695490d0a6ff04fc64c537d89ee1aca9bdc5150a9d4de627d86b2a6ab1bec9aa537789ae1a2435b53758d120b0435c537384224dc616d82f09acb3594398536fa69e2ce29b6d34f18d54dae10882f680c300d401180608917028c24553698a021aca099c211026542fe85f8730a6cf1b5c2ca48a386b60b941b98352904f438c13b43bb8146228c413848a80c30eec1d68060a69f15749a7536589f64d1a9b1c5af0b5616c4615536180ae02ba9afc5b1185d4d6e43788710fc220f49ad82f4a6bb0a341488057015e040435d535b8d9e14ba865d04321954d6609a895d24e946de26191b6a6af1b7c7be53558cca1c6a9a9c7df0fc220f439886c70a5d4d463418720a1034204297534f826a4b529a6c6ef1bf5421e8438530a5ab257496a534b88aa014c22d4f5d9eba) (ReplayFast.packedGroup 6 0x53762d79112a9b735aca6cc1450b25535e10886c2a9ab410c85854d380aa02d2a5fd4bf1f7d1aa63548f24a9a316f41f78536a8e351c401b45ed8e1a17b43a750cb878a16b4341866b21953ea60ee8fa88e171c2c354865ca99f14541dc54cd80c603cc14c92a0a47f48fc92553c18df21a149e054cb8a1a532638a815b0aa9531e37a85b50e714ca62e29328a98b16cc0d354c38a1a3d9aa60cfcd0b7252fe02e8536a97b0d94171833ca973096c1aa83510dc604847c4867ea0f71bb43778a0a9df7186483d4de3a9723bec6f1419789f6065aa5dc697115152e60db8de2a96f0a9c1194f2b812a024c7954f75897e3dd292fc041074a120492f8eff81d201e2754c1c901f21e126fbc24503260cec1aa8bec99631bb42d78878991f191c3248ea8991b323c65881b71919323e0da81af191d379e6f381b5035e37da6f3cde7036e3bfa732c0230111395e6e48e57036239926f9cdc11b6e370c25f81f1074610947064de39be606bc6f14efb836a3beaa5acadb14ea084452f4247848e039276dc03f00ed34ee69d817b02de3b6aa59c241047a0c4c3b254b18c26516c92b420984120982a57c4cd1c9152b61338299058552ae10490789f2716e47c9439187221ce2a54cf8903ba052aa53c3a7096e102aa52c03b00ed528e2dc860aa92f007ca4b54a185c60cfaa4fd28b13260cd2a4ec1dd0349526e3e98ffca93302540498ddea2fb0a7c8be901ea92f00cc1fd47a5838e52543d28148a92b05a46de549385320b22a48c0510c72088a879c1e121e5500e10182b50475472e08991cb02c94f167a18051019e468a9dcc107273b114404453959b22102c9c7c011002e089a767c42b1d9d4d469ca868ea5ab11cc6b55277857a09028dfc15b031d1b0e8df86bf0d8546fe8df871aa4cb16bc96a524981e648fc03c44e3895e138a8c9c5af1e6f04bc2984f018c36106c32f49fd899a11e24e9c9d313fa15744fd4ddd965e2cdc2af8a0093a715ac2b28b28939f2fcc1b28bc6938f186432e49c5a36e1a6c33c49c386fa0e724d5c6891ca9266e28c855493331ba42d8912a932b0d7c924498b80be39124c4c06324c9261e0ea89a0930b12f4788498189623c424b8c09d056a03924b7c4b7074e1022105c261041619e24b4c11b1f11256e0ea815092af149c1e7494f8202130c24980af004611e24a6c6130cf5251e1978f36926f1a6433d49338b6a3772494c361271d24960798078923f03c4456803d1e01234e3b8807691a30b749e248c58b5221e2461c45f0cf122fe09a88f890b30b7419f47078ad651f22f1c7fd10b1037638388bf1186253c383871512e20b6c47e870d13a61c9c06e80d913123cb493b85e3133617bc09385a9172e0fa44e286832225230e45f870d0e221c5436e88fd01ba03644618027118a273c4b789870e4e3cb493b89990bde16a45cb85b507d2270c3419402918b1b74388870d117e230c46888c50b7a14da462c8bf0e2a1c4438688c311a2009c4628957131623f406e80cb0a0e26042d488d30e4e009c36d8687273a18e44c248d1804e1c34462898b0e4e1c544ab88fd0da61b7406e80cb11a2141c4c085a9123e500c29a85e2923f260434388d3a68e247a468c3bf004e0fbc2de89850e421a14891891e918b23f4386871501ba036479692770bc617bc0938b97077e0fa446282db11a22654494935491a316d436986dd0b524d444e3872728061a1c8918924918b256c9a889689187037406c894d24ee17bc5cb83bf12663cb41f4893726a2251a45fc8fd11a226ac93b85c10e1a1c5438386f7292222fc46288d30aba464c8a4836511860d6c9dc549180da01ac012801b25c7050c0c449ab91fa2344036806b004a006c0b3856b11b3050469a48d18e0e23f4036806b13564b8c46c88d10abe34d2997c5af0a611b463ec872b05ba1b4443c859d265d5236a468376a91f0b4c35a548d85a64842a45c07100de01b43898bc90dc60cb273ac35d1ce94e6632b93ec9e5f12c4797501f853e407a648c169192144de2d793988eab078c3aa4d2186ba3482021c0ed0085427e2d9909e972f16d489b47098dde2e5a198c709066148261579208a31b0aac8c642838dd60a0a98fc067263d470e03291c29133072444c486180ca2182706c6491c1a00a2a44c43b008201daa43c7b70ee201d4003822e8f8305bc797842f2236229400a80050f814b7604992dc925f1bac49750878dda421a2d1c5a30eb9521602780868d3f1a7c1345483826a4832a40c5e10c0d51fe6e9879f241951f60968e009d631a94758494587060e0407248ab91562512a3dc5c5110151e64c9837304f60e6aa3bc0530115511e3308d8d288e36a2a3ac1610aaa512c2a9547382c20ca2a38d42928610c3e18786e6a8df1b7436f8124a8db18541f18638a8d718fc31d861507f151a637186db064d519e32a86e6a8cb142c29750198c26239c80c4fd58986141a5e4c7130cbd29065208bc89f6f3edc7ea8fd8a8c70ba48b453e98e2a4fa2903c21d03f6457a615c56b1855459e34e945b0d6d427e2e98ed69c8339046aa91671a5541ee34b867aa06b1c449035019a8923a0a809c09b013a0d5a7d5d09f20f5388e80c903504ce388a722c09f1c893ea60f183529c0f381c8098e1704d63eaa703ce0704ca09c47094e079c0e099c7d44fd58e7a3f5284fd09f0e7a)) (q (ReplayFast.packedGroup 6 0x328e6519399004200c40668f571976098c0a180ad1cf2384c7b4c1b71ed132ee7ab8ca300de034caa483b30cae0af4120816327320084aa680311976258428a95529977195c15e824102c60be49cc81fb038607742a094b319ea335465d8cad0546099419d8b7d19d24b3c9044f57994601bc06995490766195c15e824102c64e64010954d05f207bc81081dd0a8252cc6728cf5197632b47ab8248a043195c15e824102c6079432b82bd0482058c38a9021299f14542a950218cae0af4120939900624082651c06f01a655241d98657057a09040b1939900425534269910f019a328c4b086d7299e13dc94891652aa9555e2598f94aaab468c22e84951f65554e0f29021932606aa651c06f01a655241d98657057a09040b193990042553488785e70a8243f4a59824709ee00c401081c3019a45948d18141192e31d46518ddd82f640824e9c9d31bb955469c48a38aa9f1534373554da852400a4b0c16312c127ee4fd812d025e2bb24fdc9fb026a27c274ad54d1d2a12046e3554d890a11f46e2554b86760942aa4d399040e19faaa3c0f90bf2110c273882f2a8b1eac69655438bce43f2aa0c3a323b533be8e38c90993b3274677553f809e050aa9ec6f3255554ee25885f90856139aa9cc023083d54de66a82471931542e04a950aaa6b071c0a7532181d24c82271c47d09c635ce6b9882aaa6701740a1553180aa050a271c47d09c554be1549288aa5b2a7c2ae8aa29f2b03d47ca4c9d848e3272a95cc83048e31d2a94c4c12365314602c8c50aa4f1a5c4e35525a32a218400a8408aa47500c77d552183ba16140d45389826a4e22a8fd3f1043d5476080849f284d20e637186731a9915ee28588390af5546e2f7945d01c9546609081a4a90b0414a4255178c523032a8ac6ef11ad04ce3418132aa27516ca88c69d0d692f76393872b17b9543e5b2920d17ad2c463418b10aa1b10bc2118d8ea9bb014c04454af91ce0fda2c1c4950b0652ba9a2c50d2689243677e890c86ab027c04e809b06aa0d6439b86e50b31395e09a94dc921b027477d890c99f333e472b515d825a4572489c56b20fd24364868912a03b1bfc80e545d81ae034c04f809b28b9542e15191c2aa130d6c8095507807619bc77f88770ee954168eb896e9bd300b44b9821c935337a44d4550386be0a42a7fcdb50c523702489d4ff22ae244aa7fc84f01aa034c04e809b23be1b8c6a694feaa03475c20554ff878653ee04e809b29f553f604e809b06ba0d52a7dc35b06a953e630c86e6a9df0d74a738257279d539e01b81a327994496309803304b60bb474581b9224a133c0d18478a2e30fd48b854a984b60d74690939b852603fc05752d78bca4b5a094c2e102520bca915c5ab10f109f613e91fc913748ac44d4f7f9efe2e0281fc6d90e6a027404c9013052200627bfc3cd16e9393e36c8735005a027400e80992026393c00c4cd390d235243668630992b10542aa4c8d8d061b0a51bc10d029928562a48456942312c420748f58dfa252c9b8424791ea1bcc37a82470a4e2844a738cff29de0fda508c24714221bc4537855d14e924d69dd8ad0891b1a0c24689350c69284609a824686731b341784247848e049c19c81890dea28440ad8a7e9423284437a8a6a9423284437886f51585284e66985f91979284616d8247024e0ce40c488f5028e1bf438d888d11161f643f1830306c24dc44ca8a05940a1bd452a4a058de61bd49cd45218a92062219cc24711ea1ccc36986d70672149c6788cff030643d430585210c07113c2aa45218de21bd409a8b62867323d46648521048e23d419c818319e10ce619c85f911ea1b4c36b8555140a26cc3014a0588a23422491c6f300a2088c0fe821f0e6a26cc3c582908a4b203442045218e66182c08286050be223d466485250a41180e0db8c948a4b091c0b388f5084215bc6788841030646e46488cae8a4326cc044801f29523232123c8f5048e05dc66443398dea2af2123c2470de21bd4141ca37026a2852123c8f50de61b6439a86f10dea53e4505903f1422283c29385210a4a15844918a07142e180c37c85c10ba628341238a13242e26fc141888d1efe212450283390af953e609a86f513c553be27d94eea6a34d4420746038e661b4c36b854f29e6180a94bd29712dd535e34294d692471ccc49154f784b6264aa7ac49d1ac553ce2268cfe9343074c4d0548981ea52222f5c5eb208d42de37886f516c61bcc58c821118b242dc63454f1983242dc60651df813a027c33f510d8d6648c48ef86d30dae443407284d30a9d53be399860a98a31bcc37a9246947b0384263910c94671bcc51994e70aca157451f8665147928ce37986f529ce28d43328a33189d28d6628856b146928fe2ae8565147d53b636c873529d5477e36986d723bd53ae809824ca9d313c435984d308b5539e399920e91eb23d4a73856111ea1bcca74813514e2091c3328a72a9d304d453354e791ea1bc409a8a74a9cb140c35d42478da61b5420c865b0dae153c26a855503c2197c35194e5048d22f635186b4848f01b437a80e5048e056c45e48f58de61b5436986f10dea1b5c4788abf11ea2b0c3358665153e2b0420c85550cb6153c0f084d50d460394a72c5030d76040c22d517d81f645f2a71c71306595386380872706ca45aa9e4c34f06e24f22a6fc1151f11) (q (ReplayFast.packedGroup 6 0x45cc1c392b89abf01c448680e524ba0a5c15d82b11b7236dc6dd81f5253e08bc3dd88011abd56ae15484ad09a2131426586931b96371c6e2844701ea4a242e484e6ab5303d44c4552983c636cca948dca882f080c0fd82bb0c3a00b401091a3011256a46e18417089e37346ea863d29fe062c1c99576ab5318742018d22ab4f13c49434edb854a373c14c8dbb058a3b6aabed57d0c8249daabec0bb2b4e36ec8b9957d1b69569e14c95a2aacf2434ad28dbf2b4e559c6dc55a5853a0aacad255a785320a94ad2cdbb1b9e041c2649286846310d43238230ab47500c6dc554783a656029dccdaf055e08f4aa38103011210848d18167055e08f46d98dcd05f23724ad190f527721ac46e08dc31b9e0e8ca9a911d23b5568e6d98dc72b4610646e155a381f254d4ad0d53b10661e42aa3cdaf00a636f4ad0832f020602346e38db31b9a372422a86571b9e12d4aa355a180a637043208db30206373417c8dc9087a05c4197808d08a2370ca9a911d1dcd567e257959d874a1192788c4b1105a475c78853839b820e8c9c1559988a239948784195832a053aa97c4210882107c1d58dc0a53f243432386451b864a7c6e7487b9b9e12d407d8641052e038c20c887b1b5e01940e991191b6e0ad46dc952f25d544660e9806505fa003c8ec91c123d6004c11a400f801a003c88c487b883621ea3b0c641084210646e180690ec14b3eac881ec9a3f071c0e487d59b5e0c6c6df42c58cae370c07380d1019a033c0648d1f1a260414ac38dc71b6636ec14c8265058a1f54419953b1b91347e32b8dc31b9a039c01f843500f21dac3b98d1f0fa636ec14c82fe9a3f041c6e38d1f096212d46e186571b9d347e0838dc7007e19049678d1f1b854b3e6d980e700c6025432b8dcf054a46cc4338daf03964b3aacbc1071b8e12c425992cf1b853b6e0818d131b66041c6e380e7019e565c6db8edb2b3208f2acdd18b24753b6e07381031a2636ccacb8db7019e566c6e18edb0479566e6d981031a26041c6e380e70f813b6e07381031a26041c6e38db3006a05bc068841f0842372476d85f92a8a1dc2acccc89096212cc6e18e3f1b95565e0b781c72b2b4c74ac9cd2b1b7956460b3816f02ca36baac7c2bb191200c4090958f0dce50c43888242ab1f00c415d864f2aca090aac6c2c109ae1fa408450ff896643faac5c42101ce371c08291419b66344c6e48e0d82f601f22c6c0710b191fa608281030d7516361a6858d03c632243f48dc50b1e151c8b4867722811fa626881e324ba37240738065095e025c95087ab02e217e40f641f38552041470687e91b8613140f9958b0f5f19146e641f380d61ecc3db91bd0f5e446c0a791e505fa001408892151b7e026c95381db24ba36d40728db9056207cc6dd558b9e1e4a9c6da47e99c1a04141548649097e562c96f8213082237146e083a10986123c02987e8ab17204c40a911b230a4794ac4c013045d3836210845108a6370c6e083a3097e084c7068813002649c2a28c82d1052471ca28558780d6040c072558583920a7443355839b620cdc0d25581812a0a8c8ec528f85360a846dd928f1b7147d691b91f4aaff191c6e6557d807e353aabdc4b51b9d55e601681fb1b6a55d4101802101123734103844f0c7a53fcabb928703f6080c0108db52aea022422883b70d6555de6dc8db51b760a3c1328a5aaaeb080c1068105020636ec14782031b7209946e48dc71b6617e46448e3f0c122962ab9c0f500f155c607d84e6aadf10ac6e4556d862236f2ab5c4bf081d4e0e3218dc129fe109c8ed93830cd955a67a18db4935b0a944d65567a80655961858dbcaac70e9c1d28dc31b82113ca6e49bd812a26f2926c105249a1084953524da49a557607b8db2a49b0aa4aae924caac340846e6555f9f2e20b2aaec649097e475c8f5840b002e00a2aadc0f70396269aaacc06b020a55567b69553921a3732aa4cdb3038e4a924d3c64505365524007822f134e1eeaaa4c29b00ce1e0ca97c85b0d1d0d8e32283632a5d4f4e42d8830a7a336bc967c5491b950d8e001800f06c54a2604b84af25114a962a48daea4fb36bc93d927ca413384c6de5021a03e190c21684b10f9e3e5e8eb840e9ef337242188dcc9eaf36f4793c1831d13344c72dc4331b91384e6d981c5039607246d88dcb1b7e436c0b381830a92344c6e48dc30866384c8eb91e71e4d384e3e783931bc70b246dd4d2b872636fa43dc2ab096a107c2a486411b96372439e81d70d2635d442b887a9977060c6de42138c920e8c25f841083e707cc1328213244e21667cb88589947039475892a5208d2e965d28d8d085e426a5d2c4230852368a511ca2327a24f4c2b6856714610ede5d2865709a6443c20f83b70cfd2e9665181db03c6077c06680d300de104c65d831d06163d5c7bc86e10a2a146433f90fd09ee384c01b81fb174a134c6f19209234605047208e691a563a147448e5b007e555a6f1c1270316468c6f18e5908b92e961858ba506164084904c1430315408609e8e869ef3328c0f18961197527fe4ff8a2b8d0e28aa592c6850d062c924fcc68313f13d5e28685529d6b15942b58c4e9c9b378c7264e3f8a82151c3b24cbb8cae49da651d5491976328a6aacf791aaa05cc75a4e1380424e620bcc17302f205ec71f4cbb8cae443c15e8f2d0a1a43f42f389610481) (ReplayFast.packedGroup 6 0x37043238ee6846737341028d131b6603646db81c3053603dc72e842108a2114c6e18dc10c8e0e8c9ca931704653c16320864721e2370a72ecdcd040a344c06690f5254e3704a7f863f154a10f46e44c8ba2362292102cdcd040a19760788db2840b081406c8db7038619746e18647086a4e541538dbf0f7a06cc548d18b00f9197694f865c8f7b077c93d465d8cba371404b82051b92092606c8db70492372c224807d0ed6479c8dc900f036636fa32ec0d91b6e08140e1865d084211346e080410f7a373c20b829b24a5105e94f80d91b6e019c0e191b1012636c40ec81db082d1ef615483628cbb0ecc06c8db701c2443c88f86410f7a3704020844100f21dac8d28d331b72186433a865c8f7b443c24793eb1f9a1864a574205817a1ef46e782491b9612f425c8dc31b8a08142108697221d08163de8dcf017a08143b5929f00f9092606c8db7038607840f18daf049236fa3dec0bd018a03646db81c30982372c0f081e3082f49f46df4233818a03646db8647097a08cc6e581e103c636bc1b7c2fd1b7d081e33a8dc4840b46e43de80bd01b236dc0e182071b7e08146e581e11b5e09267828db2840f077c0ed8db31b5e48544524205817a031406c8db7038612e46e2927d03b236c433a8db903ea552a0d9c1c303be076c1038dae82bb077c0ed8db3239e36ba06cc20501b2344cab681b281b34a7c06c82051b6603c403181e11b96077c6df81c301be01d43b991e70fa6057411d940303f636e46da8ee52b0236ec26084b31b9e1ac46e3415daada081206cc20501be03640698c89007e01046da8dc103f608f411d8713063205748fa42059b5e09246e782051a262a4494f84171b6508161b78dc3075208121b7c1b30492038406f9579047a4ee438986511b7636f46e7829f1b660be40e18c8906160c1c6df86e71ffa1f2c3fa836f0e7a15046e5420583660be46d982491b9e36bc10293b91b7603dc8908c87aaca36fa102c0cd00420812548cdaf0386344c94f8db301e237249698a79a2361dc403e877f88923732124c24907521dfa1dbc16f1b650ea66d782fb9b6609b60b88dc8849303340108249040b08148d142499b66344c6d7816f076d081e90a91e4840b059c6d781b305f236cc0e180e103160c2c6df82052af21dfc6e793b9055636ec07b82c91fee1f3a102c18b02ce36bc0d982f91b6654d43c787fd0aae06cc189830b05f2081410193010efe3972102c1dd1b6236fc8b08db8836736cc0e180e1019a037c6438c8b1912090411d94031e86190401081ef040e0814abc8db91b6a468c0448dc302ce10840ac8daf260a078c0ee8dbf1b6248541ac833b23ca29e43c4879103664d142f391bd102e2a3c5488249081a142c13683a905f54c1606f823b019a00848d180e12af205642ab4cbb9976468a3bfc0df047a37349cc8dc304760be432081c31b9210c43bf81571b5e053c3c8911b102e1dc42068ee7081e00246e084b100f6371c87a8d128eff4e646e180df047a37346e4843104760be432080cd20724c146e581e11b5e36cc3bf953523461e4402988171dce3702982d3991b86037c11d84bd260a058c6d7503983be50da1dbcd13038607ec6da803f076e36fc0ef81db1b6636bc90a80f120710ede6d982031b720a8c1b08d1303f602546da803f00c6070c07891b1076e372c6e681e10efe36ba1dbc4bd076e370a982c1c301be08f411d93990c820be46e18dcd029e10c4113c791102e103a0f4cdc9019a037c0b3929f1a2636cc8d18171004236bc6de81e91b6e0c4411d41e99b924a7c6898db302e236bc0ec8db10126059c06691a300a236d40e182a703e24c140f48226a60b4a7c6898167019a37246d981711b5e07646d882a71b9a019c049808d0842070c3238dc308a2371c07c90fea5e7215c409529f9b6646ce0bd8dc8882f1a2417c80cd01be08eca01824103f636e46da8095054a46cca9484171a2546ce17c80df0476081c120868901c246ccabc8d22a243070c15584bf10c2448404a923f802236e42088641260146ce6e6877fa3661dfc6e78d1301e236fc0e180df00c648fc17c91731b6a00fc93b823b280601d432b81ef1b721dac8f38dc3054656043de84bd1b960774aa58db0a47f344c07881c3247e36d401f959b00e948fe3bf8dcf1a2603c46df95af1b8610d4979807d1b961dac0ee91b9239f3e9c6d851b38efe373c68980f11b7e070c06f8dbb053a463417c9305239d46366898dbf053a03c47a18db5007e48fc1328db920161df46e186410cea353c6e2477f9a2603c46df81c301be4a7c3bf8db103ba372c39e918d1b764afc7fe82f90f9e3d0c8f3924b1b69463668980f10efe36c40ee929f1b9613048c682f922e636d48d995b1a80602546dc518d9b7e372c39e84c10d1203c40e191cf10b64634320875125de24548d98db4a57f03c495f836eab5f037c32b92e8a5e703c40e18435097a20443e082ab053a371c6e792538d6236ea3bfd29f0386344c049877f1b86190c25f92528eff051c0c981e5191238fc088929f01be344c3bf84b50976371c6e295af0766070c06f80d9121a344c6448f4305f24bcc6e0805f21ee3914a14865128611dfe08880930386037c3bf529f81be344c05d82a505560a7c6dc8dbf1b76080c0ef81db1b6636bc6d8816f253e56be6da803f245256b617c823aa53f)))) (q (q (ReplayFast.packedGroup 6 0x46c6d881cf0f3636dc0338093024a484c90492a123b2215c8eb815509d6370c109900d1b821084a3b8e8889d7046c6d881cf0066009401580bf0a92372c6e4873d1f8235d42bb85791b8e37143a984eb21f9484e388811f023a3224a7c5209823a046c26084bf1b9644a46e1479baada1e6a32cc6510cb21b9a6b6cc8905a2373c25f86410126373421a92090eb51e96018823c824b04943d28c8705d2322415582a31b9e36e433994308f4b049414b879b806208ea357c8891b5d0b463279466824b36dc1508db9054e36fc168834d006600ac012801f27960aa46e78031191219cc3578dcb0a32484c2a581248d5f36dc1508db90552373c33a8dc5054e36fc168834d1b620cdc0128db3251e371c06280c1021617dc2bc8dd11ada1e6a168cdb7053636ec05f802b052e1abc1538dbf004a03941508db900620b4483c46af804a36dc9478dc7054236e414d8dbb054e36fc1548dcf01760a5c08580bf191213546e586af252a0e3417c82e91b660e4c33985f728720c7c3d28daea52b0aa46e784cf1b8a134c6e183a709aa372c1508db9054e36fc062810b066e0d346d885791ba21e6c41084688d5f0aa43578dcea51f0aa46e780bf09924a3a900c74b0db619e28e7c3931b75448606081d71c260c346df4ebf9a2611142f9822b00fa12cc1158ebe9d2b17ccaab4d73896a135c6e28e950f7a0e946b950ff839643fa807c645055208bc3dd8833100256aa7fbc4b5097e12ec6e38dc31b8a027c4534fdd8e7636cc0e382f9019202fc039816f021236f41858dbf2b4a4afa44fc1d323ce019411595811b721dac4068147001a005443382a7053a36dc6dd8fdd1a264c043208657113e370a7eec2032772500a782c1d302de3994acd822b1dcf036403b4e6583a6019411580030012001401f81491b6a1e448e392ef102e190444f8dc30cae373c72ec4b5055647626fcc40b23ae323e4168ffe9303217440b8dc10cda26046e1466d884217e4115866d1b9612cc0e5886189c211ec25290fc8cdb10842fc9571096a19b46e747bd8456135c6e28e95095e1382336cdcd121a01c43368dbf2b1a3db2336c5f904563ff43e887ab1a5a4a922c6c4d3017e0accaa99586894b15dc2e64417856648021dac0f102f601da124c641081d06ce6e48105098e012c6e18db300d602fc6e6890d086203940d98dbb01ee092415e82b91b6e36e43238d3323d61f3ca4942499b9a04146e18dcf21ea4a9c9c141b380d6131c08280bf1b9a24340728dc3250e0acc6db8c8f0cc62a9a03fc8610811012e6e6807f076637141d58dc1074206cc6e38e95095e371c21c822b1b6637242fc84e1105a20240258db50f161aea0d9c07f020a399203fc4d11b66512c2a48dc91b5e01fc6db86571b9e37344868205032a06cc6e34195896a0652102c0bf052e0a7c10241b39b9a243403580bf020a43d49538971250e4f7ca7f9576832b071c032822b0bf2110ca2884e680ff373403f81b31b8e13446d980bf121a065414b829b040b561c6dd4195a89619042a48daf038e08146df822b137a4b746dc858d1b6101fe0d98dc71b6615246d781c70a82512c320806b017e322406284b5095e373c6e28653013e08146df8f6d0e920afc0ca82f9071a36f49e5887d00fe0cd2102c2fd1bf252da0d9cdb309a215246d781c72896190403580bf020a06cc6e795591b9a36fc48682fd01ca053c15c878f1b7207ce8c289b8836736cc6d781c703e502fe0d98d13017e10841028dc7019a3724a6e84371b8106ce05f82051b8e03662238dcc817f372406c8db7040a371c05f84b31b96078c6df81e11b5e36cc0ee92150366370c2578dc5045617e40b882170f2220cc274847b2a8502fe1028dc7038636cc05f8dbf03be076c0f18daf242a372c13691e50f2205764198ffe817f08146e3822b02ba02fc6d980d91b6e019c0e182a7049236bc0f090ff1b95092606c8db7040a371c11582a7223102fe1028dc7045603646db8093017e36c40ec81db1b5e44646df422b81f236ca0aec6410366370c1028dc701b236dc0ae8d131b6608ac2278dcd1b82372432285f91b9e081c0d98dc3040a371c06c8db700ce070c12483b52542219c42b882909c211ec87e85770bce17346e543b581b236dc150836f8cea36e2124c2051b8e371474a83a51ae61382115cdb30366370c1028dc701b236dc07080cd083e443c01183ab076a37142528087012e4a540b381591b5e4c7c6df81db03c636c42cd8dcb0af22ff20aec24901b236dc153822b1b7e1ef4548815c8493372494f8dcd0492000c20b4207812a025c1038db883670dbc0d941e988463a6a0d9c2051b8e06cc6d78db303c2372c2fb8dc90c1207a4215815914410dbe1028dc7036636bc0ec8db10126070c06c8db700ce36cc07c81df1b7e0a9c0f08dcb084243fa0f4c1b31b5e07846e581df1b7e08146e384b103d108ce41684e6836737246d982051b8e03e4ad081b2840b36cc6e4866d0f2208146d781b382e203646db953503660dba102c2331b7608146898dbd1cba373406c8db7019a077c7ee81831b7e36d48d182a703e2008c782822e9cbb37243dd866d902e39746e682051a2603646db80cd21ea022433680231e0919b61028d13046636ec40b8e5d0f1621dc6e68dc129fe10f43364e5d9b9a081468980d91b6e108422884531b86) (ReplayFast.packedGroup 6 0x1c6e3800f266e344a007c00f1b7655740148dc924f629e43a3400f800e371c0198407083e009405f810725163bea003c033080e107c32080291b5e0494115800f1b9637243ca8d130cb21d1c93d84451b761e3c88d8217230a1dc46db8077000e08d23cac04b02e236ca32ccdc900521d1c88d927b088a1dc43e6400f845600cc203841f0c8214640148daf024a042c64481d509664704049800f1b6236dc0908658880f00a4210840722361dc43dc8d130f2a36dc10b8dbb24f61f3208fc11f1b811f36aae807c8677113493d8dcd2482370210bc031017e085c157833a8f2b1ee4689840722361dc43c79185084204943cd87951b7602f410b47b9880e1e44419842108a2113c6d98dc71b8237242fc87bd130236ec10b858d2af51e5621081250f2a01e23cdc9250f2b001c1164407805236bc2038787838e36ca3a3c0291b5e042c93d814c880f00a46d7810b02a1085e0148daf00ca04940858033080e0acc15782b1055a373c6db8dbf1b72074c04a878723b208ac6e387471b9a19144dc918508a21e3c689927b042d1d1e20f8641136e13ae3c689b8880f00a46d781250216009401580bf01ca229cac380e71b8e344c6d9816f038e05248e1911b00061dc4773433b9fee373c32b823c863f36cc0b787b885930494085803123820be411f42519a26047e6408dcc805304940858c890236047408f8db101260b2418f80291b9e0acc15f82b9057a36ec6df8db91b6e557419d806704a2370c2a48dcb201a37146e884b9233d094616480291b9e0af46db8251057236e40fa81252afe08ba128c2c90052373c15e8db7023636c415f8dbf057236e419d81f5024a13aa014c2c9080e36ec15682af1b7236dc12887b300521904699402984a21ecc16484071b760abc6db82ad1b7207d43a380291b851d4632e8d128e8f0b242038dbb055e36dc08d8db1056236fc1568db9067604741ac868922521d446e58dcd0e7a19145fb4251823636c416484071b760ac46df82ad1b720cec1578db703ea04941284407823e04740188c89080e36dc3a38dc30cb2058411f4747880e36dcaae87471a2636f408d8db1023a047c0928031062235b411f47478592033c00f8cba880f0c7c164811b1b62024c09284071b9613043d78db300ce55743c187d3137a36e415b8ffd1b7d1a566e685d188923722203d20900ce557418f82c9023636c404981250f061f4c8c284071b7e3ff46d94407856e36e40fa80291bc50c7e08d8e131b610b266d982c91b9e482408d8db1038a1e6c6db82c91b9e1ebc3cd8db7024a00ac01280bf0fa2039407384071b860c7c6e2811f023a32244de8db90cee553a203c2c91b9e00ac01280bf0fa20394073879b1b6e046c6d88093024a192425f8db3038a36447dd431f8592373c0158025017e1f4407280e70f3636dc033811b1b62024c09284bb063e1cec2038dc30c9236cc0e2878310b61a52203c31f0e760b246e784bb0056009405f87d101ca039c3cd8db700ce046c6d88093023a04948948dcb03a2174218fc2c91b9e12ec0158025017e1f4407280e7080e36fc3cd8db700ce046c6d88093023a0494085831f1b860584894838d1b960cdc0e8919f1ba10c7e1648dcf0f3636dc3248d4c859302fc2038dbf0236047c08e8c890e8e0b24373816110710b263a387d1191202fc08d811d023e101c6df8acb1b8a00ac01280e501ce36c4092810b063e0e3419b913b1b760b243e687951ba2152c6e54acb8ce219d456586e69a9b00ac01280bf0fa20394073879b1b6e046c6d88125096e3534709c1c51b6535367bc93948e8f00ac01280bf0fa2039407384071b7e1e6c6db8067023636c4049811f023a0494644873b0e8e1d243738dcb03a219c46e284b90ba315e495088570ba12b2e3a3831f1a991f463e8879b0236047c1158d751b8e131c261859b1b6208ac6e384c31b8a131c6e58579098a373c3318db70456371c2628dc30c922b2a3e8c4ad080e36fc09287d11b7a0c3470947d1895a1e6c6db8067023636c404981250f061e1442d88210fa2373c74484cb22813a2608d8db101260494256879b1b6e019c3c288210fa237146e784ad012604940338785104247648f3878310b63e1474485791b9613448a0cdc30c921a3a744c4ad0066007c2348467074e0e9423d8dc31b820fec210844f22811f4625684d309aa133c6e18dcb1b8a15e48bc44eb8f6609468de8250880f13ac3e88d75023636c43cd8db7023a047c74480671912152c3738673080d1f462758d75023636c40498125039e1e6c6db8067023a047c744878510421f448d6810b1912372c9098dc50af2374419d8db90ce61b9c23483a70a9a370a909cdb100ce19d4203c4071b713a266448e891b9612f425c8dc31b8a4036338954e9d1332242a48dc31d1212dc6e24e898ce2152c37347d189d635d408d8db1039e1e6c6db80670126047c08e81250066009401580bf0ee24a8425680e51d12372c3e884b11bc715246e147d18066047408f84eb0ee2046c6d881cf012604943cd8db700ce35d4950802b004a02fc25680e51d12372c3e88dc724ae378a744cc89096612f46e186532b163be26bac025005602fc073822b01ca13246e344eb823636c43cd8db7004a00ac05f8dcf09d6039c11580e51b8e131426384c31b86372c6e2857925be4bcc7e044eb9b9e)) (q (ReplayFast.packedGroup 6 0x41c20b40279b66344c014802724a500a6aa980bf01720acc92b4027805205bc05e80c3000e02fc03780711b6e370c4508d9b096e009c17c8dbf1b8a01f43a487711f120e343d592151b620cdc96785f1024502e66d98d131b7600a425680bf01ca02e46db81251b7e06547ee8da105f236cc6898029018612b405f8c890bde05446d8923b0f1e1ff48b08db90ce614b41838dbc832b344c014816f231a37320a8cc89032904966d98d13017236dc0148c890e9204940a881959a86371425b8dc30cae38fc11e4151817e1d2401492151b62048c19b95650719049605f8da0817300a405f88a11b360be46df8749071a0cdc05c92151b623684091c0c31dbe15dc0ce88a4817302fc6448da11dbe16144b34029857a0afc6db8d9b1b7d001e05f8c890056009401980291b5e001c6e184071b62048409180b9095a12fc25e84b70962373c6e58dc51b8e163c23c86710dce1d146a18db309da13d46e482bd05660afc0b88db71b7636fc0d98d9b1a2502e66d980b902a2373c10382351b960c740148daf024a042c0e3826c82a3001c6e182431b6e192411a8dcb01720c740148daf024a1e1c32c40b9848636dc0038dc3005236bc09282c901720cec6e78649223236fc15882b71b7636e4ab08d331b8e1eec40b92df042637148768dc08173038c1218db7046a372c0038dc3005236bc08580b9045655746e38dbb032a0acc15681511b9e36e43c7864903e50cee1218db7005236bc092810b057e0ae46df8db903a60bf494c42c9848636dc11a8dcb080e36c40148daf024a042c2c78dc5012e0b2419d8dcf057e36fc0e992788677101c6d882351b96163c6e28577048636dc0038dc30c924b82164c0e3046a372c0148daf021602e4115955d1b8e36ec0ca81510f12207419d42439b66090c16482b51b72025409282af1b7655740148daf00ca0aec6df81d323b2471c085801f232a22940b38d130ec2022a19dc4071b62001c6e185770b1e3f1c6e242c984860abc6dd955d005236bc15d8dbf03a60ad46dc80950591090e11a8dcb080e36c40918121005236bc092810b0062322418e833b1b9e0b44103824305f247040e9958f1b7d0cee19d80071b8600a46d7810b00620ea4689842f0f4a19042078813223608ec17c89b7190d0ea60038dc3005200c411d8dcd277240846dd433b846a372c18e80291b5e009401580bf1b8e131c6d980e5038e0414689816f046a372c2038db1000e370c0148daf024a042c8ca8811012e10a46e28dc10b1e43b218ec025005602fc073822b01ca131c6e3423580620cec6db83a9057656b419d8db707520aec0148daf03aa001c6e184071b62048c0908125021600c4644895b0f22205c11a91c1012a025c0088db91b8a104432082430cee0c743734235806208d21d4c33b1b6e00c41d484eb2aba36ec1578235846a190411e44eb9b7e13ac0038dc3021600a46d783a912b61e4440b91c7067636dc0ea84071b620484032812500624704ac080111b72104415a86412006090a275c0071b86042c0148daf0752256c3c88817238e0cec6db81d500ca049427591c12b0248fa275c4071b62048c644955d1b760abca59864104690ea619d8db705f200a400385c1080e36c409180311af208fa19dc7471b76001c6e1833b1b9e19241d480291b5e042c15682b11b7236fc17e84eb12b50ea60148daf0f720ea411a47b9800e370c19d8dcf0c921d1c6dd80291b5e049488c95928677081c6d987471b760acc6ba80291b5e0754092810b232a470419d94948e8f00a46d781d5024a042caae8db30e8e373c103826d84da46523a3d55d005236bc0ea80071b86049434ac6490cb119b6abf86599b224e3c20844078052064ca37800713350ea66de833b85fa34aa11ac0071b8600a46d7810b004a00ac05f80e7045603946e384c70986372c4448dc4842f0aec025d5650475003e2628dc6800f00a46d78787042e36dc0148daf000e0bf46df8dbd239e00a46d7804b1a26003c3208125021655746d9816f24e2521a10bc217000e0be40148daf00ca00c486a9403047636ec6dc82bb2aba36fc0e992eb0fa6524a025c00f083208d40148033003e012c04480d1223e14642a942178676085c6df433b801e001c17c80291b5e0bf4a918db6842f085c68984ad001e009405f87e905f7497477d423580520ea210bc02924f6085c05e869500f9085e06180291b5e042c3fb4195805236bc012802b017e08d2007c0291b5e042c019800f083e06546e384511a2649ec10b80c3017a47948c5833a842f00cc007841f032a371c2288d13089a3704020802924f610846d7810b042e372c0ea91e522361dc403d4217832a371c0078007005236bc012802b017e085c6dd82359f92041c6df928705fa36da10bc033001e107c0ca8dc708a2344c0148daf2aba1e1c10b4195805236bc3c38033001e00a40ca8d1324f608ac20f84211b5e042c98141958066003c6e4841f084200a46d781250216113c17d8db31b9a37040e385f9032a47946e787910b1a20cc42e8dbb0cda1ef210bc033001e107c21080291b5e0494085821723ca465488d800311a5085e014927a801f00a46d78125021612b426884cb098a372c6e28dc703aa025c11583a92329001e0148daf024a042c00384ad09a2132c2628dcb1b8a371c0ea809704564702003c01f080e) (q (ReplayFast.packedGroup 6 0x49603e8167024a49ea0e8c2a9121a01fc68980bf01c612b40f982171b86229c26884cb1b8e372c6e284472512403c0e881d703ea36c46df8db9069a4ae40f88db4842f10d43af41f380fe1d42014c90d00fe344c05f80290566371c072822b088e12b426984cf1b8637149378815102e46143ba82171a9e00fc6da92ef03e636da10bc0bf121a00a46e3807f1a26133c6e284d31b8649bc40b8775102a461426a8dcb095a111c11581f31b6e1954ab9807f1a26001c6448005008200fc6e08db522e607ec8fa82f906321aba0f9c07f1a26001c05f823103e601f20d9d5911b6501fe05f806b1b9a24340d98dcf00fe0bfc10b8dbb05661a84072421785fe01fc32082171b8606cc6e78dcd121a01ac05f828f1b8e132487a80e51b820af415c8427074636dc6dc93171a650a3e17f807f0c82085c6e181b31b9e3734486806b017e12c4216828f057a039426784eb1b8a20b41d3950085ff01fc6e681031b7604146e382171b8610b425886410c92557cab8407f842e370c6e682ff1b6e102c08181051b76371c324807e8817085c6e18dcd05fe36dc32381b31b9e24346d9806b017e0a3c6dd8029056619646e380e51b8a12c421684d5074e37e46e5428f9b6e085c0d98dcf1b9a243403580bf051e039426484171b8d0a3e6e682171b86191c0d98dcf1b660ae415f8db91b7e0a3c69942ff8366373c6e6890d1b6601ac05f82bd24ee4c049f692e91a3e36e40108db505fe03948d1808902ce10846d981b31b9e13246e384d51b9617dc11584ad09ce20bc3d581ec85ff025410b8dc300d2039c08181051b76371c14c8265096245fa10bc7e90366373c2c68dbb09a637344868db300d602fc0728297057a0ae415f8db71b7236fc0fa82170c8208bc147d1eb0f9e3ff210bcdb30366373c15f8dbf03920ae46dc80950b1a36ec15e8db700ce0a5caae82051b8e3ff43e787cb23d6219c89c84b305fa4f420d9cdcd121a01ac00381b30c8219143218db71b8608146e3822b096a0a3c6da805103f64ba401b80cf07420eac1d982171b82371421084e2851f37340d986431b8619146db8641051e033caba823c851f37340d986410c86370c1028dc7096a08ac3228db7260236e4152890d1b6602fc10b8421089e37046e485f909ce35cc41884cb0fa64a1c17f8dba842f02248e69538840b0414acc41b3840a085c6e390f51b920a3c0d98df31b6906ce10b8dc7040a370c25f8dcd21ea370421383a3081620548c281b3051e36dc082806b017e49346dd84691a6636e2234c4f125150a3e234890b036608146e184bf1b9a085c6e390f51b82109c1d1840b102e0414034890d1b6602fc9808db9054a0a3c68f87852aba569c6dd428fa60236e478e8f0d1b760a3c6da826514b911a61028dcd0d12243403580070cc611a402881fb006e186c69144698d12081433181b3042e371c87a810500d602fc9ef846909e225c2234cdcd042e371c87a94ff0366041448680bf2b4e55da0d9c2171b8e37341028dc321ea37042138dc9097e0e8c205881310ae04146d9808d02ce06cc6e581cb0bea173c39e8dbf1b7a40cc2ab42179b9208146e18dcd085a08ac25f8db32abe54ea102c689040a131435942059b9a243405f84691b6e08146dd8103250d08162348db72af208146e59375020a11440468167036508166e6890d040a36cc3a282171b7d1d16260873d1ffa1a4c40d87ca88d3373448682051b6611a46e581cb0e8a36fc3b08dbb2aba1d1c7fe476188d2372c3a28dbf0e7a13046e6890d040a01ac05f8103251636e469987bb10021a4a3a2c4c11b9a24346d980bf2ab636ec158958688d355246e6890d040a11a46dd955d0e8e1d146d789a7096a371c6e484510f291d1e0338dcd121a01ac00387cf0f9647ac6c2822f1e1e37140f78db50766014401b44699b9a2434102806b017e040c94595871b720ac46998dbf0f6e1fec42b846905fa36f46d78183024911a669987b70ff61ecc40e8103000e02fc95d836b1b620cdc8b485770b1e371425d956308d11d166d980071ffa36fc6de818323f101fe14d84b1085a191cab8882d23ae47ac6b840118962071c0b8842b00fe0044a92407f82e210ac03f4659899e0accac346499b6617e46e4407f838e01fa211c4b1084649fa275cdb3096213546e5956f0bee55c220bcdc31b6e0a6c034822b095a55846e784cf09aa37146e58097074e55bc8d08411839636ca203cdbb2aba08f40fd82031b6a48f46dc43a983aa075c3ea433b863a372c259822b25de36d401f8dcd088e01e43ba883309ce17cc6e4431d817e134418e82af055a264218ecdc9088a32246dd85491c7e36bc93d87cd0ed646e411f823d05f20aec0a781d31b7d0b2605f9287055b3c746d981071b8e09b66de82f906220c2c6d78f051b7d090e06792e91b6a1dcc3e982431b7e0ab46d7831104d90ab63b582431b7e033c9748db50ee61f4c8dc81d31b3e09b63be8db91dca36ca121c0cf25d236d4073830b0efa08d69668db8842700fc1da8db2840f0a6caae8007017e479c8f5807d0f3607ce0b3927b05f205920ced55d09cd06566d781d324f9049600380bf02ca152417c8dcb0e7a352c7e091d1066e15dc092404b855e012a0a8c80d12dd04968b48db0824702fc03787730fa624340729287057a36ec6e7955d23d902e62fa81ec8053) (ReplayFast.packedGroup 6 0x2fc03c816502ce3d5c03e407980fe344c6dd81231b6e003c07380cb0192001c644871502a2372c2a18dc90866084c03c807d1b6a0104118911123ea37020a8c29b097a104400780e70cd9048e00380bf024655b40b24123801e033c644815b0246370c2a2854d1bc9048e0ad8167001e039c067807f1a26048c3b5924b2ad1048e0ad81671b76003c07380cf00fe344c4068dbd1e4e3d0c4b78db51b8a492c1218641081e12fc6e782c506dd003e007955d03e2370c0f9826d024613440a88dca824708ac6df826d03e607c46e18071017e048c6d781cd03aa36c46e5809b1eda085c6e74123832a371c0f981f11b86048c6db800f00fe344c2a48dc91b9611142f98207105a0672115c26d03e208ac6e1426d832a371c0f981f11b8601c400781231b6e0a6c03f8d132aba02fc1648db9013a0aa46e08041087609b44c48773012e1f4c6e284cb01ca0ae480f8dce85530b246dc809d032a371c0f981f11b8601c400781231b6e0a6c03f8d132aba018c05f83ab0552476404b8dc5099649740728dbf0572373c43d81231b6e1ebc48542a9859236e404e81951b8e07c46e18071001e02fc15482fb083e49740728dbf057221ea17dc07f1a26018c007955d024636dc14d81f11b86132c6e284d11b964b648f842c9832a371c0f981f11b86003c0918db7053601fc689955d00c602544de91d90c82479c1368dc107560aa477c917d1b9d0aa603f8d13001e048c6db8421040d09b6020843b2ae506560f981f11b8601c400781231b6e0a6c03f8d132aba018c05f84c5032a373448680e5057236e404a826d23b226f48f38641190243dc6e0426d832a07c46e18071098a02fc6e6890d01ca0afc13641959b9a06546e28dcf03e2370c26281f3001e048c6db829b00fe344caae8063017e357c8f7826d9b7e08ae0e981d727a106566e781f303e2370c00781231b6e0a6c03f8d132aba08ac6df826d221e10846e6819506c615240eb8dca84db190409181f11b86003c6e7822b1b7e07cc6db829b00fe344caae91191b5e15246e48dcb03ae373422483628463001c05f816702ca0c246de422b83e2370c26281f3017e085e6af8dcc83e707c46e18071001e048c6db829b00fe344caae80bf095a07cc0ca927b1b7e49746dc82171b8e08ac1188dcf21ee370402080750ed637348d286451a65085e10b8dcb001e048c6db829b2aba01fc68981f3032a36fc0f88dc300e212d42578dcf1b8a027c7b64231817e07c46e18071095a003c0918db70536557403f8d1303e6065417d8dbe8457085c6e5800f024636dc14d955d00fe344c0f981951b7e07c46e180712aa9085e00781231b6e0a6caae807f1a2607cc0ca8dbf03e2370c03880bf0966130425c8dc71b9e371415f91c883e707c46e1807100fe344c00781231b6e001c05f8c8903e6059417c85450a9237246e584b3098212e46e38dcf1b8a3734aa983b32392112415c8db9227246943b58925190200e46e094291ade43da0f9c0c303e2370c03f8d13001e048c6db955d02ce15246e48dcb1b9a112410387a9017236ca0f8c1f3018607c20f9c07f1a26003caae81231b6e0a6cabf82171b9907c60f9806d045612dc0f88dc48457003c0918db70536557433641f183e2371c03f8d13017e472472d800f024636dc14d807f1a2655747ba8dcf1b9a0ae43238db91a661eec8d288170ed61034004892483e7003c0918db7053655740f98dcf097e1a520f9c00f024636dc14d807f1a2655746e68647086a47746e286751b7234cc8d2876b24f601f20f8c00f024636dc14d807f1a26557421784b12afe1d7a0e8d24f1901048e0e882b51b72003caae8123247a36d2091c00f03a20af46e78dcd00fe344c037955d000e07ec091898b1b8232043b987d323d9048e0fd800f00fe344c0e882b5057a038c06a806f000e048c6408dc100be00dc1d8868083a301bc05f81d11b8e47246e281f303e2370a0f9c1d11b8e01bc05f84c503e507c60e88dc700de02fc0f88dcb098e07ceaa980e483e307446e3806f1b9a12dc007955d00fe344c05f890d01ca13246e78643053e47740a8c1511b790746037800f058202fc6e6890d01ca101c6e6800f09ae0b040e88dc30cae1ae20e8c00f20421aac6e7400f9b76003c6e64151a24207546d7412584da36ca014c42f2ae5003e03f8d13121a00a432081251b6e0b2497781f31b6a00fc0078dc30c8610d46e78079099e1dac0a88dc4801f01fc689833b001d0496014890d017e19143238dcf1b860acc94d4029805224246de8029072601fc689806f1b6e01b432e8daf000e02fc6df948b03a606cc98e40298052373c486807f1a2602fc0f8822b1b6e198c0e8928b01ca36e43a882b11a6636fc3db91a50ff6215c3b5812500fe1744689422b83e200a4486807f1a2602fc94384ad083a370c9c3822b1b8e130c26395671b8a372c15491731b6a197411842a980fe344c04b8435075219743ad422b80fe344c21a890d000e322411582311b6a45cc0fd871323ea37042118041102e1dd4ab941f1921a01fc68980bf03e236dc16482af25de36d40f982311b86229c19d8dc6851f1d9411e423180fe344c21a803f095a34c20f8c0291b9e243403f8d13017e0aa40e8928b01ca36e43a882b11a6636fc3db91a50ff6215c3b581f11b8612fc10b41f180fe344ca97807f1a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e47c8ae88ea317148a2474786e60b947c747458dd2486a357c365161906360ad916f031a50a4903469f8e560b8c44346958bca1a0628a8f768cdb506c8b293ec8cb31bbc442873110da1f8432c465d8d0a084443487d90cb30ce4317465581721b8496a4649939a3c7a316c21f2472088a30dc7a70cfd17b62d493b08ba30cbc8af45cf89621f022c6c4410c52541a292c6e305d20b9c39144eb85ba272a26cc50f08e6536c29e44c58ace13642e39396895b25142f68eb088d30f9c31f44238cca1bec8f04417a2b622bc3f6884927ea0cfa208c1a5035607742c9440d89765672205c40b15664bb420583c51549102e72992ec880f1a6479243bb897a17d420485250add0ede2618478876312e42fa85cc87531d74362862c872f0d7412d912526910dbe1af94c686c75364961433b80aa3e0a057c055015d0c7e343868316650ae633f8293099e3962130c03504c20ae469e431d88e640aa17fc6210171022e028808a85fb1cac9d942fb84b60d7414942c9a98a1ce2162ce8300be4042156d4bb1df643f479142a982ae0b94958429b8d3a39f2136c3f11191090e36290e6846b08d412189af0df6318c47e869e846b090c11a921c84a3186c20d865a831b016c028818c84871be456742358d321be437d869718cd08c60198d36845f04bc0968b78845b28fc51a422b89ea440a10bced91d0a05ac6bf421385ca518a103ca2714521574516420385a60e5a0f9cda71b561cf46c341f1974a10ec6ca41b38c3e4fa20cec06f0249065669d8d5482cb1434a6841518d0e0eea091c687014616c441340d98d122532065c25b0cfd02fe01b862104be02e6239867e80ff1b8c36d8324809703748c84027822a069a00bc0f91f5d004e0fd92ef043e4fbc49c400f80b23912006c4930165001e00382f9004e36dc00b8daf001a003c00991731b6a3b6cad14013800e0be40138db700fe344c0068dbb053e0a640098dcf1b72370c6e6877d2afa19547918dc4800f005c6d7807f1a2636cc0b7800d001e039c003804b1b760a6414e80131b7236fc6e18dcd086a01f4963876b1d8e36c2025c0271b6e003400b8daf001e02e46df80bf1b723b6c6da81fb009502fe05c8dbf004e36dc00b8daf00fe344c6d9816f001e039c0038203258e36c49148039007e36d413d821c8173003c0838dc7004e36dc00b8daf00fe344c6d9816f001a031406080e7055639946e780750ed6227c99640279b7a00341538dbf0536473a009c00d053a36fc14c8db9053e373c14d8db72aca402a006c00d00fe02fc0078109002637146d980271b86005c6d78d1301b236dc05c876b23724694281910f0c8256244524013802e36bc03f84bb0972004a05ccdb301b236dc00b8daf00fe344c0b780bf001e042405c800d004e370c0738075019600146e090f70c82322ca4340d98172003c0679569002e36bc03f8d1302de02fc6dd800f01ce492c11a87730fa602fc6dd80b9001a009c6e1800f01ce402c8f68dce817f003406180171b5e003c073807f1a26041c6e38db3017e05bcaca8db68173003406180171b5e003c073807f1a260be405c831f1b6d02e617c80c3002e36bc00780e700fe344c05c8db51b6605bc790924a817f009c6e1807f1a2612cc25a8dcb1b9e195c18e40b9801e033c0138dc31b9a07ec00b807f1a2608f432b8dcf096a371c6e4927b0312112428189de804f005c6d7807f096212fc25e8dc70027373c0138dca801b005c6d7807f1a260edc0068013000e02540498db1258e36e2009c0171b5e003c6d981c701ce01fc6898063119d003600780e700fe344c03180171b5e36fc0e980b923b247ac8e3800d1b6e0bf406c8013136d0036006807f1a2602fc01f8db503f6003c08fc0cf047502fe00680171b5e36fc0e9807f1a26018c00780e70172001c05f81b32361032e03f8d130082032a06cc2fd0459032e00780e700fe344c00380bf036601d205cc00d002e36bc6df80b91b6e0bf447040b9ab62003600b8daf1b7e074c00780e7019601fc689800705f202e46db80d9012a025c0068db91b8a080c08f8dc1131636d46d9816f0292462c925411f81b2003400182f9002e36bc0e9800f01ce01fc689811f1b76041c6e38db3087605bc9788076823f003c073924f00fe094206cc2f9002e36bc0e9800f01ce01fc689806310ce47643b591c702a2048c06c811f1b75054600b8daf001e039c03f8d1300c6001c05f8dc7020e36cc6dd8fa72b06226206cc0171b5e074c03f8d13001e039c06580c9000e32246de8307062604946da803f01b22622092c1fb23e9048e03f81251a2502e600780171b5e08a46df80e7000e02fc38a9151065a36c417281a4802f01fc6898db32366005a03cc5f70b9d005e00b80791b6d005eab68017001e01fc68980791b6e0ab438880b880f3003c00b81071b8e01e46e18dc90a92372c03f8ebe80f301e4406800f002e041c6e3807f1a2610bc258957f081d02e603c880d001e005c0838dc7019e01fc6898c89055a19046f285451b86565c93440798ed6003c00b8db3020e371c073807f1a2637242228e0c802f372403f8d130efe01fc6898dbb024636dc10387a9002e370c2a48dcb1b9201fc689800f01ce36cc0bd81cb0171005e6dd81231b6e0a6c03c876b101a46947bc957f045e005c206407980fe344c00780e7000e) (ReplayFast.packedGroup 6 0x4640a48111047e0614839423f82320ba40fd80512346033c19092e882930144a9e81fb00d6059c0b891a320ea033c6ac92e9062635ba088c08f022a0b4415a89c3089e10840fd805102223d1c0d88e3301fa02bc1f382228223042c0e382f902921e4440b80f9022a07ec258824926023cac11f408f80d607ec4c582b513860be4168844f21ea10840288dff2346059c77a809b01aa4ba4320808f215e42f425b8ebc811f3834047809b00a2468c0b39009056a270c17c82d1089e03e408890669c1b035497486410132026c02891a302ce0ad44e182f905a2113c21080c51c1a3af620788132236344c8748f4e9c1b38cc0d88f468223071c2588011238604447a74dff80a207ec0358e0c856b01440fd806b056a37fc04281131c1b032477a4dff9da640f476e43219bea088a15ac9c3056a0c8477191af1db90c86028953d00d60c8215ac9c300a254f403582b50643021408983190642032409242b585a20a740e480f71386113c87a80512a7a07ec0358ef31dd612c40348edd056a356480492e906260c1c30880c9282a049215ac051019e0ad48d180851d9a059c70680952331270e22781fb00d63c344e190d311dd0b4616881851ef50b462278f8d21ea3e6c25880512a7a07ec03592b7278a468c86f8f7105f2032406780e71bfe4ba40488ef502160ba4089811502323af478382d1039a3e8414f91c09deb23041114ed99db23b6a773c05104453b967468ea51d423a4c740829d00213b6e02892aa9db33a4422789389dab07ec028806b29fa0d749e78351044600cc30a82e50e46047a6b7d33d0c2235ba763c4a11ac53a2e06584cf1d153afe02b82229d3b141435b4bf98e4e1cac5fc424b83ea0a841254e898c42096433d4e8582e64c0a73fc35d1cfb096c1484359834e0d6273cc4cf27da392428e82d09ccb500c98087131e45396e883940e9cb302747b5434b83b60d2ca8c4e538c3e188468f49cd939a1c6271fc6f525f9384e1ad83509c1b3bd42fc8ef29bf3443c33e4d739ae6441a6f9c5610aba2c5208fc11f011137969fb8a769bc71b6c33d4dd1800e39e41338e7e9b9f16bc9af4c6f98be157c637430fa8520c3a6e6c1df0731372e88e92bc9b9300f4078817500e91bb604a829923b10bce37682f29b8f2a04543855d14fd37165c5928d12dd370e35d84a701fe128a6b6cd6d274e230268bc25b1299128e2538d17094537066e08c3f0d0e2cea6e0c6850d062c8a6dfc6851b7b1a0c5294dbb8e6e483a6dcc20d219d36de2678e489b6b1bfc2e2914e9b670eaca1a433f8fda212419f86cf10fd36c60938fbe9b57143429b94cb1b56530a6bac15b031635d40188519022e23bca274daf8d2e4df26d5c3ab2895369e2868fbf2996347c1d585369b3f15744da4d9ba85200dc310883a9b2b171420b4d93899e11e26c8c5dd12c1362611c86a3281d34960b88d249af31d4c1028d790311361e87a91be9adb35b431c4d85a71255440968b829af300cc01181429ab7356c17b4d7582b6062ca9f91be937708d44dd4d73a8964cd26b8c735267a18441f18d6fa82a206a6b6cee1043618fa391d3a70e45357e0cd93e72419105e0cd85a5082d28be06a9429145d2e865a181351741356e5af813517dd28be38a91a72a9928360748f14845f08bc51781351419355628690f923110a0e141812f025a2e022a8c5150aa1353e37182e90e4530ae2b28c2a9a9b226455f45518aa2164a69ec5150bca3b5438684050aa50a9e45f8bea85470a9c1518fda81bb03748ce45518a2a3b5c20285509a771b7c2aa4d37a6da316a699c5d30c0934c634c92d68f1b528419e92bd0f1a34ca695c3652299104620885989a3f04dc09c80368f831a0c3e0401181f20042689c1712a6932ee07c953a8af716842bd4c8b885a5432644c6f5268903b607694ac990f0d74a5c4c67812a53325fbc0f300f92e962d78e9c971712dc9834b3388fa567a40ac447102907a625881e884a31c441284acb8502454a53cc6012a3928fe2de93fc8e1718643854a3581d252924e5c2d325c9270e0bf91ca937b00ec77f49878e223c024b8c16d130d01be037897093730cbc4e145eb8e1a17aa4dbc091293126be28694c0835b07640d649a7820253d24c8c4d528451bb63769352930316bc9ac495b86be51e2492c6851e89242e0b68d5a92130d7c79a48d38e2a458a467c5bb280922862d09322913f0b9c9db48998b5e4d3a444c66b2681221e33c867f09a63d9243dc6e90dde2e2a413c44d1971206e02d9154847f08fc11e82f9052e470a1a4c185290906ce036809d03fa044c02d803720f2077c1a481b32581205601f95728ffb109caa041f183e22e94219842b084a362a0f8c1f10ffa10fc21b8d928ffb42442228d8883e307c484947f7875646aa3f4c5a9079a1574a6a47d58ad644c48a247d18dd248aa3e7c2d729c91f36169862d1e691f2e09c83eb0a751f062d693908f7b1064388850d0a9d1ee6374912a8f6f064c84f47b38b7218123d7c56121951e962f085df22761d241ce41f183e242aa101c35f04051e6e09a932e8da31b443904795a7ee463a368c3bf26aa2234368888a8f1f1c442aa4279814616c487182788f131a1c915478787ce18e23c2cd7d1d6d1dfe2aa811328191df616e82f48ecb12d48e94761864e0ca415d828e8ebf3d6c762816f1ac1)) (q (ReplayFast.packedGroup 6 0x6ca2f437580360dd2276c01b09d9391e00d94289c67006c9e54e0d80364f326ffc01b1e75376600d92ac9183006c4604da180364a2a6cbc01b24b90b5600d82d49adf006c6d04d5980363db26a7c01b255d351e00d92569a77006c89d40e58036039201bc01b006d144e00d85129a631a6412d88d90e952c463428b109843520c5b249a3a5521b049d945e58bca2562466c5ad079a1fa435f86c110de23323e0c7c12161258e2b289628d3f006c4b982d30d321a7c35b912309fe13bc2488945134619e234fc01b109e1a6436986d505a6390c3a58937138a1adc0f182b724cd065e22f81968c4b1a7c31288b485770adc10582bb2955236681588d9126d268634c90c313421aca608c01b109e17ac16582d7218530163328aa697bb006c34c86b32186213c90086791f92268e36d8e429343006c3878e271f921d2a4b1c7c125950aee36e83b90576411a4a3c35f073d250e85290990af23d0228dc5b512cd053600d861308e619fc12f851b029a0fcc808451b803611cc309867f04be4b54487851b068e0fcc1f094e681bb1c9c06e8aaa8a37006c96a81a11eee11cc2db8197226a13fc28d829b04ba19f2487c01b25aa068c7bb8473069a186c33e8f6d09fe029c1c748fd84b64eb406548f187ea268c29e40b5816a1f6c02b863e91d330444b18c20817f006c1fd92d5034602fa46fc6e70f4f006c3d341bb825e06ea46cc61f13f903763868e6301b922e62db896681b3091406c42c9a78e1b4c1ad93570346068416440dd97ba1cac3948d3117a901c62da8db080db0d340d4404b846e301200dc87d00da006c48784d700962684474404b91fa012c4a380dd11be23c437e855d0b4e351c899401b91d2243c45c89a111fa15ac06e801a80db01c4474406b8dca34ea012c1311285006e0b3806d00d6009400d88d89a4716cc39c4c8b8b6a40ea51bc3611b69284625884088b471ca42d149c385b61ca488949a18a0201c23f4c6830fd101c6038806b08b524d628086b6915b4c6c3708f768d2716e4907448d878e12322c5caa915b6199c56f4345868a322c6cb451b89de13fca8d44ad8e5e42b21e9c6f5282a14cc40d43598c2e07ec31d42cb895a25141654321809e0222189c93514dd0b460cd8e76857b1cd41cf41498146001a092c11f26664cf41fd411fa67a0ff2009c06b00a207eca9e80130112047c06480cf25d205243288125075651c20a4c0510026022406792e90d2e01440098089019e4ba40fd8149023d0aee2c584cd0771084e109835922d10ad608893d3096a0a7c349423f86ba0d420a9c7150aaa4cd4372808e81ab16e429f408fa7d251c2009c01303f6023c11f812503f601440358f0d047a054c11180d51dc2524211fc01303f608fc2289335292108fe00981fb08aa4e6435c812525dd08ee68f853a844f149c02483d2829b14740a6416d91de145c973414d8a3600da092c05104461844a48408f80a2468c06792e9002607ec047864f2921023e04793c500a2468c067814925d1023e02891a3019e4ba400981fb0ca25242009c08f00a2468c06792e903f605b4028808f2346033c974801300d607ec48693c5029a1c4ca9e9419024905b63088222829b0ba477a408fa1ea07ec047879727da1ae2047c05103f601ac009890d011e113c0a48edb1182193ca9e9418829307ec7488222811f113c0a481fb00d6023a0a4c013121a113c0fd805100d6053411d8f0d057a0524955414d8446054c460408fa1a61e3a009c05103f6088c0a6808f002605b404d8099044e391c75981b51bb1089e02880c923460af40ad8f4282db053415e8f4303f60144a9e806b11824fb43279418829b0144a9e81fb00d6053476c823d01aa088c31b9424829b07ec786844f00a2088c0a4c6371a45044625a84e68027023c22790f5084207ec0098111280645cc11d93c522ea3c3415e81671f1a19040328149096208fc20791d702da39ec740814d1d1905b64d08f8082933a8484690c9134212fc1134111811e113c87a842100a254f40fd806b05f2052475090c5215e05b451b82230f220f9c40b896f217a027c7228d4f022105260fd80510292092698093ed129a088a0a6c0fb2a8d052621086410292053411fc791102e28420a6c2f90026023c7338f9d021a05b40a641498026113c7c64013811e113c210823f056a0be400993010c8205244568791102e09240db8e33050247f2124c641142105267528e930962089c6894013828e023c0fd805104924ba40a492b70026088c0c591af1daa51620a4cee9084243d4227823f056a0924974864105f203e40e38147011e014403582bb2346059c0c591af1dca04344568791102e05245089025210642a4257950a857703f4a814249884243d4227823f056a0be407c81c7011e014403580cf052e0af415d82af23463b940b381490492043486090b32062423c25b950a856b03e40e3806503f6500c11d91751e1a0a5c15e8641049242cc818908f219a12c404a8f971cb9092607c81c700ca17e400890252172025425a919b1a5908fe0e3808f089e43d40fd8ea1215e05a4086823f280645cc11d902f20960a5c15e809501ee465425f90c8847f43d4210844f215e023c7508c910f22205c4b790bd00a201ac0a4c1fb1c8a0ba4a9e822307ce04467328e791299023e87a82d113860ad4047802b0066) (q (ReplayFast.packedGroup 6 0x58c0f285e71a6a27942cf89e683cb058c1be871312c2533c28c81ab03c922f64868d3b117a03926afc71317f6355c45189931abe1414279806f2a4d357e6ab82ad97f61c4c15693eb1153243445486971a9334ec35a42ad9326228c1b982e50e2613c4281806f065a058c6a4406f80de06841564d578e263bec34b9527291e1efa6a4c4f1121a2ffc69d88bc916314542f388b099132b1456b93891d5530869d78a6c982b033406885ee8f1f1e3c6d68c1498370404a154c158f1e322c60d478f97f61e3c24794ba8f9b0d7c3e6478f97f61e3c3548c151f9a131c9f5904f0bdd30567e6878f292e2fec9f58c1518371c4c1564c198d2e523a60ac6f50b6a4ce44994bfb8d2e1aca3c7cfe10f7a1aa45fd8501089a413c879850d0f1d2fee48683db07d6391c20c8c8917f64cd2607c37d06f62ffa606c6f50a1e1b9a604c3eb18121172605c3eb08ba013c29f4c09809e14ea5ffc4f10a0603925fec5930e661b9a5fdc419121a05849a58d56870b0e141c380e4864b0c9419483851ba92f66a5f8dd897af180435945398b7a2f5c29c853707be347a5ebc5bd0a22144c68f83f10a7d2f561468ebf05212f4e27980e487f726bc6a9937907f5195e37085410cb5193e555866b15b907ce7d581f325ea3eda18cc6570c9e1e3c0b183190a5a47fa5a9cb532a592f267578b678a0a1aea5a9c66b0ac22afa2cfc6f90b3e17148994b158dc215145e44b07903614f24d6c3db006d236690f8cf890bb1cac497415382c2054a13cc68704f120862d28d5e846f08dc5e447f38b52169c61647e58aba2afa3e2c72722d51e3608983288efb0df407247679c8e023a3adc4192995145e28b8eb2827b045409e46ad85b64f0a2acc3751cc90cfe1b2947b0b8a066c19f88ae88cf16842858cb32419105e3748d450eba421c89e86290ef902de37480dd14f63bd405b841708ce1564356836f1dc2413c3eb812711f21d6c44e85ab2a1d1d6e3428ae88d5b2a841b286e901ba365475686830d0a2ffc46c8b148ab30d9460c8d95182a2d9c770904f0fae4d32233c0dd17b22f5c70f8b53277a2c1c1b78bd503aa171416d86fd0dd251ec77189bf115e189c6a4441794f63bd405b85b91516119c20b8d331dd2398a20bc6e901ba105c1b78ee1209e1f5c44e81270d0a1d6a20bcaa106ca105a233c36508ce15462dc8d3288cf305420bc4170b821eca125d47b03ab0d844ca40b79dea29ec05b8a8b03aa53c40fa82e306ca1bf4374824b1816365460485590fca2234457830306024d544408741028e08a42338c0e84970b8c1b286fd0aba092c3f2888d115e0c0c180935511021d040a382291836119e2e08e5a84971f6461041d59516075412586ad0b6216bc7d28bfa84970b8c1b286fd0dd2092c2338c090b6615643f2888d115e0c049aa88810e8208a460785c10d124a742a845598fda1d8c44894bd0d06064c122865517f5119e1b286e901ba105c75685c10d064c945fd424b8dd203742b284670fb21d8c12588bf0d063b62233c2e306ca1bf437487e5111a22bc181830126aa22043a085c10d121e34992948f0fe636fc398424b8fda1d8c448868303363ba45fe41d5981a3bac44887ef227a3c0205bcef514f61bf478f888d11161fb43f18bd306ca0b8c81b90d90ece0c042e08891297a051c0c9819b03aa156405b81f58b5e16ac60540b783ea091411481470982170437e80dd05fa24bc341824b135a1f14320882108ce02dc88785568ab31fb4a5e824511221a2475e85151df6378c6fc855883ab3c7c44687ed297a22440cd819305c6222c3f186fd06ca0c0481b90d909821d9c0ea85c10be23c1442e85b31dad217606e86ad125e092c2e6885d0f893c163ec8c0d1e0322fc5b34bd394f63bd478f888d0fb22f4c45f8b529dff228484281af13693bd66088aaa9de716f489146258a161892775c193213e3af2774c4fb0b76182a772c245139500962b280249dc30d9486b87eb1102170477094a09dc717149174ee1832624ca756c19b0b4a3ab276dd403281d3b665b18fa516c13ab644e87eb1121396e3448e5a8d5b16bc2d28c088d571aac35680e491531aac75684cb1151328e721838107061a6437a85bd1daa0e4465142bb8d320aec7214ed585ae450a769c35b1f25108e16d84229a631c3469846d18c1e1bec3684ecd877e049c7f046d18dd21b4275ec19b182923661af8e3e85770aec46c4e638b4a16c45fe4e1f8b562f5a70dce631c3e11fc23e8e1a9c3f416c2428e1e9cc73884835848120b917863298ef88bab17842ea839a8bd70de474c45d585ae1752165c5eb0595175669d8e63280d0b262ea82c887a703fc059401b80360f4a72cc01b1cb1054e00d8152811f006c047423b803608ea0b6c01b02d9394e00d8e529b4f006c6d34d9b8036366a40dc01b1035347e00d8d1e9ae3006c6b84d6d803635b2187c01b061d28be00d8a2e910f006c443472380361c8a0c6c01b03191e9600d87a48c37006c30d4525803614926abc01b1aad3ace00d94008537006c14d42cb80360b2a758c01b2391003e00d800e9d4b006c8fa498b8036262a750c01b2a99328e00d8ca29d27006ca774e8d80365102740c01b29cd39ee00d8ee09cf3006ca8d4a3d803628f273bc01b293d399e00d94b09ccb006c9e7494580362512731c01b1d61391600d8e449cbb) (ReplayFast.packedGroup 6 0x135c18a85b908360fe4393864f077e18fc6be87668c9f1ba43278a9d11ae29423b3d46d0de6243431c86e10db62c1a350d46d0b7214347e689af1b561496193813a883713cc282890d0c223624072850d1b210c56025852526ca0c541fc93d726320cbc3b385651226265218ac06f1f9e184418a86a108361aea350c06f12720eac74886a1121a234c16a464f8dd219a452e88d71569175628284f31ba91496037804b1dd2149401a85d48a4b01bc0258ee90a491756011821d28d514963098314883718446c487150c9e243427d85051f9e0c54072841b11a51056379861328310d664868249918239ec31c404b8baa012c12484f101a21054a0542498e2a0d64037804b121a14947418249268e35b49d38251181e0584196424980de012c1ac8e830f9e1c54486916f0492058c69d951101c90c6618c8abd0ad6278a18cc55d27fd0926486852504920c6460783930d750e1e1f488c482af055c1c3832291131cac5f745d580de0d64025832f121a14942ea47a5865e0df40ab832286b301bc0258c1912720fb499e8713043a0d6425443278e2a51d218ac6391c2a18ea0ced3610521012e025806f033a0c9c3d2830d132a0c5437088891c5a18dc29d488980de058444447a580de19b4037890d28da18e41fa86c99c8e20ea193c06f033a4c6430983158c764fc441d419d80de0c9c3d2804b0ece067438b86f31f9e288c364813f1a6a0c5418486130dcd1b260ce931911b2311c9f78e8300dd092648686c90c72017c723824906591b2637186c892270d841c9921121b12366808806e864f012c037832f26320c9a462d46d121a18e4370861704752226486863f0c760fd473d4327865e175437183268f4b022ca3b863e8ecf277c33489ea84930d6412446c98c2e0cb4128d3ed25de1ad20cec2510e2e01bc0b28a2300961bcc486813f033a1e943648161118a40441f083f30c6e397496d88d9093a33e2364c7150de62434336863907c20fcc72386c90ecd1e96486837b06fa0e4c3d2419d80de059409f871714461c54379890d263222240b18161118a4fc48088637033a14b47fa92db06f60fec46cc8d90d752316486863f07c237fa444c7150cda0c64193d3f10c750c661948319064d1e961fd86ba84a301bc02582508d930d64196466d8c2a35ca2ead44f06b2457a24dc2af29650fee27f84ef01c90fe6a308aaa84a309441f983e1065e056c4868e471d42457c18cc35928990946197863f0c720804371944e8097012c03741e5a68e0d7c24d9028809724e499e805f0c221bcc486804b03ca51b42868e8c83cb1c4c37983f91f9e261c128841b0632153a025c90d12724cf402f83e11c8e1bcc3088e5d0e26193c6fa9419011e067490c804b13222c544c986a30652538c0f280e507260fea2d3c01308b1105e48689a087f713fc35d42fd8d0a0bf2104c683118907ce33293f90aba2b02037c41700de08244c988a306b60dcc1fd867305ca07cc26a84cf09a6480c38a81a70a2a2ff21fdc6b1073501be359820906b60dcc4c9806f26020aa427883990a060fec38b84171cee0e6a20bc06f04120dcc4c9930105ca228c0ec91d487f70b941b993d8872b16c4616437f8a02483c0f9860909aa2f5a104c20907f601bc154869306fe19b420b420987f601bc154869307f601bc15485a70a022434104841712b21e942ea83950d75105e1548501268e3ba432d841713d22acc3648565157d1b262d886f90e4e3c7c9d9888d0d0e1f645958b0b29062bca20bc665180a2b044f58565082d196e3648adc8b4f0cbc6dd8398882f199453989eb156a16c48ae43fb921a0fec03782a9181e4d1c1bf83610cda082434485a7045a105c62743fb87f6082434c89950b4f01bc1548f2d0a1a19b41048689121a169c56e89e915a215ac3ab865b0b82258435d869b1a75196e03782a90a061434344890d0eae17044b0829a8b4f19949fc86c9180a222448989ea87f7082434c83fa882f1b24393841687f701bc32d93470cda08b41048689027e32244818add1e3e1d5c44685c10fb23a8c1fd44178cca4fe43648c05158229cc54b89eb0b4e04c420b465b80de19b4154890d09ee140c16589950cb5322633293f915822264539465b8cb62d4e6df8ab30d0e2bcc5958899166919b6104890d16a619b41be8c0f03e6134c26a9310989f436456e466d841201bc3364c058cca1a1452e466d865e19b25a9c06f055122f63348c7084130824037890d0552303c35948a98b5a313a104c2090d652226332878f8b622ad2364c66515c10fee18993f9171e433c5f9420980de0aa4278890d1a9201bca4780df07f61c540b1832d0dca1b6437182090cf5196e9b1822d0cb641fc39586bd0d9227bca3e8b5e8cb74d8c116907f191108b611686651d6a27a21fdc23d2602188433d42a9911230144448aa48417082c33e406f80de355c1978713055222a2156c18b031e013c99b41f3921a34ec35d406f8e2624340f982ad1aae0b941b988a313262fec27d85010a0a13cc037832d03b2261c07286a307f604fa156c1f3027e355c9da82ac86c7143c2da83628c9f1a8420e865a83e71aa43c78d5f17f613dc27d84ef09fe193c5a9808d1832087c45e837d1b2a0b94451835b03423ea41cd86b1297643b40f94d959abe2fec27784ff117a1aa427b864f011a13ec3c78b5309ae)))) (q (q (ReplayFast.packedGroup 6 0x1b3c5eb8a690d0e292a637ca550d0e2ab2609c4c90945244e4898878947315746374a259472304c2b28a249ae7158445a47c18f822b1257dc6830d0a2bea5f1c5c50fa9261e4c38be3072a3b846b94f199b7e3c626dec6f90e4e485c3a2888d1e3224bc6de4f1d8d2e4da278cca5b0d0e2aca78ace9d01c93c3e86f92b705213be68878ef90cf93c3655b80a314bd3c1e23680e48163015c0584a7d94fa2a0a3f4ca8f15261fa45464f05987630bc2af8a2c9d67091422f81b8986f033c16682b7033a0a4424f86b694ff16c42d28c3694fb29fc5408a7d1d662a12780ce990d320e041c18eed97fe3952593cb1f0f822c9a775c5a50b5e2aea771c19b1e313b6e5688ab1157a4fe43e04c5398a60f3461d48e989da44221e2c3c511d13afe3759258926f2cbc0518c2e85772f7415d8ebf0db624da014c03f00512cf63068eec962f0a6c33d4b11962e2c42592cb2516793b6601b84770c35303649e8c0c9d7b1afc75e464b8c1e192a600cc011cc13b3e2d785a5164d3afe34c90c30d66515c01a83b69d67199415442bb8d320aec3a54c598d2e18649ed4b218d061a145904b3d98821a1c59e4c4b916a30d618f8c34981b1e9c6064c2d8b821a244564c27a21e4bdc33c4c0180621042436d10f1d6600d46004523910a421c954886d0a45098630f82611ca1300630f8e60947f30946138665147d2c76393872918992c5e6e08561124f249c341868516392c465888c010d0e2c5a595d39b05190f1675f83c518b1249e5958687185924862d785a518950cce1998927124130fe2ce8738878b0f141e48c3e9d7f0f1c1e48c2e94571a145154d8da3be0a6c6c64c338b4a16ac6194ebd8dd64452759c41f1df2443c071820a9cc350bc33c4e5f806616d423b841086a7436c96483529ca311c433f4c6f8aca290a524cc6f1491172e23a85ca9bcf013c8804da58a8a0ca26c7c1e30719362e75985529a4f03341c64661814650ea223cd8f088e112421e84431b1507e6a23866103f22b0228bc6190a2d26a64d48d270852379c0038da50362394228bd0350a2e00da6d2ce5f085239826c7c4471b1e10fc21b8da49b1f363c222909c9d6b5044597856314013ace07092c09d5f00cc1fe4da99b5227b42b389e69b5315b42b48ad49b47062c7854447888e368c21c843b1b51368e6d1844121893ab634b8edb1df53aae2d8892e9b0316e489141739fda05cc7624d5d9aba3602710d5a9131203a471046438c86191432390688c873f9c3218ff29d271acc74986789b1b19ec33e809f0f4d111e850909b088e3632751c05d07f93a4e2488fd49a5f10a48004ac18cc234ba217cac11b0641cc21790669b03360482f4e9181c6478a6c0cd8108524192740ce7b0d912ca62d88b2897c716c45f14e778b4a2e32733c5af0b4a2de2732c5af1705398e2d785a51891396e34187b889fb02b427e860a9caf04dc09c8e7a9c974e2c5de4e278e360ea6446888f10d20ea2312c8370c49387e4d982948a5f1b2c2974a0f93663582505ca0b0aba283a466c05b044119b62d5907c8caf1844336458b8e22195a05bc717016d0aa62ae88cc82230aa42c540fb81f60442121c6bd048501e62598078963303e458c45cf81e2173a036c1db00d9385627d910291fb0d7447e4c238bba182251ec0d1147928fe6088c228a23144451f4e01869a4f2215cc2b90cf50ea637583a889c712bc27141518b62054241cc2bf107137fe03294508ecb0a7c3b24df786c237da121c72d04850ec60e583b089b316dc26c4df981ee561200bc1cb002d01e60e5807886ab0d547404df58b6e536a6f9c6ef27012c662588ece8f471cac3d14b1396262c626f1d4fd1d2528f606b8a3c9bb33bf47334b298b4a2dba589cb131be6159c5944dbba46e01741ff4a398ac215b451c4d95a10a06bc450428789524f8c9f240b1850e02c24c3c5b1130d3646537855d14d52d1e5a4855d168d36262d785b116d935fe2d88ab29ae716c45d84d5f8ede155a6abc1a11a92165c3728fa89a9306842cc43958b5e0e5254bc6fd262922a654a8665152d1fce3f988a91871322662d85651489317662e8565148d313e62e855d18d92e465c88b7e83e707cc3f293f915a1306e83f929297972f2c2ae8bc2981f16ac2d88bae980b16bc2d88c308d4716c42d58ab0856b03ec15a46638d46198a2acc35b0ab1106e2d7841a89531c442544bfd8b5e16ac55e42f385b604d41e682f297af16bc09a8e4a962b0dd41cd4b07960e50aa1b1c363209d2c2e2ee87b2960f04041484ac1a86635fc21a90629343306c35d49918a1a16d42c98599181a179ca8c49878b4a30d24acca8921a229da489c6c70a5123661c6839a833b067414648d38dfa0b6c09885651c01231616d8e568b4f169c7a944a78152129a20bc5af0b562dea193c519064d012e20b804a8d4f0cbca27438b87161a9c713476787de18e2350c72704f1193e098856524e9106e2d88aac862b00d418a43598c6e023a18ac03300460d62037c6e31f1d012e0378315121a012c20a8d6c809701bc02583150a021f3c7de841b01c20dfa20dd231121a0394741942d22de11e41fcc5b30c9d0c561fc934700de012c18a841b0d410fe6025806f07f20c5435985b902ca1d9c26a86068ecf1aec16b923128da16e448680e5285a11e4327c5d70c0d0fe602584fb00de) (ReplayFast.packedGroup 6 0x2ab40128a8c8f2b2864a418a268bab1754017848d08371a0c20d87b88bab00bc10782b706763a0c2468395872a240c8ac8a1b271a2faa19dc717263253dc19a42b792121e644b989cb05a626541b082b71f161a2435b833b0baa06223c7cc190cb51c860578d271329083e1078a768d2700bc345c2d31a4118064548ab5150a1a0ca704399819e349c1cd420f841e00bc1cc86650bdb523c34b8a72873300bc1cc820e8bb34ca49bb859e87330e642ec93a106de17b472d8b7116de4c642e2832f0faa28221ccc5ed0bb24e8490b888d0f3a396c5b68b711212028498c832f073228222f6c5d92742485c44687ed05a6272c69082451cb617b22ecc48d12120284169835f0bb23d1c6c49217111a1e7437c8e5b16da2824097871d037e1edc5b745d99b12272c12282d3242e22343f68e831a4217642f6cb45297a2d522ecd217111a1ba43418b570f5e0f3405b87210a023c745a68e5516b61486344896c89bb0b4c951448d8dea3602245cbc7297a2fca1ccc12f03d60702107ce8314e100be017820f0732122c02594d714c1122e1cc8a7688af090c75e87448733083c017839900964f04529868313310e66017820f1496012c5349217111a1c9c755436998b62914644895c841f3a0c56e802f1d06012c37c87271e3235fc3a2402f805e011e30c8eac805f3a0c38b802f0732196c088869308461a8c78c8727008e04a63328a73277a2a12023c6e90e4e1a8c44288250eba44f443c88af15a229c45418ad91566240448288f902524dc40938047041e413c7f08ac9077e36d499488d709160d9c1b4868b09ba238a211ca5b0cca29721ccce830732108c5308add29ae29da211c6a31b79102e2b385ec87333a0c1cc8add15c22a2453b93f708450f4e0518b76873300bc7418f19242e222c7698dbd130e1e3c39083bf0b4a16c45cb8aae805f3a0c017839887531eb47ff4399a6c60e6432d81f31e3241fa1ccd363179e0e6453e90e50fe636443dc8795189d0e665e78719111a3b6c4898f190fa21c9c3e08adc86ff3cec5cc41098bce155a017c7171d060ea40178335124e1404084837f0c16182439b81e3073104261d4802f137e106c0848717066a3a0c45b87b9191231746f2813f1f5a463c73488710a4e55443f08bc313aa2e0a084ce83083604fc38b8335116a3ec4743890313f618ac1088f44805f3a0c1d4840b083600bc9c285d90bba04241e98d3b01360074015801929f6050c1c98e4c82134e142ee920f0e6e140435b839b057e0e34084809b0c0100be38b811116221ee422b85d90bba148430584d70a0a123401789f9016d20e635d8d3b01360064a7d86019072477a246c561180a2cc45c18c3118b64fdc051848c8a43167430086bb0f720b5c0178d3a88af18143048bc90b3a13cc3dc802f08ae05646bc855688af1cdc69d80e50d6a0afc1cd402f805a0074015802f131a3c240448ac088170ea474187170816483c9c285010e6e17642ee84571a7604241cd8ebb0d6d115e04d801d005602640a18cf882134e142ee85d90a0234ec4fc80830212115ca6985208817044420590a08b2f026c04f859693f30d6c69d8b14937f16cc69949278222102c83047f38fe62bca45bc9270aca27fc51589f887530ea41df8bcf1d0622dc4df8c2903e6439453e8af3266218d45c8821114b92bce3dc8adc94fb249c38d855d111a0c4c59087d91c964dc45c749bf87523a0c1fb83bf0a02483c61187370b3a4e142e085d9137e243469d92a2937f2f3c74189bf14fa4b4443493310c6a1ee49fb8b9a94fb1ee45e68c6518b63cd45cc49bf964a0ccc4df8d3b212d22de1d483bf1d0622dc6148b1d0cb63c7c44687d9106e2c9c579866514fa29749b98a72964f249c6df8c4a963b30a445acbcf0e32223443487d9106e22d4579933120862efc5bf937316592bce58e8c1a916b1c644468837124e22d461a8685164d22de1fb88b70a02483c61195330fb6531467c43a99d060fdc79e83bf07522bcc1fb8f3d26c62cd432d8b5320fd2cd61df8bd687533a0c1fb83bf1e7a0ea4579cbcf03e6439457943a99d060fdc79e93630752196c3938b531bf52bce9b18b35124e2bcc2ae8b2118712cd659a855d0f722b1259ac3130c6a1ee463543a986b6343461f8bcf0e323a0c1fb8f3d077e0ea4489cedb155a226453443a995e6223437489130f720ea462d4af38d06249c3438b3511322bca79ec5010b663cf2740c1610ec1230e34488c29b6f3bf431f841507c508ee286823a9aeb16e46d58f52989b184c33f8db71299244e41b891297df2fbc5c1933b189914c629888b5045d290e1978d748adb159c2b68a4287c70fd41f18e809bcf056c7918de7031d1d1e197874692bb04c44ae45258a1a3efca5f85249ea73f344d7850d0a4b08c42924f47865e0e7a791c15b03150b461688ace861f0c3c4ca4db38de639721d7c3af1b652f5e20d871f1e46223441b8bd69e8b1ee453b4f4386e6228c96d91d49e830b8c1a14f3b826a25764ae90950e3123661af82d305f624244e582551ac6269c066930f11b13cd62858cb3826a32cc45f4b578ec62d5a795c69912992bc62b38af09e4f1e245344f2586be40a2791c7b920fa3c863958a9a9cdb0d847364ee1835e3d3258ec6c70a522c7215cc35d04b60ae244dc89b14190beea54805905f52f5e3978c6f0a52)) (q (ReplayFast.packedGroup 6 0x302c27e42cf803219ac31186c1041e00643938fa5041e13ec094c62317f6108c775812880330b3c37a80191de6083a167c01905c6083c34f820f12e60b4c167825b1cfe17548f980ab0ab21a6c2778e54859f083c167835f12e60bf419e913707061bf41bc438397963cec5e14379a26e0cf438d888d0fb20de479d88bf17950de63f687d9283a2fbc1068ee485fb16dc23991470dae1b542c98d6b2636077434e829b07f6129a171c2e300310ade1bc82b685c70d7c107833d12e60b4c34f8e6520b22d445c182cf172a157438d888d106e0b8c5af825b0f5e39fc2ea91f3171a02ac15d855916d61a6c27886b685c71fb4375876305c618945c691470dae1b5496a80b9032609141a142cf8d3e25cc1af85bb09f61ce472a86d90daa1a743c789951b1e4c9200cc2fd0032083c1c1833d0bbe4fdc47a4019841e0bf400c82cf07071c341c142cf867a2e5482c8af90a3616ac34287448033083c9da8019067a176c1678af90d0a146c9da87451cee0fe426c8697077e4efc5cd42fd867a0bf43328417067a17aca6b87d0882f105c2f58b951706157438f888d0cda2be4396892e8cdb2e542ae86a285fb199417e8019067a083ca6b866d0fa34dbc59845dfa9ae2c1217ec33d0cca006410784170bbe1bf417e866d8d323b5416542fd972a2d7c57c8b830aba0bf22efcae5168e2d0c5a486850e5619b2167d32509f616ec34c930f2902177c76a82cf01c91f06401927287f313ec1fc87690b763b5435b84a308d634ea3dbd3291186231a3d7c473019623f4370890e8f1f096c73a8e8b23e60dd235fcb0115fa2bfc2ae86bd9b2a367a19ec665041e485c44687270dd60cf41af8e3f0d7a1afc89b88788d7f083c19e835f0d7a38fc1698665242e22343f687d90e5e1afc3c788f5041a272c6908245297a22fc547478f85a6485c44590d7041e1c5c3c787af177617649948a410d1213dc72a47af8e2e371c79d478f977222645e246bf841e0d7c35e8e3f14da364490b82d31116435c2ec8a6e8d7b451c36b86d5076d0cf63329217111a1c9c10786eb067a21e435e86c30b564eea35ed217111a21a45c284170a1e0edc9da8b3d09b10cf690b888d0fda1f6410786850d7a293447a88f9067a04d49da8a548d7b1a1452546ad835e4212332cee9041d17b628783b7a6363ddc3449416867b293ca5e8891048a064c0cd86551841083e311820e85770f246b9420f8576083c3328025076e2ad2107c5ed067a083a1dbc697291e087a19ec6fd0d5a0092107c20f0bda0aec0128baf181e0cf477d94bb0d2e087c5658e5511321f345d58023273e0eda19ec20d17661bec44c845723c24d545d58afb05b20b74445836f173e435c5d68d311cea28dc5db420f841e0aec012866b0cca087ca4784dd0d2e300a107c025067a3beca5d8697043e2b2c1af82d3041e395412a87cd1d3a3ac401183b7132a16cc69185d71b324d9a19ec5ed0576009410686c3004a083447a8025041a2ecc57d9355091a223435e930a83ab075419e45ed94d20aee15d85ed0f5e19ac33285b10d06009410686e9043e1afc3c78727217d17b63d78665004a17b410f47af8b621a0c012820d08ad176e54b85db20b11eb672280ca8f2b117c122867e8e9b04d417b862b21011c8630c8e8c8d83196c78e8aaa8d7f29ec62c8a848bff22542b385fe8d7b04d45d546a58dd2389c35f86bd122d0bce2d8868305e51a8e6a28a768d27135c4d5451b8dea1ca43958b8d0a362d7a305cd871aa50ab60ad8a43055a379c989860a8d17135441c46018e2e28fc33588bc829b3bf40a6410982b204222f4c50f1cbd0c9e01983268bab187c72844e39ae224e224dc3471c01122e3808d2a883703e487f4395874a138a1c1c84f19450da64fd868512050cee24d832c804b009415dcbdd21861a6416982cf05ae1acc75883830e9a488c36f86d31a9e17a47be82ba85a3158479d42b784b6321c7ae420f92e6523c3528995128a14149a3402f9a760e6a012c025041e3a0c017878f056e1a8c741868b0cca012c374948f0d121a5c300420f9d0600bc012878f1d0600bc012868b056e012c1078ad1152a2a0c19f836f1591083e74182b7041e353456842b7804a00bc741871709ba523c34b8110804b0cec01293a5056e083c01782d313963484122836906de2ae434182d115350da6562889915ad0cee10780250d2600bc24682b706be3a0c1698c0515722a6c5628963079a04d479d89ef08ce15847a38acf1e7a02da15bc025041e00bc74182b718d64e8c16989cb1212348412280a117ea226462d836f18ca066c70887ef0fe2223c3d0884d0e3e1c6c0de86c10bea21fa15bc0251d063104017820f06be0b4c4e589091f26348412a8c5b0b5a0da47a389950f321c841c681df031100960129217111a1fb4107802f1d061c5c4e58245056e4c6419a94f7072a0cec1b785d50d06122a19dc41b06750e561ca836f242e22343f687d90f2a4834708812d24591e5650d8bf317c62fc215bc025056e175635187b8856f0adc349802f139609140129217111a1fb4107868306760dbc245ca8d26762aba19dd217111a1f6437c8aad29061fa215bc693004a485c44687ed1d06083c01789091396091412a9319065e1c8446c8fe1091622645f594bd1779009690b888d0fb2083c01782b70676175424686f90f2a) (q (ReplayFast.packedGroup 6 0x27c00d9309016611e406880e10d5902ce00d86bb2612027c37982170b220cec05989390c22017c74691730d2e503a059c33b0162083410b85890b22165474c82c100361bcc977819f268e0b5c4b38fb32a3e1e1435984050d1219c419186390dce062c1df92b710fa390483d86f726c60f4c059887f050a1abc13c4285942e27c43508a0884f3001c93a8f0c833f085c2c486f312ce0cec9cf820d042e1624160801b013e1bcc24386b3050a133c33886391e964bdc3c58fb31a7610140cf8279031e04ea13cc1871c8210bc06e8a1d13ee281c3778278890f085c2c490288677006c31d86710d650a8636d86e3067651a210bc6130c76184c10b87370c0e3b5a10bd3090036027c31c805f1046133c30394c717f6239c69d8db3042e507c00d930900be383405881c308424bbc95c89b7256e21f419a8d7720aa40547f18e1920a20a8401d84b31c41085e04f8823099e34eca6388e70f9e1bcc39c801b2612161c2ca8c3f0c0e1a2431c805f077e3a6410b431987f2292210bd3471c1a0874888887d0dee1e14058820d283e4adc19a8dcd07a6085c243848b0c9e0c64357c64921a22e82327c31924e9122e72080b2890f121c5ae8365169d121e1c18f1f20fe2234343883716da3cdc5044217866a27ec24589d3000e085c327907f24ea121c575464f8d5e2c0a1e9cd8507a620fc57c8b310c9e122a1e9cd85000e0f4c41f83f924e920fe524943e9047006c35946078bce133404f8d3a8baf16cc2c786068b2b006c3598671099e18e472486bb013e1acc2d984cf0c0e175c69d401b8c26404400d85010a0a52bca898b0b1d61102e4f689dd139a276200dd011081611342618e49003616549bd46dda5721ad22cac40b0a06184c808844d1d06130c724801b013e208c0fe894d162e1ac42ca81d90aad165636e85950e6e0e6a411c44d013e262ca898bff02be155a205d01109861bcc3098e831c9252bc287801b1266102c36f93eb104600c40fe8e130349208e309901109863924a57850f003624cc2da8bd888171b9c88881211315006e309809f1112006ca898d6e8037130c8088e490c26227ca57904f11420eb404f8e8300361bdc0938e9910fa22246ec805f041a160c1df85c10de6397420586b50d1240a41af883f10462bdc3ab8af8907f208c5788af690470bdc3eb90d70e7e2982245ca0313e627c424589f48817049c10686b508161a2441182f70fae435c39f8c45187a2edc2b38d1890472ddc5ba8b710ace1d5a205c127041a135c22f86b50d1222a417b93a1107e208c41290d710c61cfc5ce840b172922a63ee87d7104a435c41f873f2749228680883ad0c26227ca57809f1d06006c37b81271d3221f4444820d0b060efc2e0845f01ba2284344902906be22a437782f70fae435c39f8c0702a22c6a454c0dd16d22d8457486e902a122866ec86b4913f2224309809f2a262ffa448c0f100f9222626190110bce3922442c113246e206a3a9c04b08ad06ee6308c49147607ac0dd44f189e21ab20fcc4470ea607e2441c6ef1ac921fe4df831888d308342344871866a4c62234c469004921be2a1854b2221213e2a3854122211ede446888b1092435c3db4195831e06544ef4839895e11f48d447f3808201dca4480f11ec105e669a81790fe6242c0bb8d388fe705e46928d288527095414947f1803e3aba3f7c5af13c5085606782148a27144c29d47e980c601a46bd478d846204ec723878c8fab3f9c25e8fee8fa3012c7c5474b86c2080a1f6c3ed07ba1d2c4604351a60251341a847638e2a391c74080368e9705843138a2f04791d1637091710a251c4e2db933e8c4f1c54313414988e650b2059ca01145a04fc14180b302911b1e7a58e571ff51b169598b168d83184c29646bf8c7218ec02f808e8c17182c5cc43e187c20fcc723460b826a316a156c2ad0c16528a356c29b0d65082637582088d5716ac56a46a3826a2b0a34fc135165d1a2e3898efb0f7e549a291c6eb0a4519b6286889f1b4d19963938f208a37146c4eb462785d251ca105c0d108da304c10546258462144230fcb3703d628022efc0e5053646dc10545db8e4e2222291c5230d8a1b1c43786328bab2c5c14d825d1e0e19e22bec5b1186515662d289e48a3708444ec44fd820e2f4a27ac1050955129e14d8eec88e31a649878e430e96078c1fd4423808e044220bc6190d564f6a112c22503fa4a0a1ecc47107b2187c1de43f9947241321f2c37910350e0e50585650ad62dea1bcc0352389081e38b8c2b040d0d8e10f8024867b11cc1b142e38b8a1ab42be42cf8336228213ac35f05f908ae4418c2d115507d63758685042209d2094c60f1be502de2e088ac80330064335890d041e188c09482d3268e4a4427784ff016e0dd4829412998220064335820f0c4608ac09493b51e5a02da094c0190cd6083c311812905c62aaa094c727059e0064486820f067a04a4393866b0e2e07d41bc8b6316264ef452043798cd607d478f907f111a225434286270fb220dc42488650d7e4dc4574433d86b616dc45c84730dae1b546ab8f772636544c1fd868a859f0064335820f0c4602dc16782e389ee2fec32d42cf803219ac31180b70e4e0b3c094c20f09ee04a2167c0190cd6188c05b820f08e616dc27b8dc28457083c00c866b0c4616ec16786f512ce02dc27a83e50456) (ReplayFast.packedGroup 6 0x3fac25984bb01ce0344060882d10aa138423d847f090a3fa47f284a51c91030601d84bb23ce06ca014cff31eb601a425d80a51fd600a47ff882d10520304428868d00f1030625d91d72ad500a67ad8091014a3fac25d841a802f010c7f38fef002e3fa407e8d61014a3fac7f780c100523f92060c8391056207459940299fd20e9c7ad81cb01fe3f7c03480a51fd612cc25d80e700523f6c4c786ec805301647f480fd014a3fac0608029050250b411040299ac200a47d140c1874e02947f584b30976489200bc0a51fd612cc25d80e709ce3d6c03480a51fd612cc25d882d1052475c0768d41002d010e7f7819500863fa40608e0b01db03fc07640c19fde06540218fe90182358408180ed9fbe0a7c14c80ed1fe503060218fe9018202947f584b30976039c2bc876b0eea214441988608af33d6c01d84bb0365010e0528feb096612ec303882d1056479c40e877700863f7c07f81031c163d6c6b0803b03670ed47f64043897602947f58cdd053a0a7c14c8fe31fe63f6c0d98e0b08fe010c7d181fd0af23f9402f89bd1ac218cc327c5e31eb515e66a885770af201b478d463381a203241d5844f006e107c88f864d282906ce7ed84bb014a3fac66e80fd1ac23d6c7f88bf7102a37240b3875f1f4639cc14081b28c0f12ec0528feb01ce138423f8e0b01fe55c47ef4195814a3fac7f784b3032a382c07e85e11ac23d6c0528feb0976039c1618063105a20a48f38017000601da2f0c4bb014a3fac07384e6832b3d6c7f781cb012202947f584b30976039c2f088670f0220a42bb84e108f611fc0ca45e1814a182447d44bb814a3fac7f6844388863fc2216ce7301b63fa20cad0fd1fd104162168ff0814b04040828e0b1ac212ec50681051ac202947f6811988923fc2052cf5b0202382c05285e281b706c478d811501b502960528118829706c47c48f1a81db19d47ed40a58ee61f4c0528ff30202382c0838fdf0cea03b47ed41198eda1ddc0828d610202382c0838fdf1fd24a5c7f38119089a3f9424087c324be010c13182670c463e8c4668fda82333fa494b8fe7014a3fcc66e814b0066045c08c85e082973d6c0808e0b019a06540d8814b1e3506560828fed1eb6065455185490bab17d47f744f99e36042c7c444ed92de19d47f444bb820a35847ad82c382f63fb2052cfed05863f940838fdf053e04146b080630202382c01d80911eb6039c21f83b50ed602947f784c10396219a052c1050202382c7ad82c31fca358401d843f076a0294067c1b11e3502963b687770ed60b0c7f281071fbe0a7c0828d6100c60404705803b01223d6c07380cf1bf2219c7f181c71d8a046c052848112d23fa2052c0a504ce4b1c7ed40cf819a033c06484bf09763f9c7f489c90b1e13b427c8c150e16443a161c1071fbe0a7c0828d6100c60404705803b01223d6c0738cdd0baa3f9c25f8fed08660ed43b58773101a37e443387d31fc6072c0e281c71fde3c6c76286071f4609c41614607823604140648607021e1c5418b886f1d49181e08d80c90a96150c20483a11035178e0db8e728bab113406883ab223e43dc34489c68b2b3d6c6b0875f02ea4b047394591905238ba2c3cca70e7116161fd838e8a5f083474144cf82d6226a264c46d256a3e12256d4830fae211c3f58d9d1d663842245c2d306be4d1ca4784c906ea040473e41a383463b62243cbff268d053630985b708e614540a68c0088030bd49ad87df0c6620f4297437f865e4c621b4c131095a10021a8c90300320a0a12ec7030dfe2f42127c03d1f2907d62c789fc83a707ac65a41bb809600620cfc095049d01fe34f8af6805f228c0c9899304ba097c172950929ee0dcc1ad9157080e0f4c10f802f08be19d40cf8351073634ec0d0874700fe012c0128e3f264a44dc0e9831306fe485c446888f0f3a212c61081ba83a704fc025821f03ea074c7358d8506d21ee20faccdb1eb239c439c81b70932382203fc19f13260974451835b06e600bc33a839b0e8e0b9420383510cee53dc1e9821f04be09148ab94b500fe074c41d813f050639c203fc2c1199e334439c859d0b124b6c0fa90e1092201fa0fac3b921fa40120e9c33705f207d40e94351aa120d6c7d48d431a763c520fac2ab0982352c39e869083a70aac19b82f919ae1ce42c492db1d86074c1b587ff100207d425f84b51f8a3f4c24890fc83eb0aac172868f0c820d448ea419f805e228c07084cb099a11d40cf407f9eaa3ee47da85f717262cdc0fa8c68805f0d6c4c9825f05ca52ec1a894f707a6087c451837322ae0cdc17c802f0daa1b6c339807f0e720cb419792db0aee531c8a38585027e0094a5a82831cd639c47378d4b0bc63f02017c35b05ca542445183730cf21a6c24381a1005d121e1ad899304be0b94a5d83511e850f4ea7b942d132619d4a7b806106b640a4451858909160b94a84837307a60774243448b81a23b5423c448786b640a4451858929ee018430982e52a120dcc1e980e108f23ef44c98675264a3a4a1e9c6130baa02ca1bfcde506320dfc62d433b871e23a460a42fb83c6365a15cc61304b618fc15c80b905f50c0638083010fce2202191c8370fb232c42d7874c850b04b40f5947e84f30d6c12d82d3139639fc5ea8f1306f2015c10082eb225a186c745878f1e61085e02593c0833f4b6c3da90048167))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c16d830082ef052c7f6811d1fd610ac077851f014a28842b7817f108a3cbc6b04173a57a3b12077c4211fda04747f5851f014a000c7f8890d02e63cb439280af1c1603bc2098d1f034a21143b88a351ac2113c5cb8f5b0bf20e1c0bb41a5814a33742b785710be600944278fee81df3fac0018f2d015e382c07784211fda147c0528fe709623d6c2fc856f108608ca0bbc79921fa386c61d8c390096083a0b9c11d1e5a05cc7f68feb0a3e000ca0580031ac6382c21080a5089e358451a8771108a052c2b741739fda3fac0528fe5172e115487e8fe908fa28a40a5c5f91eb50476001811d02e63f940a58fe9074a05dc65c94271fde3f9c28f80a51fda10941dd8f5a82ef05cc0a58fe908423f941d2851f014a33843bd8e0b008a12041e78805101620343ba896f146a3f9c2288d6082973fb408e80030986141c0b9851f172e11e41dc90fd00660e8429b877b1c163f9c21080a51eb60eec0a58fee82e704740018533104e05cc2108ff102ee43b426181950bce24cc0ec90f8832b24347f3800301ca0a6c14b8ff30c8612fc9a8417782e6114c6b0811d0006209c7f38fed00ba3fa4052810f1f06382a0b9c11d0006209c7f38fed00ba02949f582151d623fa47c18e0b021e02246b0411d823a3f9c4b2848f297643da08ec9651fda029424e848f1c163fa408e815d02fe43ba08ec48f1fd23d6c7f6847b0a3e3b1408e83a7014a30441dd896f1b8a3fbc4098577098e17bc88d81dd02e34af478d415d821e358208ec4311fe1043e21980e7874e12dc9128a34814b02947ad40c9932e0f92052c16700060b0c6b080a51d8a05a48c08e72814b0b0c6b080031fda05dc0428e72807f04ec02a81b11c15005e23f84e08007032406680170dbe3d6c01f8e0b01fa3584001816702ea165473980550f19000e01f8e0b01fa35840018fef1eb602947f584bb112205743ba403f808639cc7ad803f019a031e0d88194808706dc7ad403f807e3c6c02180c11c15010e0018017007e24cc78d8f5b035e39cc08b9530807f02947f580031fde12cc00b80cd02420d2c0d28fe3069e0b940eb8fdb007e382c07e80ff1ac23f7c7ad8c670bee1eac4bb81670b2900fe00b8121019a06941a78fdb012a0d2c7f182a300063fbc0eb80a51fd6039c0218d611eb617dc01f81b703da39cc0b3804f25fd010e0528feb00063fbc25984bb007656a201fc0031fde02947f584bb075100a60db81f48007005c0528feb00523f94001803f1ac252243b58775101a46e441981e91fce15247f68ec5257a3c6c0908f5b0bf220e47c48fe8807f000c0148fe5097602947f5810301fa00fc7ef8e0b1eb63f9c04884850a923fb476285f900ca071c0db87651ce63fcc02780430ef2471c42192bd0ade3c6c28f8d0a8087005c36f80a51fd6337406381b104ce3c6c7ed849b0289000e0018f5b007e3f9c2a48fed02e23b1201fc0291fca03f40218e0a8007059c0148fe5002e02947f58d61007e3f9c258875f023a38ac7f683171a2a3f8c0018e0a807f15240b94029814a3fac01f84b1095e3f9c7f485491d8a00a42168d6102e63d6c6b0810f0ed646e445292bd09f1043e6b084bb112100a60528feb007e12c47f385491d8a3fb407382b51ac200a47ad91c70bf21ea4696403f9fda00fc15a8d61021e05ec7ad42b5802e1b7c37284bb014a3fac064810300a63f7c7ad85f9094a15541d5844f1c66391ca2591770c821cec3a482b51fe512967ad80fd1c16005c36f86e5062e04742a4940d02fe178a087c03f002e12ec0528feb1ac23d6c2fc84a51d8a0c5c08e8549021e3f9c02e8f2f108a15bc28f8142894b02947f58f5b00521e444198e2e80533d6c0e384bb014a3fac07388a5000a00a201fcf5b1fc600fc6b0842d82060e7201fc1c90006382c25d80a51fd6039c01d80291fd9000e25d80a51fd6039c07e80ff1ac23f7c7ad81c91fda00a400184a4805317e40bd91e90769005e0528feb002e00a466e84b5096212bc7f98fe71fd215042a3899e80533fb40148d611eb605ec0528feb0bf23e542168fe51eb600a46b08017014a3fac0648cdd000a00f401f8e731f46139c7f385cf1d8a152c2a1888489cf3d6c0148d611fda005c25d80e70a923b140e38e84894b018c6fc8590885b3fb40148d611eb605ec0528feb0bf212ec3f987710eea1eac41985e1018625da20dc4af1fd107d606d8e7280533fb400b84bb014a3fac07380cd01fa382c7ad85f900523f9424281b7036239cc78d80db004e06ce7f48577095e1f046a840ed8a923b12014c0291fce040c00b80a519ba0eac227944b0a82194c35c402981fa382c7ad8fed002e02947f580ed1fca00a423d847f1fd20eb40fa80ce805302947f58f5b1fda005c58c882b103a03f47058f5b036e39cc0668029036215dc0cac0271e3503b67ad80fd1c1602947f584851e222c62021c0a502061ae403480a51fd612c424281951fc612ec07380ed1dbe17c402184e0832b3d6c0818fdf012212ec0528feb01ce0a740e4926c81db02947f58485097615dc0608f1b0b1e37147f440c183623d6a021c82d23ae07a2014c0cd036e2e2c2164017802e02947f58fef0be63fb200bcfef00863f9c00b8e0b1eb6024403480a51fd612ec20d8029014a3fac25984bb018235840818fdf05323f6c2f0882d23ae13b2060c1cb014a) (ReplayFast.packedGroup 6 0x1400184d103ba3e241b8802701ca3fa48c48577052e025c09f8f5b031e071c027808908a23fac25780f92655005e02083b4802b001400a80111aa5005600a8e0b002e03bc7624017828e000c00a8e0b2376100c0088fe5000a029466e85570ba617741af802721f63c6c0f48fea802b005400280110142385200acfed014a000c0578e0b002a3fa400b8ec51be2057200bc0151fd212dc00180af1c1600447f28481008a0e8c7f68425000a17c40528e9b01ce371440788131ac215dc403911b108a46041e892bd0ae63c6c00c8115004e055c0d54015800602bc7058403002e3b1400a87d51eb606c4a6f8f1a802f3fb40088fe5084a02946f88d61146a1dac40689851fde07840148f5a802b3fb40088fe5084a00142f880a51d36204c88d8845257a15cc78d8025022a3ada008c005002a16cc00d8fe70022005c7f490ed0b061822008c01b1fce3fb4215843300223faa00dc0150a6a0304a994017800600547638e0b000a3fb42f884b7074e005c6b080851d8a3d6c20480eb2a8a204a00bc003002a3b1c7058fed014a043a00ac0151fd6005c7f38fed21ea358421980151fd643d46b089a71c1601740528a350ed61dc48dc88450036147c0a18113022a05c4762401b9fda00142f880a50add005600b8fe71fda029400184b1085600ec416882923ce006c7f480871c1628d46b080851d8a3d6c0e38014810f125c057403b802e3f9c7f68cbb1eb5006e7f6842b2a09005e02e8fed000a17c405280030182006c6b0844f010e54cc0bf851f1d8a005c7f5860902ee15bc4208c230ba646e40138170802f006c6b0844f00ba000c043817f018254cc00280cf1c163d6c00b8d551f4a1774063401b800a006c7f584fb002f0304a99853321ee1c4402e87f72052005c271401b819e382c01d80c11fda00142f880a5003611ec23f8fe921fa3e5425985d31fdd006e0528fed088a28d43ba883301d200142f884e1096612bc7f78fe91f12006a067cfed014a269c7f5810b1ac203d422280cf0295042e02e8003089e0222060c0050be20294001810b022604547628f1b039a030470580af134e3fac06d91e50f2220cc0a594dd1ac1052e4d38feb000602bc7f680050be203d4222800881b70294210844f1ac203d400480cf905a479c03e40c1822a006e0608f1a802343d46b0400988f6125c20d84e0800b001400480030022124c0574011841e00240088d6108a2000c0428557002235847ad8009041e11447f88e0b000a130c210819503ba033a008ce0b0022045478d820f0842029451a876b2372044c0b940118012006c7f2820f00223adc7f884211c163e8c31484f7004a541a002c00501b6382a077c1132a6100167f8890d00060014042801b041e11646b08fe51fd20e940048421014a28d407484810ed64c84930880304c6188c3148fa300b608847ad8fdb0362099c2068f1b1fbe3fcc0ec82b3114d036e02a801124b600167f4801b1fca083c2108ff11fda001402a804f00b6382c6b08fa30c52497a002cec51fd2036c052820f084200242288fe712de204c88d92bd1e36006c7f28f5b038e344c8f282f9000a03bc09ec47b09021e6470540ef841e10844b78813108a203c403801b1fca0e940528dc507a215dc00c80270ae607742ea40db9d8a006c7f2820f084200440528d61008201e43b591b9257a069203ccd61014a01ea00dc009041e108400880a500ba114c2268d611fce006c03c8fe8803735847f38fed01de3fc41d684c307fe006c81c819480f3269c0738e0a80133fac7f6814b0011005e4868ff0801301e47f28fed1fd6083c21080a500063d6c004844f010a3f9c76284b1038e00544148cba802b20348dc8409002a4792004cfeb1eb603e409e8fef00f23f9402e8fed041e10840528d610012382c0d38a35031e1dd40f0883301b63fa42578016801303e400180af08f6125c7f484af09c220b441591e7103a0ed40048464827b3d6c7f585c100f23f9402e820f0842004405280f9029e3b140d9813d0aae3c6c2278233257906ce2e0818f089e155a0d3c011027a033a0a7cfeb1fda17cc1078421000602146b08fff0396029441787ab12ed01e67f68feb041e1084052800303663fbc2f984b31eb601e476280851ac252243ba883304e646a203cc1cb01f212cc2f980a5060201e42e68577029e3c6c95e879110660b0a0a7c0a5022a09cc0d384e103b620b46ff8fe3238e0d9c0a7430181f2215c41782c384e613820d9cf5b077e083c00181b31d8a021450a41b39fd63fb42fc80f9041e108413982c31e3604540ee8f890366069a161cfeb04e6083c7f685f901f2108415ac0a5257a1e4441984e883d3372c0f44273800611ec24280af1c1508ce6b080a51521083e00887251fda2d8c09380110e4a3fb466f820f26322c4c001878523763e8c1398e0a841f288c5fe911327c20b648af8a4083eb0c846b041a59a163c6a08eca352a62382a077c0a5093a123c705810f1fd10046052811d1fd63fb4077801102ee06940fa818f144107d608e8feb02963fb20d2c0ef00060c820bbc003086e11147f28d6100ba0222008cfed023a3fac2218fed023a3fac0088fe70a3e02942a48fef0be615bc4218c8f1eb500467f6811d1fd605dc2868fed023a3fac215840301de3b142ab85550b821c543868f5b0bf200445b28c1f174e)) (q (ReplayFast.packedGroup 6 0x3fac2fb80f9097211f4270882d23ae2842004c82d0011009e01e801b1fd2009c7f280150972072c04b80051ce63fb40678d61035e3c6c0218577008a4b6c014404580363fa404b80271fca005425c81cb007a033c6b080051ce6149c1d280a5084211441dd8fe680873fb400d8fe9002a009c7f280970972072c01e80cf1ac20e941d88853103a04f4231403d8176009c01e8d61008635847f28015000a39cc0528fed032217d4293843f1442035450f4043800a39cc0138fe500920054052842100ee1dc44228fed0bea488201ec03d1d8a010c7ef80451fb60a943588ff2808b00f476280431fbe001473981b704fa382a021c003053a0a6414f8fe31fb63fcc04e876e807b009c7f280051ce60054648803d1ac200fc70589b3000a39cc086801b1fd212e4052842108a2010c7f3403da2361dc405d80271fca029403a4027800a031c739401580363fa40028e731fde3fb400a84b7095e3f9c7f58027009a358401e83b50ed646e42a48044809b3fbc00d8fe9002a12dc7f384af1fd611442a48029800a39cc0c58f0b0109009e7f680050232358401380291fc9009e02790ee802b3fb400a81191ac2039c03c4015810e3fcc0608fe303923fb47f7801b1fd2025c0028e73000600546b0803d01e202c415180271cb100560438ff301823f8c7f780051ce6000c0758065009a0a8c72c81dd002901967f780691fce019407640eb81f203dc075404d9fde021c7f984d501823f8c0e4801b1fd2025c0028e7300061e0c3e9803f1c16026402681af015a3c6c13181dd01ca0acc1638fde81d73f7c3588fea8163018c077408780f202c47f28fed1fde03ac07d8d61010e03d207dc44501e903ae0608fe3055607247f6801b1fd2025c0028e7301d63584031803d01e203be8bd83b481d702c47f280c11fc60aac7f68fef000a03ac7f3806901de03d64d38fea81df006c7f48097000603e42fc8ea9106600260048d6281d7113c2a48da2816303047f182ab03923fb400d8fe9012e00147398527019e358405880651d8a06dc70580e701de006c7f483a5000a39cc02483cf100a200c2318577035e4b6c78d40b180363fa404b8fed01823f8c0e482ab019e35840028e7301620214073c421136502c600d8fe9012e3fb40608fe303920aac0678d61000a39cc29383bf1fde039c07c80eb01ee3fac7058fdf1fe202c4402880d0ffa3f9c228878b14f23e8c31f853f2a2d02c600d8fe9074a001473985270092089c1e7862908f602c47d140e780363fa404b81c90556033c6b083a5000a39cc293804923b2202409e83ce819f018c21f80f122f6005a060cfed1fde006c7f480051ce6000c0f180c1098e365c7ed80cf1fca012429383a501ce35840c88063087e03c400b876b0eda479c4018807079e120470580991ab23fcc0cf8fd7038a071c2bb8f1b1d8a06b408d83851c55039e0028e731fde039c7f987550109039e7f781e3000603042638d9701cd03be23d879881cf006c344867c819f001473980c1018f269c04240c19fda001473980a51fd617e4060824f1ac103067f68feb00063fbc01f8e0b013235647f9808701f217e40608fe700363fa41d38ff123b6475c4168cba8183000c04c8d591fe6078c00d8fe909a2039414b82b11fbe03ec418839510b63f9434783ab089e3812043cfed000a10842158f0b009e3f9a042c1b71c1501e601f8e0a80eb49047f84043933a1e4440b8e9a80370014739801b00ea382c04f800300863fbc266858f03ba03947c481a90062007c09080ad1cea094c1ae8d59056223745ea404380ea382c22f80791fd6010c0268fed0be612cc04f80051ce60294001879908f6125c7f280490a4e10dc04284e1105a475c8e38809108626144b883cf07ae15d47f38ec50742006426584050a9a391c192408580f23fac07c8f5a8087358407a804280f301d4705845f092601e47f787991ac2010c0788f5a80f3163c4a74075800a193a021cfed1fd200147398d61007a02940218e951fd5010e2e08fed000a39cc6b0803d014a000c26180750086141c21080770ed620348dc89711d8a01e44138fe70faa3fc40ca840f0386077c32188111fc619d415140799fda001473980a51fca149c4c28fe721fa413c7ad81910bea28c2021c0051ce6124c0218e0a80eb13ec2f88fed000a39cc6b0803d014a01d43b8884500f249147f24079800a43b48278501295e184c1fb404f8a92062a022cc911d8900fe00285e280771aec3c5863a804f001473981dd00373d6c00ac1af1e350046a449255107100160088005002a354c00d8ec5022600447f28fed1be2358421f8026802b006c76280111fca3fb400285f1014a1dc44228d531be2358421f85730022006c7628005002a3f9c6a9854902263adc9928024803700447f280a50036045478d803b007e3584020832b00f100fe00d803f000a00447ad8feb01f23f94139803b022a3c6c2f882b4807f006c08b8033003e00ac01880151fce337428b90f0807700447f28fed005310f47f8401b80223f947f680030036108421f81f48037051c008800500363c6c0148d61009e354c0a140299eb601cc0c7803e804f029408e401b80363fb40a380151fce00447f280050be202940018f5b0c12009c6b0818f002e1dc4422856f0a3e04fa013c04f2739006e04d814700ca00547f380111fca) (q (ReplayFast.packedGroup 6 0x187411b41238b42519208ec2bf186d04662d78cb2822f081c782411599c2288a087c4211d6903be2d393de81bb04d4285819b104224a442c40d990fa0362024c2e500920e5a06cc10f1552299c012820d022a2a9406e8a8b219e1f5c86b87eb022e012c53d86fd01de2aac1b294bd01b21d0208bca67219e1f8444b941311ea1c6c5558a7b0df61aa455340dd822a2a94554810f004a083454e86e901ba404430983bf00be03e45288219224a1eb208acaa9021e299c012820d003230440258aab282600bc545410f9552299c087804b14f600640238aa5009a404474183ef041a514c868410f9dea299c5549217111a1f640878aa5009a2a8c44c8a9f276a0434545410f9552299c90b888b21ae535c528835f05a64a0455188eb1c7e0bf454f8aa10aba1762086c52f219d042e025921682130b4c1ae825b02120bac5ea4109891639d2058c0b11d0504164ca8c19020a042416994e512e640449a390f7291e35646af4109a91e4d1c4b9821527d6265434c848b071904160f2901081ff2ff41688abc81f73cac2f58e831d320e0495940f982461e540a840f58c265124030847901c6034407086c481df3cac1228e6d1d3103b602482b8811b3c2c046947709e903ae1af82d3160e4d1a074c52f26e1039e682842919fd036e2d982c91a7903562dd8eb8819f00bc00c40cb880e0062063d4550c7502b630a863c809b031c309804d0de616ec39c80cb0512487c07f863d07e602b2065c04d264a13ec30991670b763bf426480cb0bba0392065c2d7018f4a0402640c18b621a1c3ae40bb833612b2026c613009a02ec30980c128b6013477e80c7213e068427e85d6818f3bf406580d101c213cc35640c1809a184c4e280c116ce031c065d30908f1031e3098efd0de6348c84f81a1068e2c5a060c04d0c2602ee065942c809b184c31c86130c7602ec30980c10ba6154428a804c818302c434d86132a26029c05d8c271dfa313495c827f0d7614140729039073502ee3098e83254618e479e92b9189902c636e894c814f516478140a594c629341088a8280f3379456e404f809e01e2043d4b51999021628d89e880f70dd470940798b6e11cc799865505fe0c7433f867d03460684370869d05360fec2c980a70675013e239804e80cb16bc79d404f8b6e013c39c83472585013e2db86d71a92164c0278065071d01de1238cd4809f1b5c2db85931a92013c032c4ef09fe368472c86b4809f013c2db926b0945013e2db835d00ca013c6ab90291bc20b4c03b8295051a02a41298e5907f61ada03bc04f0b6e0d7439c90291bc2355c032807704a60a042c2407785a61b641ae8de1052208fc0548d590d6e13bc1ba40758a721892027c06506ba16dc2c7846b00ea1ce41ae86d905a63ea478b83571b2e02a427f804e80eb0194237846b0b1e027c1ae8031003e0bb41aa8fa906ae365c16a80a9052a16dc8148f1280cb16dc2cb87ae809f0d7414882950956095c4c5404d8b66164c7bb88e68093184c06582190436449423b8036808b0efc8084043865e0ab201fc50b0f6d00f6106875280771bd46a989af0a1a3cb41ef87211ae900e687a803a80531b8431b853c804f16ec8cb401b8b760092001c01b09523a0c004887d0de6108417c862700063bf401e802700960c5456f8647005229d40218e0f1a36387489c803f234a00dc3b5803900b601ec7fd800702622b0a021c01b0012009c025800305f2188c21080431ad244e43dd88770cdd010e013804b0c461084a83403f8e2a07fc6d29110804f00f400d800305f200242108d8300523894013901a807b002400d8e831dfa189c38a86f300ae39ec391916f043a391c88883290a8a116c92884588053006c2548e831dfa07f41f69010804f4be44de401b9d06002421081fb0036190420c828705f21fa4013809b013a026404f890d1c4a360c80d906f20ce3ce407494a7096e204c8eb911b16fa3b7418d9057039e5602013c6f30036184474181fb050e5064460893880373a0c0fd825080133a0c0288de90012014473d82490c721e1c0fe844f0f9e468c6c681091899005637d825c802300ac01881528013404422993471af900160c0926280073d6c001803f1c1600447f2800508f6358a002c03f1c1600240028063141d001600a80271fd603e400d8fe90972072c04b80051ce600a48ec9233237a06bc78d8045004e00447f28feb01f2006c7f480150972072c04b80051ce602941d5803d21ba3b1201ec003007e382c0088fe500b202b4131809902364b6c20280371bc60cdc1a681ef244e3f6a014c03f1c1600447f280590012026400a85c1000a000c66e829700523b1401e804500863fcc14f82a51fbe34747ed4045804e3fac7f3810500363fa41d391d7004e28447f5404387564bdc26987110c9a03942a286e712c2057c0928e3303fe0bba01ec027002a3fac2fb80f900363fa44169104805300147398015004e3fac2fb80f900363fa425c84e519de20b2008c009004e00fc70580151fd617dc00d8fe9014a00445074009802a009c7f585f701f2006c7f484b9000a39cc21080091fca01241d2847d09c220b440489571fd900260048fe7004e00fc70580151fd617dc00180db1ac500262108027007e382c00a8feb0bee03e400d8fe900060e9c0148fe51422475c004402980363fa41d38015004e) (ReplayFast.packedGroup 6 0x1a144a981730f7103a642487ed12f23dcc0c840b5825e033c1ad812f0126025c4d88d9d134a018671f8024803b06541e9888d009a04141ad88490fb21e7400e804f1c7e064407481a0803b184c37989670126024404a80b5285a01840d3801d0b12377a0d3d42d1d06097c6be898b202106860498091174a257a0cac88d10921e740498097012206540d3804d152624c40d6835f080e25fc2bf897b298e06820d6c9311d06247442487d90f8e024c04b8091012a083413b82f10e5e1a1c36789750b025124239897a834f22340ca804d034b22343f68f7314de1e740498091012a16ac0de8343068207ac16c836127ba27620d1c04d020906865d28978833f36744bd41918126025c0c841958fda024c04a8195125a3d0449841958fda3dcc3ec80e912a9064649d8d9d127d063e09780cf123a3dcc48c41738b4a24fa0aac493221505466ce89a48277078c73c411f8b5e024c0488ba5023e06fa09bc091174904be43e8910823f04bc4ec40c98032012c34294d7023e032435283bf00960834064802512ca364483e87290e5629b40278a64823f006402594d70d0a115c064c5ab14dd02fe1bd877c80eb01749d480bf08e637d202cc87d0066003c4384037a4720a52019c0331fc23cb45cb80371ebe0d7c6f08e5304760ef41698bd50cea1ad201bc0350c4201d2019c35f0dea1ce44ca83db07d214343e58f2d06be16d429a8033005a0162019c35f01922cac12c806d006e05540c4946f00650326111820100eb096400e401f80ba007c09d40598446120a007c17305ce0ba4007805900ea027c01b83b3299604ea03ac1730dc60b9c174800f00b2143433f809d006e01d41d594c9027501d60b982e90dc6003c28686f500ea18e438a80c880eb047c0b986e30cfe027402c82e705d200dc38a800f05ca04dca618d530cf21a6460a80751211047e0b982e9001e04ec02cc00f00b6047a007c35f298e003c0b9818f0dc6143413690fd1fc20faca5d8c26801f063c007805f1fc1003e0c7800f00b23f8200ec67b1b2619fa007c50d031e09b40b98025001e06447e6835f05260a547f094cb003a0b9438a850d07d6014c0a888cb0aaa058c1848d47085d003e0b982e5031e007417482e70dc61c541af85b5132222c464585cb273e003c16a829483231c5428694352111063e0b982e705d20d7c0c78483006e06442888fcd12120b4c4d0418f82e61b8c8ef818e83230f6c7f0418f82e60b9c174818f07c6088a0c7c17305ce144a0c5d41317c105ce41d82d30c2618841af8bd50ce61ad20a8cc17004e2da45ed82851839047e02a89088067113c4cd402b803e1c5428c8161133623bc227802b06f60584018823d0c4e0cbc0bc802680571c5428c816111de266c22682e90062063c196401f82a2058438a899b089a1464477811f027e1bd429a803302c21c544cd801f05d200c401540338a32058417487150ec100ae993832d27321ae200fc51902c200cc00f802b006250643b183930541054608f85190066007c01584151d46525c37a85bd0e42149208fc033005600c468f8151225e1fc408f801f005600c40b94151803e00ac018818b0322189c789863702a106460b0802b0062007c0b682e9289a4f720c5c32f0315063e11e9399055e1ae208fc033003e047c193418b85d20584019801f006200ac68f87151336513c20c811e82e71bcc1f0835881df2b345618a9908ce29d204dc90d1446026a001c7150de6106407784a90c224f94008812500062304183830b0622034c296855704d247fa0abc17302ad05fe1fe8059052905de7f093330fb505ce118813f083e512c2868d8a82af055c09f41718d060f34200416b826a2d2a0afcd590735057639786c282af14343bf415387920da2057c7311d7e1f8419c4099a19e2a4a03ac0992a6201d4057409b813238ec04d8f4f03623e720a8c6390de6506438a86bf075e00da06ec4d723ed032e025871a80930b6441d403da27a03a2013c87d004e1fbc02489d913d2009c39789ed019627bc01e89eb0da2033c4ee40cb804e032c06d85ab13cd032e2ac8026807b27b402489e9037627b4013872f13b201244f486c3041a009401389ed007a278c30c85ed0ab100f6013851f0b5a16845fe89e11f4a2792013c87d13da01244f4802713c21a0c00c803d0049009e4ec80cb13da009c4f7870502a2275c1af87131c7e27944f180dd056e27720a8c02713de05442f589dc82a3276402489e904221a143d140278e4e032c4f689d9009227a4375802713ae1a1439887e122ae4dcc4ed4027819627b438989e506be012445d9197004e279c8ab89db067e09e44ee40cb93b201244f480190096032c4f78727242e4f0444689d706460d7c71f89e28197012406589e88093013443e8151009236a40a7cf5f01b101264f689d90092276c29790d0809327b40a8804913de27640a9888d0fb2053c025870f02ae0e2472141578a5e102a0a7c6fd0df6276c4f586111d064eac0a74153a2921c7c37e804b13b5012674189ed1e3e22344ec820d0c9227743ec815113ce22ec2d5907f05ee4dc409389db202e2784343804913ad05464f689e313ce22644ec414f9b7227720a5cfb3085d04de09c81370bd2391c60640ed9dfa03b20a1c16b123d01eea84807a8023007c008413d92e609d2006c1010019005e21f8016824b)))) (q (q (ReplayFast.packedGroup 6 0x56c8b28c95017d00d697782af05a61bcc36986f50dae090411e82f9004200c401a816d0622154c2aa944b084205cc0a081792a56021465e8cab028632620b9c6f502da0c44971416d8dea32748df814082ab1a0c3e241538c2618ec106804d11ea4344023945281ff03fc5374151854e2e82008c561002104de7678e6729ae398a050c69901f6345c05040658ac20192097c083066902661898098824b4e4c0bf411da022123ca164099813229ba076d0cf1ab5034e0d1897326324e9c069835f009a1bcc741821b0c261ce480881e50b7e51b43a2830e81d726cc48440d385a60d7c4b986f3228e1ce44ca811d01d635b43e78487291e14740ce837d01a503ae379835f228e013407593190de6265407683050d8103b6a47851501a730444ca8d990de60d7c39c811d228e034c33a859a81a7078c076838c8187084406140cba54e537431e40c59ff234bc6b340818b763c92035c003111a012c37488790f721ca456740439e5a0d8a008c5671579000e025871f242e000c008808100d6010c26e8a248103003c035c137000500467648003880e012c38f921700060204007801100d604bc2b680270ad6307a008c0810006012c38f80cb0df6485c210801118da15ac5238c2513a21b1a040c003001e012c38f80cb0df6485c0408567018a004459f80c918e1031655280c91635020663580c9167101ae4e085671319004628686f50f7a10644778125018a00440b1806b01ae24f42f7406b8a1a2ffc60489ad27f5000e025871f01961bec37b92170e2e31541fc8c4f02b6000c20c88ef024a4c4403586d70a2a162c8ff80d302da02049a5942108b213dc6dd41379dd201341b1412f865e0634741411f8dea444497d913f0a75007600e898882370074950410b803a1d62083ce41030e009a062c2390cc5030e3428658817b158c0a940b992e63c02050c6990161027e6248899026a26ea02ac71b111a1f64867805517d1027644c8aba80ab04d444c82f7046a252a006c72d06462232002c0c3025e041c35884b9097a047c002906d208a098c00680551c6a09c47e58f91036e38b474b40558ce602740809251110e07647c88f49035e3a5c0c080552216044c4b28140801b098c0dc902704ce099471a8fcb00ae0892002c0bd04c60014674867519ca48f41338cd50142324a002c4bd0972047c2a28005097a12e408f867504c6194c00682632a3e381a002c4bd0972047c002869d02b2443c04f8bfe800b19c433a84bd0972047c05c80051c2e381c7118f6f036e031205cc263001900162e08e23000a02e42398dfd021637b408d81d91a7e084c86d410b9c0e06bc062ce2d1ba102e6703826321fa042c6f68933026e40440628dd1035e37f2002c5c1017243f40858005126604de22694ae820f1ad426084bd216a1304061812f0b8212e43d8826320ee13046878151219a041c09b8fb321fa3f642d98827001a0094851858d1c79054609b90fd1f6616247a88e2d1f3e06bc753413789223eca097c4c11dee12e477780c304c61ac40978ed0818b490c93140c389663bc425c84bd096613041319071218e42ec8558d07076615142a68151018a3a7c0618421221e194c18490db1dc23e62062c09f1a0e098c089881b1fa219d4816826504d6412479f8e38818712cc7cc84b3017a030c0628175287a1dac3b881af0fea1eac7a681ed1a7e04dc2024151897a12cc855854d0a8a341c25c90bb0982431c8388167030205647cc8e9f02aa05444cf415589663a7c25c90bb00e6108422381b71c7205dc8754151896602f406180c5287a1dac3b881af0fea1eac7a681ed2a320d2c09bc5c7066e0db4845412f8cea3b2c13382651bae3b04050c05702a900160508e0704ce2e5c7b48dd10226001205cc0a11c0e099c05c92db1c5a3ca40da8dd0823f429c820811f1c62099c33a9022823f098c0aa80570cea3f0c13290228217436c184852c81d30a0c025835081b700dc77340b58d4629d204bc2d7073902565fe87a281272dd40518af68123123c8878d5c80c316ac0f385c90bf9007603080b5025e0074085840712290186741820d009a018400e812f012e23dc47f8091122a3c7c6f58567029e23ca048c093012a236c2f5914b11c9018600e812f0122018400e80b5009a04bc06c88e111fe1bf480340b581b604ba030c12f00c23ef405a80db8032241205ac01d025e024608585e51229018600e812f0122012c08580db016a24140308e8281b7036c48a40b5825e012c06488ed11fe2354154836f11e502460978019120a04bc02688db11fe22647af88f280c3024c04b80910de61f3c9b08e371c4a37bc0598589264d0076446801d00c21fb405a86f506de16d40748967032103a63f687c7012202540c7892511b502d63f6879d016a03a408f89791ee624ea08fc12f00321fb43ce8093012a04dc498811f0b5e21741a0832f0e96246209bc79d012604da074c0cf025d02d6049809112922e944d24061911a21240978093012e0184074802f003205444d84061911a1fb44248061041a1f640498097016a00bc203819102e63e4c0d2897b12fe15fc54940b5825e00644b593711291018642487ed025e02d407481910032101c030419192923dcc4be40e990921fb40498097032203a47b9819e80c304bc0308173825e012c3f687c7012202541af818f124a) (q (ReplayFast.packedGroup 6 0x2b3c309876701b201340088f1f111a20dc02680d9002240440a983bf0f362ee2020d011092a50b2016c14f0e4e136c02288d6803b30d418f8685163d005e1e68ebe80270134355400781a645b2002c017000a1cd40b5801d0de6087c0288cb70dae00b401b91b50da6154c002816b0e6a0074379821f00a232dc0fe8f0f005a00dc8da80fd132e004c00386d30db235641968082803b010400e816b005a1bcc39a86f10dea01740328cd500a62b0c53a94b502620a34013832f28050196123804080bb001c00284510281014e6718d0d0daa1b4c3788d030cbe039a020c6f5008204fc016873500a60a5400e86f30de20192029c04121be0012020c007003a05ac00287330de61b4c39a86f10dae060c0c28c990b0e2b6c3148603193d001e002802d0e6a010470f80068083248c0024007800a26cc002816b008206140c1801d00a6001c03b801d0de61bc4a5a4007805a326464d8271000d014e06c80050de61b4c37886f50dae2cec597807f0792327c02992470aa9010600e816b000a00b437987350de21bd40458f0b052a0a0c0208064803b1bd46088689003a170402e807d06ee361400e807301060cbc0b54083800a020c0168735207e057a03ec073003a05ac002802d0e6a1bc4486804b025e057a039c05d003a170460886890de6091c03987570d2e1802039c05d048e343202ec16b000a1ccc39a805d01b201cc0c28ca50ac2161c37986f50cd619a434b8c5680e70014399808b011a009202ec01d02d61ccc39a8041194a01cc02e858703c20014378890d009628cc097841680bb01cc0b58041194a1b5c02e88ef146501ce00e8005005a1cd4041805d121a057a02ec16b00821ccc39a8586803b001436986d7003a461c0a04041800a1bd40c2813e803b007437a80050de61b4c36b80d90022010402e8cfb00a6491c2a7405d8dea00446838cc7087203fa020c6f501b200440b580050da61b5c1a480410306154a020c6f30de21bd468680e9194900763998604802f00b435a4005802e05042808503000a131c01687330e6a1ad41cd8749057e04ea00bc05d0082005c06c81630866111400e84fb1a01017600b80d902c601740a04041805a1aec36980170dae001406c8163086601042aa805d88920172020c2470dea1bc451185491942060467640179906001401686f30dea005c0208ce919f60fdc62883ab0a9211ec6498ea3272632b4652816919a9010604d80d8803b036437986f507ee01ca00bcd0301b210d468640058da61b5c2a78005021e050400b84fb01b21bcc37a83f70039005e087800501b2005c00ec0ef01a1005e0028141005a1bcc39a86f507ee12741d58ea327260494a9b8089192632940db8cc4800b1b4c36b854f0da61b5c2a9802d02821ad4226850302d6043c00b800519d633f46888cf701e60a740e84017861a53b43b740058282043c281802d0d6a005c369874f198205040878503005a1ad400b81470842075c03e804101e233a4079829d2492001400e40f19992043c01681410d6a13dc280842102d632fc02081d7028e03cc14e8c81003a1dcc43a869701e2091c0ac40f18de61bc437a8319045a171c629866e80fb11346614017889a108401680f1002e53cc6738cfb121a05ec3b7807d19e6526c3b94017805a005c6748d0d121a32043b78773293633d200bc5f502f6005c3b887ab028505ae01682bc82d309c4267410f8da61b5c087855282c700b435a8697190a1bcc3788110821f05040b18c83005a31e439a86f10dea091c63a811327e6498c639829518ee09c44e9810f0a0203620b1cc7b030254aa0accc97030232a20a1c1cb12ed050601686ba820705ac5de408981b21bd400890b680bb1ccc39a80d901de022402e82470b0d039e3238ade81131bcc37a844d248d01ce039808901cd03be224843f19fd034667d809b88823432044c089051631fa044c427086a31f2043c3cd0a4500d607080d109e100b601a80870da602240b1815b005a1ccc36a86f10dea118432f841d0a92181404d8d3a8113021c01a802d0da61b64194839329c5021e01a8087065e0c440448cc9195e009c399873502de05a4642903d0b0d022601a808706220cbc37986f10096009c169821f296a32f4655816f02d231dc81e8c98810f00d4678804b05a61bcc378821f010d00d6023802d8daa477c01a802d02061b4c36b910d040a153c51e8d3a80cb52d464c4035805a0b4c03280350de6087c39986d30db21cd437886d70aa615547d4820523fa21b422784ab06c652d456a8a1319a9019639a86f102b2058c19a8dcc806b1b4c36b85dd0aa500b6378802d0de60b4c10f86f5006a009ca5a8c77197a05d49bf403585a600b401a86f3043e012c66c82d3005a00d437a8065140a29aa032c02d00960b4c37980850aca343201ac6f10de6087c37a8335199a52d4052808500322afc4698a70805b0b4c37986f10dea00d410f802d01b2044466c94b500322afc0328a70805b1ccc90780351c9e0b5c165802d0da61b6439a86d729d234ec0e181590312154c09385c10bce3ea404486b308ba1a241df80ef028232146848d0d1bba33220a0c6f30dea196c0f9875681df1bc437a80ee81131bcc169821f0de21ac427b836315be52d46658cd90c8a336a01ac6d90ba200b601a82af0da61b5c3cb8103004200b404491270482) (ReplayFast.packedGroup 6 0x3044311801b0d0a03241b1876900763e94035401b8c4600641b18003111a1f64067803f149e006ca41920d2812049c999401b819e188c00c8363149e000c44687ed00562bb419e801d0336006c77d8619048a01241a1401b8032006c3118363019e00ac576833d003a3cb401f8003112a219444687d910da036431194cb1aea146c04480988057033c311801906c600fc527801b0e4e000c4468837009632c4015862b01b20aec2b0801d232608ac28a808506c20edc197806e8057188c00c836309ee033c00d8003111a21243ec8079003a16dc23991350a2a00ac208407986c60b3c04f403f819e188c00c8363043e006c001888d10921f64434804b00f22b9c01f86e10c1a18bc318872f077e026c57683c901b213dc89a801d0a16066c1678581032e026204dc4d9013a232201fc0cf00f22b9c311801906c6087c00d804b007e17b404d809d803a4814771403f80f2033c311801906c6006c001888d0fb22bb404e83bf0792036427b9135003a00fc04fc8cf0131027600c8003111a20dc434804b0c6a18c439786cb0c1e14a457a85611b5e036204dc0cf1236098400c8dad07e21b2203cc0cf0032000c44687d9219e293a00dc019000622343ec8c110c46006c0678b0f00f2433c57c401b819200640258003111a197434287c710d23044311821f00f20d8c00d918f0c6a13ec5cd83bf09564f5477d409788be02462c9801c80d7012c09b806a8087304400e8003111e1ba42d1806b0b422ab2019c0110066010a047c0b7003902362dd807481171c9c09540898ad21d42002c0050cd9020e002828e81030014691407f800a438203ec005283101d6002896680e700148884065800a1ce202ac88327c2029201cc5b70039001e00880d3008e00140089011000e184c06c8c27023a1aec01c80410295001e00880551d06001c808801080ab004402a8e83000a03ec0268613202250b43b380c7016648d462685b50722259c8bb942a80ab034c008405381c6082a008c0650022143c49e80530b6e3efc4b283df00e9004603280d900aa26fc008405580ca0064029805518221c5c03986fd00fa013c03f87e1112e108c38c407fa686054481b860a80fb170402a80730dfa019400c80531822013c03e8719111a1f6468c88ad02a21484305407d8e2e108a039c01900aa2ef4081926480cb0364608801900aa01940398d37002201f400e85c50b3e03743ab40739dd2014a032c0531dd2014c2de805501b23efc093801d003230449da80650ace2a4c63589cf03362162032d3b5024e00646088d19179a23445d1405386c6015400c80d900ca01cc012820d00fe159c5e3805311e901fe012820d1822006403f90d1179901fe012820d00323c7c44687d913024dc45e38bb1177a136c1b7859f003901f600c8bc723062af2039cc1100322b7406c807d00aa0194039807f06de007203fc5671e3e222c86b859f0d264ca203ec06500322b42039c01915a200140088c11003234dc1af8899177a01cc8a3801c80e73c7c44590d704950196002835f0e72006c106848d00aa006438b80d900ca2ef421188f480cb15844c04055803229c2029c71701b2012c334804715a601340884021803217fc001401d803a2b1c02a802100ca2b340298c11159e013452b821715910156010801d00a60194566800318222b3c393888f10f629bc57780c11dd22dba010c07d0042015400280d480ab014c0108065159a256c012402180ca2b346088acf00a6012c03f8021010200941068c8d0315008603f805500fa00842e087b300e502069b2807c80ff01f406982d3170e4a040328acd1822014c5948b6f0d0601aa02ac065159a01f40408025041a304456786f900a6012c246805480fb0074537805300ca2b340018c11159e1c9c44680d318c20c8c0078abc804301945668c11159e014c025948c803b01f4029802f0be201945668c11004200942be898300d603d400e402180fe01f40108053005e01945668c11159e012c13085bd00ee022410b808317e102260328acd18222b3c029804b1612020e6d8915880ef3bf403b407f8042019404e8acc80fb00840298065159a003c04e402180a600bc2f88065159a000c446883718222b3c3938b8516b201f45c3820901922dbc577835f001e0b4c5bc855d00fe00840558291048a020c36782d90a5608bc60c86a6810701945668053000622343f681d480ff014c0328acd170e0324577800f16f22e144a08003111a20dc03f8e4707b203641bf83c90a6101fe0028b8701922bbc169912306be250438a8003112621cc6088acf0df2012c03f86190f4e2e240b087cd000a0b4c89180a9093e1adc344869b0c9602fc114832c80ff0014a0c808f04b200dc24c861a80fb00140328acd0be22e144a08053005e1c54001888d106e30445678727111e21ec309841501a62bbc0608b6f1f7a098406c856700ee2de41628e4711be142429483bf0c7101de20a86130a1a16f44788d9a80e70194566805300962fc416e809e80cb455c029405d9372184c19780d9012e032c2ef829b22ce02447c2405380a6017400c8ac880a7014c02ec87d1599014e536887d10f630445678053004a0834069804d00ba019447a90d11ebe011c06c86690ace318a032c04d178a2bfc0168bac80bb001402680d3004a16fc4b383c301e9014e5368c111f7a))) (q (ReplayFast.packedGroup 6 0x1822031c973094d004602c805704b6027c1699291041a034c0008c19019e183c1af80650b3a004403880ab0d063afa008c0d30002083416992910022006498c832f00360bcc01540118002009c031802b00321a0c00840578f9e0d7c032897305a6034c148828d033a015c24c8f130c3500060008ada8027000400940d180025112049c001012502d600080b4819f000456f40cd800252d2065c001288503260008936818b000430f40c180021aaa05bc0010d3d02ae0008f7e8153000453f40a580020f12050c0011241027e0008bf8813b00046e7409b8002370204cc0010505023e0008df6810f00044a84085800230ba03fc001176901e60008b2280e300045ba406f80022d72035c001169d01a60008b8080cf00045e0406380022b52030c00115c501460008b2e809f00045a0404b800224aa024c001188901160008c5e808700045f3403f80022c3201ec00117d900ee0008b9c80670004581402d80022a62015c001156d00a60008af6804b000452f4021800229d200dc001150d00660008ac2802316a42af8086801b0d84750400b93661e2c06d40078b8a00aa001c1f901b100066088003000229dc00c86130042001c9d5803e8007006400080031ebe00fc53b400381420062000c01901a61be4393801900221ba42d5802500023a0c106800d01b2001c2b38003111a22543ec88490016219444c927505e231bc367807105c60072006c0250002006400887270dd23d7c637855d11323c7c446800b9e4e292a000c019005200640169217112a219444590d7112620644468849106e11ec00885ab00420cdc0068567098a018400d804f05f200742cf91fb2652137c155836b0ff21fec404811b1dfe018c000800b00d20f54225402d8096006a012c0110df21c9c00c802504de00a6309878701b1009600c8e83041a00442d586f90e4e1ba483f826f2022184c2ae80d9077e0fa452a80f915590066008800d00322acc2d48c1115ba00940148f1920fe15ac2ae89e900662afa014c00d120e04240104025805e008200cc00d0032304456e40198032009478f4019802200342b3855d00320362012c021002200349da87e5112a21944468849106e0084008800d009e4ed400e86bd157d0086008800d004200a46a68021001a00a454a82dd0022304456e86f90e0e27a4012800300650096006802900422a5444687d9219e4834106812726660092014c021007a001c001888d0fb204340148c11153500a6010803d005a001c001888d0fb23a0c10682f7024e0bc43678011021a1ba43938029151a1e240698a4e805316f41f7802919161edc00e402d805a008401d803f0a5e192201fcc1100222264562403d805a00847af8c11007600f40258e83041a19244ac403d8e3e22343ec8469219d00ee010801111322a3a016c0110ace15ac06c8027005a3bf4363402d8022159c06c855d0dd230442ed90111d06184c1df83e7041a2ab407c80d314a90086010802d1e5a001c01d80d304c201da016c011007600843748a69182229dc069802d149500ee0068a70804329940068a71182229dc00885f117fa30443328a6b0aba008478f888d10920b3c00e80d314961a1c0a68a6880571a0400e4021808a268a008c02b00420044001888d0fb200ec537810d152500ee0268020805700840088003111a1f640268a6f00562af409a852f05ed00ae010801105ca184c41d4021802200345388ad1004216ec0158075152900ae001888d0fb20034a41920d03ee2afa010c00d15a229c40088003111a1f64012820d043e0bdc8678135152a2afc1ae8f92802300840068011020a2b42008c04d09ba0042010c021009a004446783628043304400686e914de2b4452c8a8115ae1c9c01e80c11562006e7de800680333cb455f400d803201e400c8021004a006c1af8003111a1f64010820d001a00ac341803b0102010a01dc003111a1f64106804b001a00ac1218209157900ae0108b6d019e433c5ef400d841a006c1bf801b0042012c001888d00560f3416980cf06be019443487d9183200ec8c7800d1822310c44a886513b2159438e801d0b6629bc94281d2801b0034001403b97ca433c5b9402b90d2334c31886350c1e1a0c60c8b728043006c1af801b00fe008434a803e804301fc00d80190c4601bc7898085003a06ac010828104f618b402880190c4600ac03789970076006c001888d0096083466980490fb205741bc80d9079221240338ba92976003c22f806a80cf012406c8019009600ac001888d19a60efc98581271351008602480d900360064311802b00de3c4c001888d009608349858cd3077e02143ec90cf00fe2a4c2b3815d06f20f2c1e0889510ca212423d8efb1df20bc436782e105be023c06f80cd25d24a9c062834500ce00842fd810b0b86207c23281af0b01023e77d83791df2265c0478bd505223a24054829a811f03643c582cd07f607c2042c35d05ca013c12d934880f3003c00d406f80360d7c169890900ca127c35d406b957a0bc436782d90b02231c0c98f8701d9012627b9347003500fe2db945d04e900ae00c801b26ca29bc1af80031116435c169813d1c7e007401f802b0bb20d841c1832f040500fe5378c110006223441b8b831b3e049c6c2832f1e4500ee1c5870f08e100ae001888b21ae012c3e8915b23f61a24047401b8032) (q (ReplayFast.packedGroup 6 0xc0048687009e033c37f809b0e820d8405940098006001c00080030136406400080030136013402e800b010a184c199872f1d0618e43e7820d2a2600d41df80e505ee42b43ef8117107a001c09194490162018c03b80b300623d9c0044001801a00043428003004900360018007001a003c0038fbd00ba0134008803d152602bc2e280a50af626d422f883529763e1486b901d019d004602e80bb0031003e6088060801b184c031801c800f0034046800d009a00040178021000a0d6c04080690e52003c03f808500be142c3eb8129000e033a007c04d00023044002800f00a200cc28583cd0231003e394809b000200dc0028211001e1b3416d801700cd003e0008211010217c401b800502e20bd4022806701921f743eb87df0e021f243f187a1026619840e081bf0582071407b808f03320e7c181833502ce38a2006c00d000a003c04d8075014201ea007c00500423044017801b003223143938060801b0084002802f003600341ad8065007202d401b89c2801b0d6c0328021000a003400780b6801b0d6c0328005001a0144007c68500820002006c35b00ca00e4010802f003623e42858729000a1f5c3ef883d136a03447de800102523164067400b826a0212003c02f008d0016002887d00160034211800710fa00340008965077e304400193b500221a14012400790fa003400a8c11001e00040058037000e008c0244007806e304400080070e5202e404f401190fa027c01b800d000e0002007c00d10fa005404d400da022002c0068fcd1f7e21f480b806d0e520efc001800e801b0134608800d19c20efc0b2800b10fa000c03a809f001f032c015400d8016001439b8535001a003c31e80ad0dc61b6c30b86110022093468f8156802300141a990130475003e00681130a6a1cdc002805b0c721b8ca758e7a801b002c32b85350c71002e7af887d1822001479680590136000406680370042018439380791d9a0152003c0cd222d001600380050e2a003c2868db700e60872003c00507ea4042002c87d001e1c54286811f000a01b428680070e2a002c01795210132101404e9005024201f419680df0ca2020a005c37306fa0272003c0050b7a003c00387db29a63f82003c00f019a00142de800f0136000403687290b721674003802911063b3403c40078002001c451806f15260244701800b065e009a005c1eb025a02ac3cf936a800f026c0cd8ddb0f46024a002cfbf000a3384198801e800b002c01b80051f7e007c6a9800b022a009c03a8c11013e00dc0078001024e1434006892f10d6001c3c9885f14de074c0f580a902f9003601b81270052031401f947f261a026c02980a30112051403b92c4800b01d4608809f00023efc007850d19c2530c0ad94cb02720cbc2e083ab001a21ac0258004801b304404f8709010e00ec006806a801701d4608809f00023efc670801f0eb6033c30783bf001e3cb404d80370021001e01b80010d0a3044384804300ae00ec04580070015015e608809f00ad010e000868514de2a4c10880bc8017304404f80010d0a1c24021803b00e216a40058f63241620942e085c5012e1222021cc11013e0004342821110d616a402180bd89d61a2c088406b80ba227486b88810e8601ac37f868b019d02be09a803c80d301a403a40ab9ba602440e040a3811202aa048c03f0146010a040c1f710fa02d203cc6eb015d00ae01580252a2a0082024c07100f2012439380c280131a740408efd182245dc6ea887d0012041c0c4833480631e1431d401d811200e4730801d012200c4a4e40818d3602047c2407b817a3bf430980c70c720f74719863b01a650b491a80810f9e01ea05ec0d30c2618e4063863b285a08740448c47017301b403a40ab80c60242054c43b01b102962ad80d8814315dc2df409d8aee06a204cc577035500762cc801c811311cc00e408188ea007203bc5e7003901b62da801c80d316cc00e40638a2a007201ac0d70069017600180290d0e01c43428001182200ec0a4804100ea00740378087000600a43428687000201c4026826114de001c19f806b00ba0b3c03b806880bb029c06786ff1f7a0364001884d109222cc42f914f0e7e02241b08689004e25347c28ed500ba1efc23687a51b41001e2e08006800b00146d5405f91f201c202bc86b000100de01b80c100ae1544054405781823e942d2801c806f02740608fa50141008e1e380d88023033475f400b89b60362001c35f0006020400e801500220364069800105a64d1ca47928126ba13cc28280a507ee0e6c03682fb0cea1a5c06786671285000e001801101a600dc4b9810906be0b4c98c942b21860cbc1cc40038022002c1af82d301a6008c35d805712120de403284912976000a02bc35f093e0192011c01500220d7c16980d3024a008c3e689a70d75002e1af80d3001603aa01bc01500220364069800106be009c5118065013204fc0108019017a0f241068e8f121212841fb4015801e0d7c7c982d30d760d7c4b982d301a600540808909006e1f344a3837900be08ec19a401585a600441af8995182200549da942a802b3a448bb8e3f0a0d00464ca948f1832033c3e7805704aa018c05c80e112e602fc00a8361002224241af80650b3a034c00086eb0d124d1c24f806102aa00aa008c7cf01720d7c4b982d30022140449a839b1ab2) (ReplayFast.packedGroup 2 0x43e8005000600040108007005a002400980b5261900260018007005a008400080cd012a000c0008081006e008460880610e4e033444140018006001c00180090d0e000404d805d00a200fca4187d721ae3a0c00080030136029ca24800b0d1202c2005c0011822)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37076 : (runProg 6 (evenMask 217) (s37076,get4 s37076 0) p37076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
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
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h80 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7616 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4782,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5657,Z1764,Z1764⟩,⟨Z2482,Z6947,Z2482,Z2482⟩⟩,⟨⟨Z182,Z3825,(R Z7778 u108 108),Z182⟩,⟨Z1108,(R (R Z5095 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7126 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4165 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),Z5215,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u120 Z2073 120),Z6634,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3031 57),(R Z7300 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z575,Z4470,Z575,Z575⟩,⟨(R u96 Z1588 96),(R Z5380 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2320,(R (R Z6844 u28 28) u108 108),Z2320,Z2320⟩,⟨Z3386,(R (R Z7459 u80 80) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,Z7668,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z4842,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6996 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z247,Z3875,(R (R Z7813 u108 108) u116 116),Z247⟩,⟨(R u7 Z1141 7),(R (R Z5130 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨(R u120 Z2857 120),(R Z7165 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5261,Z1387,Z1387⟩,⟨Z2140,(R Z6727 u108 108),Z2140,Z2140⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7332,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z641,Z4562,Z641,Z641⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R u62 Z2354 62),Z6873,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R (R Z7488 u80 80) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7714 u108 108),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4887,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1834,Z5742,Z1834,Z1834⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z3992,(R (R Z7838 u108 108) u116 116),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5152 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z6314 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7211 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4284 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1471 u30 30),Z5312,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2226 107),Z6758,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3233 u64 64),(R Z7375 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4672,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1715,Z5471,Z1715,Z1715⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3521,Z7547,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7746 u28 28) u116 116),Z88⟩,⟨Z1070,(R (R Z5072 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,⟨(R Z2664 u116 116),(R Z7075 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4131 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R Z5186 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2052,Z6426,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7259,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4332,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R Z5352 u90 90),Z1553,Z1553⟩,⟨Z2256,(R Z6808 u28 28),Z2256,Z2256⟩,⟨Z3328,(R Z7418 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4757 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5534,Z1744,Z1744⟩,⟨Z2437,Z6921,Z2437,Z2437⟩,⟨Z3570,Z7582,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7621 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4788 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5664,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6958,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,Z7784,(R Z190 u84 84)⟩,⟨Z1116,(R (R Z5101 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1945,Z6030,Z1945,Z1945⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4170 u20 20) u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1370,Z5227,Z1370,Z1370⟩,⟨Z2083,(R Z6682 u116 116),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7307,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4506,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1592,(R Z5392 u90 90),Z1592,Z1592⟩,⟨Z2330,Z6856,Z2330,Z2330⟩,⟨Z3424,(R Z7469 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7675,(R u65 Z27 65)⟩,⟨Z917,Z4852,Z917,Z917⟩,⟨Z1822,Z5709,Z1822,Z1822⟩,⟨Z2576,(R Z7007 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z289,Z3879,(R Z7821 u116 116),Z289⟩,⟨(R u7 Z1148 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u118 118),(R Z6174 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2862 117),(R Z7172 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u14 Z446 14),Z4234,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1391,Z5270,Z1391,Z1391⟩,⟨Z2157,(R Z6733 u80 80),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z649 u78 78),Z4570,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1675 1),Z5452,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2362 62),(R (R Z6879 u108 108) u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R Z7508 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7723 u108 108),(R u1 Z44 1)⟩,⟨Z1044,Z4903,Z1044,Z1044⟩,⟨Z1838,Z5762,Z1838,Z1838⟩,⟨Z2632,(R Z7053 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z4018,(R Z7848 u116 116),(R u71 Z318 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5166 u20 20) u84 84),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u71 Z2013 71),(R (R Z6342 u80 80) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),Z7232,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z514,(R Z4291 u90 90),Z514,Z514⟩,⟨Z1484,(R Z5320 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2233 107),(R Z6764 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3257,(R Z7384 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),Z4692,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨Z2411,(R Z6897 u108 108),Z2411,Z2411⟩,⟨Z3531,Z7552,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1080,Z1080⟩,⟨(R Z1897 u53 53),Z5841,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2674,(R Z7085 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4142 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5196 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u56 56),(R Z6518 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4346,Z547,Z547⟩,⟨Z1572,(R Z5361 u90 90),Z1572,Z1572⟩,⟨Z2260,(R Z6819 u28 28),Z2260,Z2260⟩,⟨Z3341,(R (R Z7430 u80 80) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z769 14),(R (R Z4762 u20 20) u84 84),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1752,Z5543,Z1752,Z1752⟩,⟨Z2443,Z6925,Z2443,Z2443⟩,⟨Z3579,(R Z7591 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7637,(R u1 Z14 1)⟩,⟨Z882,(R Z4793 u90 90),Z882,Z882⟩,⟨(R Z1791 u43 43),Z5670,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2535 121),Z6976,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,Z7798,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5107 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1952,Z6074,Z1952,Z1952⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7154 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4183 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨(R u121 Z2117 121),(R Z6702 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7311,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4524,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u96 Z1634 96),(R Z5398 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2339,Z6863,Z2339,Z2339⟩,⟨Z3430,(R (R Z7475 u80 80) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R (R Z7683 u108 108) u116 116),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z4861,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨Z2584,(R Z7018 u108 108),Z2584,Z2584⟩⟩,⟨⟨Z296,Z3883,(R Z7827 u108 108),Z296⟩,⟨(R u71 Z1163 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z6234 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2914 120),Z7182,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z456,(R Z4259 u90 90),Z456,Z456⟩,⟨Z1430,Z5276,Z1430,Z1430⟩,⟨Z2162,Z6742,Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7353 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4627,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6885,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3498,(R (R Z7527 u28 28) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R Z7736 u28 28),(R u65 Z64 65)⟩,⟨(R Z1049 u53 53),(R (R Z5061 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1851,Z5769,Z1851,Z1851⟩,⟨Z2655,Z7060,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1222 96),(R (R Z5172 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2021 71),Z6367,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R Z7244 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4308 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1495 u125 125),(R Z5326 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6775 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7394 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4708,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5508,Z1735,Z1735⟩,⟨(R Z2427 u43 43),Z6901,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3548,(R Z7557 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5856,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z7094,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4150 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5201 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u120 Z2062 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7283 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,Z4362,Z553,Z553⟩,⟨Z1579,(R Z5366 u90 90),Z1579,Z1579⟩,⟨(R Z2266 u43 43),Z6833,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3355,(R (R Z7442 u80 80) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R Z4768 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5560,Z1756,Z1756⟩,⟨Z2454,(R Z6934 u80 80),Z2454,Z2454⟩,⟨Z3595,(R (R Z7595 u28 28) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R (R Z7648 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z897,Z4815,Z897,Z897⟩,⟨(R u107 Z1799 107),Z5687,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6992 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R Z7806 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7160,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5256,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6716 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3092 u64 64),(R Z7318 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4534,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5407 u90 90),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2346 u125 125),Z6869,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R (R Z7479 u80 80) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7699,Z35⟩,⟨Z961,Z4867,Z961,Z961⟩,⟨Z1830,Z5732,Z1830,Z1830⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7027 u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3978 u20 20) u84 84),(R Z7832 u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z5147 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6271,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7196 u80 80),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z481,(R Z4272 u90 90),Z481,Z481⟩,⟨Z1459,Z5297,Z1459,Z1459⟩,⟨(R Z2185 u108 108),(R Z6749 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z7360 u28 28) u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z665 14),Z4652,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,(R Z7741 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1056 117),(R (R Z5066 u20 20) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5777,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2659,(R Z7070 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5178 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2035,(R Z6394 u116 116),Z2035,Z2035⟩,⟨(R u121 Z2953 121),(R Z7252 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4324,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1499 u125 125),(R Z5332 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2241 107),(R Z6787 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R Z7410 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5526,Z1739,Z1739⟩,⟨(R u107 Z2432 107),(R Z6915 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3564,(R Z7563 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3818,Z7770,(R Z164 u20 20)⟩,⟨(R Z1102 u30 30),(R (R Z5088 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7114 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4160 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5207 u90 90),Z1341,Z1341⟩,⟨Z2069,Z6602,Z2069,Z2069⟩,⟨(R u57 Z3019 57),(R Z7295 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z561,Z4383,Z561,Z561⟩,⟨(R u96 Z1583 96),(R Z5374 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2310,(R Z6840 u28 28),Z2310,Z2310⟩,⟨Z3375,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z4773,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1760,Z5586,Z1760,Z1760⟩,⟨Z2472,(R Z6939 u80 80),Z2472,Z2472⟩,⟨Z3609,(R Z7610 u116 116),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7618,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4783,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6949 u28 28),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z185,Z3830,(R Z7780 u116 116),Z185⟩,⟨Z1110,(R (R Z5096 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1934,(R Z6014 u108 108),Z1934,Z1934⟩,⟨(R u62 Z2789 62),(R Z7131 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4166 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5220,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2075 120),(R Z6638 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3033 57),(R Z7301 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z580,Z4484,Z580,Z580⟩,⟨(R u96 Z1589 96),(R Z5381 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2323,(R (R Z6846 u28 28) u116 116),Z2323,Z2323⟩,⟨Z3388,(R Z7461 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7669 u108 108),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4847,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨Z2560,(R (R Z6997 u28 28) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u14 Z267 14),Z3876,(R Z7814 u108 108),(R u14 Z267 14)⟩,⟨(R u7 Z1143 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u118 118),Z6150,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2858 120),(R Z7167 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4224,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨Z2145,(R Z6729 u116 116),Z2145,Z2145⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7333 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z644,Z4564,Z644,Z644⟩,⟨(R u1 Z1663 1),Z5425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2356 62),(R Z6874 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,Z7718,(R u1 Z41 1)⟩,⟨Z969,Z4888,Z969,Z969⟩,⟨Z1835,Z5746,Z1835,Z1835⟩,⟨Z2619,Z7047,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3994,(R Z7839 u108 108),(R u7 Z315 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5155 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2007 71),(R Z6318 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7212,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4286 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5313 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2228 107),Z6759,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),Z7377,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨Z1720,Z5472,Z1720,Z1720⟩,⟨Z2403,Z6894,Z2403,Z2403⟩,⟨Z3522,(R Z7548 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3761,(R Z7749 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨Z1893,Z5818,Z1893,Z1893⟩,⟨Z2665,(R Z7076 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4132 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R Z5192 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),(R Z6434 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R Z7263 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4340,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1565,(R Z5353 u90 90),Z1565,Z1565⟩,⟨Z2257,Z6812,Z2257,Z2257⟩,⟨Z3333,(R (R Z7419 u80 80) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4758 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5536,Z1746,Z1746⟩,⟨(R u107 Z2438 107),(R Z6922 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3572,(R Z7588 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7622,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4789 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z6961 u28 28),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3858,(R Z7787 u108 108),(R Z191 u84 84)⟩,⟨Z1119,(R (R Z5103 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1949,Z6031,Z1949,Z1949⟩,⟨Z2842,Z7139,Z2842,Z2842⟩⟩,⟨⟨Z387,(R (R Z4171 u20 20) u84 84),Z387,Z387⟩,⟨Z1372,Z5229,Z1372,Z1372⟩,⟨(R u57 Z2089 57),(R Z6690 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),Z7308,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4510,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1597,(R Z5395 u90 90),Z1597,Z1597⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,⟨Z3425,(R (R Z7470 u80 80) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7676 u116 116),(R u65 Z28 65)⟩,⟨Z935,Z4853,Z935,Z935⟩,⟨Z1823,Z5710,Z1823,Z1823⟩,⟨Z2579,Z7010,Z2579,Z2579⟩⟩,⟨⟨Z292,Z3880,(R Z7823 u108 108),Z292⟩,⟨(R u7 Z1149 7),(R (R Z5137 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u118 118),Z6178,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2863 117),Z7174,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u14 Z447 14),Z4248,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1392,Z5271,Z1392,Z1392⟩,⟨Z2159,(R Z6738 u28 28),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7341 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z650 u78 78),Z4582,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),Z5454,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6880 u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3472,(R Z7518 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7725 u116 116),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1842,Z5766,Z1842,Z1842⟩,⟨Z2635,Z7056,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),Z4020,(R (R Z7849 u108 108) u116 116),(R u71 Z319 71)⟩,⟨(R u96 Z1210 96),(R (R Z5167 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2016 71),Z6350,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z7234 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4292 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,(R Z5321 u90 90),Z1485,Z1485⟩,⟨(R u107 Z2234 107),(R Z6769 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7386 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1728,Z5493,Z1728,Z1728⟩,⟨Z2415,Z6898,Z2415,Z2415⟩,⟨Z3545,(R Z7553 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R Z7754 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨Z1899,Z5842,Z1899,Z1899⟩,⟨Z2680,Z7086,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4144 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5197 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z6522,Z2057,Z2057⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,Z4347,Z548,Z548⟩,⟨(R Z1574 u32 32),(R Z5362 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2261,Z6823,Z2261,Z2261⟩,⟨Z3351,(R Z7437 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4763 u20 20) u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1753,Z5545,Z1753,Z1753⟩,⟨(R u107 Z2444 107),Z6926,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3589,(R Z7592 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7639 u108 108),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R Z4794 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u107 Z1793 107),Z5671,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6978 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R Z7799 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5108 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,(R Z6086 u108 108),Z1954,Z1954⟩,⟨(R Z2850 u56 56),(R Z7156 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4184 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,Z5248,Z1376,Z1376⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7313,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R u96 Z1637 96),(R Z5401 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2342 u125 125),Z6864,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3433,(R Z7476 u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7691 u28 28),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z4862,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,Z5725,Z1827,Z1827⟩,⟨Z2585,(R Z7020 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R (R Z7828 u108 108) u116 116),(R Z297 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6245,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7186 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4266 u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u96 Z1439 96),Z5286,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2171,Z6743,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z7356 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z656 14),Z4628,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1698 65),Z5459,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),(R Z6886 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R (R Z7737 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z5062 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1857,Z5772,Z1857,Z1857⟩,⟨Z2656,Z7061,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4046,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z5173 u20 20) u84 84),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u71 Z2022 71),Z6382,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z7246 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z522,(R Z4311 u90 90),Z522,Z522⟩,⟨(R Z1496 u125 125),(R Z5328 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6777 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3317,(R Z7399 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4730,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,Z5522,Z1736,Z1736⟩,⟨(R u107 Z2428 107),Z6910,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,Z7558,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3789,(R (R Z7761 u28 28) u116 116),Z141⟩,⟨Z1095,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1095,Z1095⟩,⟨(R u117 Z1905 117),Z5954,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),(R Z7097 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4151 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5202 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u120 Z2064 120),Z6570,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,Z4364,Z555,Z555⟩,⟨(R u96 Z1580 96),(R Z5368 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2267 u43 43),(R Z6835 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3357,(R (R Z7444 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),Z4769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5566,Z1757,Z1757⟩,⟨Z2459,(R (R Z6936 u28 28) u80 80),Z2459,Z2459⟩,⟨Z3596,(R Z7596 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R (R Z7650 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z909,Z4820,Z909,Z909⟩,⟨(R u107 Z1805 107),Z5688,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),(R Z6993 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R Z7808 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7161 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4192 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5257,Z1384,Z1384⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7322 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4546,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5411 u90 90),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2347 u125 125),(R Z6870 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3449,(R (R Z7481 u80 80) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7706,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4877,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7032 u108 108) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3980 u20 20) u84 84),(R Z7833 u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R (R Z5149 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z6278 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7198 u80 80) u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4275 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1461,Z5301,Z1461,Z1461⟩,⟨(R Z2186 u108 108),(R Z6754 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4654,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R Z7537 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7742 u28 28),(R u65 Z69 65)⟩,⟨(R u117 Z1058 117),(R (R Z5067 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5778,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2660 u116 116),(R (R Z7072 u28 28) u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5181 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6398,Z2041,Z2041⟩,⟨(R u121 Z2955 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4326,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5335 u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2253,(R (R Z6789 u80 80) u108 108),Z2253,Z2253⟩,⟨Z3322,(R (R Z7413 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4753 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5530,Z1740,Z1740⟩,⟨(R u107 Z2433 107),Z6918,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3566,(R Z7568 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3822,(R Z7772 u108 108),(R Z165 u20 20)⟩,⟨Z1103,(R (R Z5090 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1924,(R Z5990 u28 28),Z1924,Z1924⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7116 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4161 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R u120 Z2070 120),(R Z6614 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3020 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4391,Z564,Z564⟩,⟨(R u96 Z1584 96),(R Z5375 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2316,(R Z6841 u28 28),Z2316,Z2316⟩,⟨Z3382,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4774,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R Z2475 u64 64),(R Z6940 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7612,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7619 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4785 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z5661,Z1768,Z1768⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6953,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R Z188 u84 84),Z3833,Z7782,(R Z188 u84 84)⟩,⟨Z1113,(R (R Z5097 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1937,(R Z6022 u116 116),Z1937,Z1937⟩,⟨(R u62 Z2790 62),(R Z7132 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4167 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R u120 Z2076 120),(R Z6646 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3045 121),(R (R Z7303 u80 80) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z586,Z4490,Z586,Z586⟩,⟨Z1590,(R Z5390 u90 90),Z1590,Z1590⟩,⟨Z2325,Z6850,Z2325,Z2325⟩,⟨Z3390,(R Z7462 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7671 u116 116),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z4848,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1820,Z5701,Z1820,Z1820⟩,⟨Z2566,(R (R Z6999 u28 28) u116 116),Z2566,Z2566⟩⟩,⟨⟨Z270,Z3877,(R Z7815 u116 116),Z270⟩,⟨(R u7 Z1145 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),(R Z6154 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2859 120),(R (R Z7168 u108 108) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨Z2149,Z6731,Z2149,Z2149⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7336,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),Z4567,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),Z5444,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6876 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3469,Z7495,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7719 u108 108),(R u1 Z42 1)⟩,⟨Z1023,Z4893,Z1023,Z1023⟩,⟨Z1836,Z5752,Z1836,Z1836⟩,⟨Z2620,(R Z7049 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4010,(R (R Z7844 u108 108) u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5156 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2010 71),(R (R Z6334 u80 80) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),(R Z7217 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4288 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1476,(R Z5316 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2230 107),(R Z6760 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3254,Z7378,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5481,Z1723,Z1723⟩,⟨Z2404,Z6895,Z2404,Z2404⟩,⟨Z3525,Z7549,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨(R Z1894 u53 53),Z5827,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,(R (R Z7078 u80 80) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4135 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R Z5193 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2054 u56 56),(R Z6478 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2963 121),Z7265,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,Z4342,Z540,Z540⟩,⟨Z1566,(R Z5356 u90 90),Z1566,Z1566⟩,⟨Z2258,(R Z6814 u108 108),Z2258,Z2258⟩,⟨Z3337,(R Z7427 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4760 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1749,Z5537,Z1749,Z1749⟩,⟨(R u107 Z2439 107),Z6923,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3574,(R Z7589 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R (R Z7628 u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z864,(R Z4791 u90 90),Z864,Z864⟩,⟨(R Z1789 u43 43),Z5666,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩⟩,⟨⟨(R Z192 u84 84),Z3859,(R Z7789 u116 116),(R Z192 u84 84)⟩,⟨(R Z1124 u118 118),(R (R Z5104 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1950,Z6038,Z1950,Z1950⟩,⟨Z2843,(R Z7143 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4172 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5233,Z1373,Z1373⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6694 u108 108) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7309,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4512,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1605,(R Z5396 u90 90),Z1605,Z1605⟩,⟨Z2334,(R Z6859 u108 108),Z2334,Z2334⟩,⟨Z3427,(R (R Z7472 u80 80) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z7678 u108 108),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z4857,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨Z2581,Z7016,Z2581,Z2581⟩⟩,⟨⟨(R Z294 u78 78),Z3881,Z7824,(R Z294 u78 78)⟩,⟨(R u71 Z1158 71),(R (R Z5138 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z6218 u108 108),Z1977,Z1977⟩,⟨(R u117 Z2864 117),(R Z7178 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4255 u90 90),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1393,Z5272,Z1393,Z1393⟩,⟨Z2160,Z6740,Z2160,Z2160⟩,⟨(R u62 Z3181 62),Z7347,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z651,Z4588,Z651,Z651⟩,⟨(R u65 Z1692 65),Z5456,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2365 62),(R Z6883 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3475,(R Z7523 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R (R Z7728 u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R (R Z5058 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1845,Z5767,Z1845,Z1845⟩,⟨Z2651,(R Z7058 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z4022,(R (R Z7851 u108 108) u116 116),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R Z5170 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2018 71),(R Z6362 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z7236 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4294 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1487,(R Z5322 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2235 107),Z6772,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7388 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z5498,Z1729,Z1729⟩,⟨(R Z2423 u43 43),(R Z6899 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3546,Z7554,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1083,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1083,Z1083⟩,⟨(R u117 Z1900 117),Z5846,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7089,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4147 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5198 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,(R Z6542 u28 28),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7278,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4348,Z550,Z550⟩,⟨(R Z1577 u32 32),(R Z5363 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2262,(R Z6825 u108 108),Z2262,Z2262⟩,⟨Z3352,(R Z7438 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4766 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1754,Z5549,Z1754,Z1754⟩,⟨(R u107 Z2446 107),(R Z6928 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3591,(R (R Z7593 u28 28) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R Z7643 u28 28),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z4797 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1796 107),Z5681,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2541 121),Z6986,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,Z7800,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5109 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1955,(R Z6094 u116 116),Z1955,Z1955⟩,⟨(R Z2851 u53 53),Z7158,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4187 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,Z5251,Z1377,Z1377⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6714,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7314,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4530,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1643 96),(R Z5402 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2344 u125 125),(R Z6865 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,(R (R Z7477 u80 80) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R (R Z7693 u28 28) u108 108),(R u65 Z33 65)⟩,⟨Z943,Z4863,Z943,Z943⟩,⟨Z1828,Z5726,Z1828,Z1828⟩,⟨Z2586,(R Z7023 u108 108),Z2586,Z2586⟩⟩,⟨⟨(R Z298 u78 78),Z3895,(R Z7829 u108 108),(R Z298 u78 78)⟩,⟨(R u71 Z1167 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6266,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z7192 u28 28) u80 80),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4268 u90 90),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5292,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2180,(R Z6744 u108 108),Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z657 14),Z4644,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),Z6887,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3501,Z7534,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R Z7738 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1053 117),(R (R Z5063 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5773,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2657,Z7062,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4123 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5176 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2023 71),(R Z6386 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z7250 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4315,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1497 u125 125),(R Z5329 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6783 u28 28) u80 80),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3318,(R Z7402 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4732,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1737,Z5524,Z1737,Z1737⟩,⟨Z2430,Z6911,Z2430,Z2430⟩,⟨Z3551,(R Z7561 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z162 u20 20)⟩,⟨(R Z1098 u30 30),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1911 117),Z5958,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),Z7101,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4152 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R Z5203 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2067,(R Z6586 u108 108),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7288 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,Z4379,Z557,Z557⟩,⟨(R u96 Z1581 96),(R Z5371 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2268,(R Z6837 u116 116),Z2268,Z2268⟩,⟨Z3359,(R (R Z7446 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),Z4770,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5576,Z1758,Z1758⟩,⟨Z2461,(R Z6937 u80 80),Z2461,Z2461⟩,⟨Z3606,Z7599,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7654,(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4838,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5691,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),(R Z6994 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R Z7810 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5127 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z6130 u28 28),Z1963,Z1963⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7162,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4199,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨(R u121 Z2128 121),Z6724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7325,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z625,Z4558,Z625,Z625⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5417 u90 90),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2348,Z6871,Z2348,Z2348⟩,⟨Z3452,(R (R (R Z7484 u80 80) u108 108) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z7712,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4883,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1832,Z5737,Z1832,Z1832⟩,⟨(R Z2611 u118 118),(R Z7033 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3988 u90 90),(R Z7835 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5150 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z6294 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),(R (R Z7200 u80 80) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4276 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1469 u30 30),Z5302,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2187,Z6756,Z2187,Z2187⟩,⟨Z3231,Z7370,Z3231,Z3231⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4666,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7540,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R Z7743 u28 28),(R u65 Z70 65)⟩,⟨(R u117 Z1064 117),(R (R Z5068 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5782,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2661 u116 116),(R Z7073 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5182 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2045,(R Z6410 u28 28),Z2045,Z2045⟩,⟨(R u121 Z2956 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4328,Z531,Z531⟩,⟨(R u126 Z1535 126),(R Z5338 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2254,(R (R Z6791 u80 80) u116 116),Z2254,Z2254⟩,⟨Z3323,(R Z7416 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4754 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5531,Z1741,Z1741⟩,⟨(R u107 Z2434 107),Z6919,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3568,Z7572,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,Z7776,(R Z166 u20 20)⟩,⟨Z1105,(R (R Z5091 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7122,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4162 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2071,Z6618,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z7298 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4399,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1585 96),(R Z5376 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2318,(R Z6842 u28 28),Z2318,Z2318⟩,⟨Z3384,(R Z7454 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4777,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5655,Z1762,Z1762⟩,⟨(R Z2477 u64 64),(R (R Z6942 u80 80) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,Z7613,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7620,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4787 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5662,Z1771,Z1771⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6955 u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z189,Z3835,(R Z7783 u108 108),Z189⟩,⟨Z1114,(R (R Z5100 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1940,Z6029,Z1940,Z1940⟩,⟨(R u62 Z2792 62),(R (R Z7133 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4168 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,Z5223,Z1369,Z1369⟩,⟨Z2078,(R Z6674 u108 108),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7305 u80 80) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z593 u80 80),Z4494,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1591,(R Z5391 u90 90),Z1591,Z1591⟩,⟨Z2326,(R Z6852 u108 108),Z2326,Z2326⟩,⟨Z3422,(R Z7468 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7674 u108 108),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4849,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z5707,Z1821,Z1821⟩,⟨Z2573,Z7003,Z2573,Z2573⟩⟩,⟨⟨Z286,Z3878,(R Z7819 u108 108),Z286⟩,⟨(R u7 Z1146 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u118 118),(R Z6162 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2860 120),(R Z7169 u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z440,Z4232,Z440,Z440⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7337,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4568,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z5447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),(R Z6878 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7721 u116 116),(R u1 Z43 1)⟩,⟨Z1028,Z4897,Z1028,Z1028⟩,⟨Z1837,Z5761,Z1837,Z1837⟩,⟨Z2623,(R Z7051 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z4012,(R Z7845 u108 108),(R u7 Z317 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5165 u20 20) u84 84),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2012 71),(R Z6338 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),Z7221,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R Z4290 u90 90),Z493,Z493⟩,⟨Z1481,(R Z5317 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2232 107),(R Z6762 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,(R Z7381 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z710 7),Z4690,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5488,Z1724,Z1724⟩,⟨Z2409,Z6896,Z2409,Z2409⟩,⟨Z3528,(R Z7550 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R (R Z7752 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1895 u53 53),Z5831,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2669,(R (R Z7080 u80 80) u116 116),Z2669,Z2669⟩⟩,⟨⟨Z334,(R (R Z4136 u20 20) u84 84),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5194 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u56 56),Z6502,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7273,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,Z4344,Z546,Z546⟩,⟨Z1571,(R Z5357 u90 90),Z1571,Z1571⟩,⟨Z2259,(R Z6816 u116 116),Z2259,Z2259⟩,⟨Z3339,(R Z7428 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4761 u20 20) u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨(R u107 Z2440 107),Z6924,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3575,(R Z7590 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7636,(R u1 Z13 1)⟩,⟨Z869,(R Z4792 u90 90),Z869,Z869⟩,⟨(R Z1790 u43 43),Z5667,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3860,(R (R Z7792 u108 108) u116 116),Z194⟩,⟨(R Z1125 u118 118),(R (R Z5105 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,(R Z6042 u80 80),Z1951,Z1951⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7148 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4182 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,Z5234,Z1374,Z1374⟩,⟨(R u121 Z2115 121),(R Z6698 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R Z7310 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4516,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u96 Z1633 96),(R Z5397 u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2336,(R Z6861 u116 116),Z2336,Z2336⟩,⟨Z3428,(R Z7474 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7680 u116 116),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4860,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2582,Z7017,Z2582,Z2582⟩⟩,⟨⟨(R Z295 u78 78),Z3882,(R Z7825 u116 116),(R Z295 u78 78)⟩,⟨(R u71 Z1161 71),(R (R Z5140 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z6226 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2865 117),Z7181,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4256 u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1426 96),Z5275,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2161,Z6741,Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R Z7349 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z653 14),Z4624,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1694 65),Z5457,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6884,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3489,(R Z7525 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7735 u28 28),(R u65 Z63 65)⟩,⟨(R Z1048 u53 53),(R (R Z5059 u20 20) u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨Z2652,Z7059,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5171 u20 20) u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u71 Z2019 71),Z6366,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z7242,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4306 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,(R Z5325 u90 90),Z1490,Z1490⟩,⟨(R (R u107 Z2236 107) u108 108),Z6773,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7393 u108 108) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4706,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z5502,Z1734,Z1734⟩,⟨(R Z2426 u43 43),Z6900,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3547,Z7556,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R (R Z7757 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1086,Z1086⟩,⟨Z1902,Z5852,Z1902,Z1902⟩,⟨(R (R Z2692 u20 20) u56 56),Z7092,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4148 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R Z5200 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u120 Z2059 120),(R (R Z6554 u28 28) u108 108),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7279 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z551,Z4350,Z551,Z551⟩,⟨(R Z1578 u32 32),(R Z5365 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2264 u43 43),Z6832,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3353,(R (R Z7440 u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z811,(R (R Z4767 u20 20) u84 84),Z811,Z811⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨Z2451,(R Z6930 u116 116),Z2451,Z2451⟩,⟨Z3593,(R Z7594 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R Z7646 u28 28),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z4798 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1797,Z5685,Z1797,Z1797⟩,⟨(R u121 Z2542 121),(R Z6988 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R Z7801 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5110 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1957,(R Z6110 u80 80),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7159 u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4188 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5252,Z1379,Z1379⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6715,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,(R Z7316 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z605 14),Z4532,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5406 u90 90),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2345 u125 125),(R Z6867 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R Z7478 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7698,(R u65 Z34 65)⟩,⟨Z958,Z4866,Z958,Z958⟩,⟨Z1829,Z5730,Z1829,Z1829⟩,⟨Z2596,(R Z7025 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z302 7),Z3914,(R Z7830 u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6269,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7195 u80 80),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z470,(R Z4270 u90 90),Z470,Z470⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨(R Z2183 u108 108),Z6745,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),(R Z7359 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u14 Z663 14),Z4648,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1701 65),Z5463,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z6888,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3503,(R Z7535 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R (R Z7739 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1054,(R (R Z5065 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1866 u108 108),Z5774,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2658,(R Z7064 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4124 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5177 u20 20) u84 84),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2030,Z6390,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z7251 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z525,Z4322,Z525,Z525⟩,⟨(R Z1498 u125 125),(R Z5330 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6786 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3319,(R Z7405 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4751 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,Z5525,Z1738,Z1738⟩,⟨Z2431,(R Z6913 u108 108),Z2431,Z2431⟩,⟨Z3563,(R (R Z7562 u108 108) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3800,(R (R Z7765 u28 28) u108 108),Z163⟩,⟨(R Z1101 u30 30),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1914 117),Z5974,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),Z7112,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4159 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5206 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u120 Z2068 120),Z6590,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3018,(R Z7289 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z559,Z4382,Z559,Z559⟩,⟨(R u96 Z1582 96),(R Z5372 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2295,(R Z6839 u28 28),Z2295,Z2295⟩,⟨Z3373,(R (R Z7447 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),Z4772,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1759,Z5580,Z1759,Z1759⟩,⟨Z2463,(R Z6938 u80 80),Z2463,Z2463⟩,⟨Z3608,Z7606,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7667,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4839,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1814,Z5692,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6995 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R Z7812 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5128 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,Z6138,Z1965,Z1965⟩,⟨(R u120 Z2856 120),(R Z7163 u108 108),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4206,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z5260,Z1386,Z1386⟩,⟨Z2136,Z6725,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z7326,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z638,Z4560,Z638,Z638⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5420,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u62 Z2351 62),(R Z6872 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R (R Z7485 u80 80) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7713,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4884,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7038 u80 80),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3990,(R Z7837 u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R (R Z5151 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z6306 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7209,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4283 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5306,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2188 u108 108),Z6757,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3232 u64 64),Z7371,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4670,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R Z2396 u78 78),Z6892,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3519,Z7546,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7744 u28 28) u108 108),(R u65 Z71 65)⟩,⟨(R u117 Z1067 117),(R (R Z5071 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨(R Z2663 u116 116),(R Z7074 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4130 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z5185 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2048,(R Z6411 u28 28),Z2048,Z2048⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4331,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5339 u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2255,Z6800,Z2255,Z2255⟩,⟨Z3326,(R Z7417 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4756 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5532,Z1743,Z1743⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3569,(R Z7578 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z178,Z3824,Z7777,Z178⟩,⟨Z1107,(R (R Z5092 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7124 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4163 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,Z5214,Z1360,Z1360⟩,⟨(R u120 Z2072 120),(R Z6622 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3029 57),(R Z7299 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z574,Z4419,Z574,Z574⟩,⟨(R u96 Z1586 96),(R Z5377 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2319,(R Z6843 u28 28),Z2319,Z2319⟩,⟨Z3385,(R Z7455 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4778,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5656,Z1763,Z1763⟩,⟨(R Z2480 u64 64),(R (R Z6944 u80 80) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3612,(R Z7614 u108 108),Z3612,Z3612⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37076 ok37076)
