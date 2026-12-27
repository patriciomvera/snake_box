import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s23717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8053391384) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 8053768244) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 7305658333195195957270) (lf 14027448523) (lf 14027448523)) (lf 3195163)) (node (node (lf 106507) (lf 774704905868115996) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 119852807929932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794139) (lf 972891879862042662) (lf 1794139) (lf 1794139)) (lf 3440987)) (node (node (lf 14027202705) (lf 8053489704) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 8781316786604770230280) (lf 101717107859607) (lf 101717107859607)) (lf 1941701) (lf 9060401176)) (node (node (lf 2214830101) (lf 8043735273822407524396) (lf 2214830101) (lf 2214830101)) (node (lf 106115624272048) (lf 6493920523659648335884) (lf 106115624272048) (lf 106115624272048)) (lf 1728691) (lf 100064618528822))) (node (node (node (lf 1335431) (lf 7516618776) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 139646433427508) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192781) (lf 8191291199919214952470) (lf 62128917192781) (lf 62128917192781)) (lf 3326247)) (node (node (lf 6346382602072256233604) (lf 8043600157037493141532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 9371954912317672259668) (lf 12819243183) (lf 12819243183)) (node (lf 990912328639266970) (lf 7674737344151785357360) (lf 990912328639266970) (lf 990912328639266970)) (lf 3342703)) (node (node (lf 1220629) (lf 139646433067048) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 972865489569316872) (lf 12886417590) (lf 12886417590)) (lf 61030076801099) (lf 85769960259595)) (node (node (lf 990878240020267148) (lf 8634085127377715462188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 7305676342096147333132) (lf 1613893) (lf 1613893)) (lf 1941725) (lf 105561169854475))) (node (node (node (lf 4630683653) (lf 139646433067032) (lf 4630683653) (lf 4630683653)) (node (lf 1333088032240467976) (lf 1008906378532274230) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295916739) (lf 8191237162221244547104) (lf 14295916739) (lf 14295916739)) (lf 3244351)) (node (node (lf 1433745) (lf 85769423781916) (lf 1433745) (lf 1433745)) (node (lf 62125695639569) (lf 1053962167626055770) (lf 62125695639569) (lf 62125695639569)) (node (lf 140202833862875) (lf 999913478834339920) (lf 140202833862875) (lf 140202833862875)) (lf 3506553)) (node (node (lf 84022336846697872777953286) (lf 981879282806980652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 368669) (lf 7674638242969750470664) (lf 368669) (lf 368669)) (lf 15906726061) (lf 94563100622859)) (node (node (lf 14966595743) (lf 1053942375476805684) (lf 14966595743) (lf 14966595743)) (node (lf 180325276237892) (lf 7231844334202947633172) (lf 180325276237892) (lf 180325276237892)) (lf 3227907) (lf 9060679766))) (node (node (node (lf 581639) (lf 85765396955164) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 954868682172563520) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330671253) (lf 7674737337554715590692) (lf 121510330671253) (lf 121510330671253)) (lf 3375437)) (node (node (lf 5435957261) (lf 85769960947740) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 7674476113383164837896) (lf 1466531) (lf 1466531)) (node (lf 1585320401457250336) (lf 8191291226307494019142) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 9060401163)) (node (node (lf 1269787) (lf 7822284272944942678060) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 7453376393276635529224) (lf 17114325175) (lf 17114325175)) (lf 17114718383) (lf 9060401204)) (node (node (lf 87046201075363972919820304) (lf 123151745384500) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 7674728321559367811092) (lf 42336231399437) (lf 42336231399437)) (lf 3162383) (lf 139646433427467)))) (node (node (node (node (lf 286731) (lf 1008900880973791256) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 119854284357684) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 891813891356016662) (lf 13893198023) (lf 13893198023)) (lf 3326235)) (node (node (lf 1155211) (lf 85767007666204) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 119854284357708) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 7305703380186586021930) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375457)) (node (node (lf 1812111379) (lf 1144014369366392872) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 7674521149379438624776) (lf 105015642742935) (lf 105015642742935)) (lf 2023663) (lf 9060679704)) (node (node (lf 88521223397517) (lf 954857687056285740) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 7305577262904345001996) (lf 4765294659) (lf 4765294659)) (lf 8121147479) (lf 1053942375476805639))) (node (node (node (lf 1335443) (lf 954863182198259736) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 8043645207327418089526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123159329751184) (lf 7674737332057157451802) (lf 123159329751184) (lf 123159329751184)) (lf 3244331)) (node (node (lf 385041) (lf 819740902141902876) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 119854821228630) (lf 16040452267) (lf 16040452267)) (node (lf 15101305045) (lf 891817192172601406) (lf 15101305045) (lf 15101305045)) (lf 3457393)) (node (node (lf 46732801187861) (lf 7516897320) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819194011) (lf 7674584199774221926408) (lf 12819194011) (lf 12819194011)) (lf 1630363545428901930) (lf 3489988619)) (node (node (lf 2214846487) (lf 1053936878321745964) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 936849886958714892) (lf 14295802051) (lf 14295802051)) (lf 1720444884563640414) (lf 128649974611979))) (node (node (node (lf 11074084997) (lf 7516897304) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 8634085132875273601078) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 972891879459389472) (lf 981901281160872082) (lf 981901281160872082)) (lf 3440961)) (node (node (lf 1695883) (lf 8634031075386093895708) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1144034160576233562) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202699612319) (lf 8191237178713918963774) (lf 140202699612319) (lf 140202699612319)) (lf 3416479)) (node (node (lf 819742003734659206) (lf 94566053478444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 936849886690279432) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 62129856929871) (lf 1008900880973791243)) (node (node (lf 12819095703) (lf 105558217064500) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 7305649324896429572116) (lf 58829979623499) (lf 58829979623499)) (lf 3514795) (lf 1144034160575987719))) (node (node (node (lf 1630343) (lf 1008892084880736284) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 981890279936835648) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573102740) (lf 828759099599880230) (lf 990910679573102740) (lf 990910679573102740)) (lf 3490125)) (node (node (lf 3288604689) (lf 1008900880973791272) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 5903624711100845686792) (lf 1499191) (lf 1499191)) (lf 123710025179345) (lf 9060024344)) (node (node (lf 120407194837147) (lf 8633941012189639344172) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588483047582) (lf 8781541966586139164680) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 202317723713584) (lf 123151745187851)) (node (node (lf 123708011454623) (lf 139646433067060) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920055308) (lf 8191246162823429537812) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3293455) (lf 864776894657298456)))) (node (node (node (node (lf 548899) (lf 100059182432280) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 123152819290164) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 7305793441184017317910) (lf 16040714439) (lf 16040714439)) (lf 3277089)) (node (node (lf 1155085) (lf 1008892084880834588) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1144037459110920268) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350171) (lf 882806693846089776) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 10403094675) (lf 105560632983592) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7231817306008113594376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2023591) (lf 85765396856839)) (node (node (lf 121506572230797) (lf 1053936877918928940) (lf 121506572230797) (lf 121506572230797)) (node (lf 6644359235) (lf 8191020978444014092300) (lf 6644359235) (lf 6644359235)) (lf 7986667575) (lf 1144014369366392839))) (node (node (node (lf 1089541) (lf 1008911876090232856) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1008906378532192310) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15034097808) (lf 7305703374689027883040) (lf 15034097808) (lf 15034097808)) (lf 3178801)) (node (node (lf 385031) (lf 8043645193033766928412) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 1144037459110920278) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 118760410644548) (lf 1826911) (lf 1826911)) (lf 3391859)) (node (node (lf 85771907383428) (lf 128650377510952) (lf 85771907383428) (lf 85771907383428)) (node (lf 12752076954) (lf 7305658325498614562824) (lf 12752076954) (lf 12752076954)) (lf 130307900137643) (lf 9060401192)) (node (node (lf 4228112411) (lf 1144008871808729132) (lf 4228112411) (lf 4228112411)) (node (lf 5839052867) (lf 7674737324360576057356) (lf 5839052867) (lf 5839052867)) (lf 140203773386943) (lf 139647037456460))) (node (node (node (lf 13221601413) (lf 1144034160575987736) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 1053942376416755766) (lf 11611234467) (lf 11611234467)) (node (lf 186922681532436) (lf 828759099465662500) (lf 186922681532436) (lf 186922681532436)) (lf 3260743)) (node (node (lf 1433759) (lf 85769960734748) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 1144037459111051360) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9371954918371161129118) (lf 8191246189211708604484) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3441023)) (node (node (lf 819742003734659206) (lf 7822239236948668891180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 7305766411889671651336) (lf 12953575607) (lf 12953575607)) (lf 13503521126143666798638) (lf 1144008871808172043)) (node (node (lf 53328528793629) (lf 1008911876090232884) (lf 53328528793629) (lf 53328528793629)) (node (lf 129207314768067) (lf 7674593213570546450452) (lf 129207314768067) (lf 129207314768067)) (lf 3211529) (lf 123152819290123))) (node (node (node (lf 2751668233) (lf 7084324429206577840156) (lf 2751668233) (lf 2751668233)) (node (lf 130303739125925) (lf 105561170247744) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 118759605190694) (lf 65426780905495) (lf 65426780905495)) (lf 3424597)) (node (node (lf 10805715085) (lf 100059182432296) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 828743704423596040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123709890961569) (lf 100059182202887)) (node (node (lf 14698143899) (lf 954857684640301100) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 8781587002582412951560) (lf 35738356162593) (lf 35738356162593)) (lf 974947) (lf 128652189450292)) (node (node (lf 123708011454609) (lf 1053958868151468084) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 999917874464931860) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 85769960259608)))) (node (node (node (node (lf 1204357) (lf 5771788312) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 128650914381876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6510223439) (lf 972886381230080022) (lf 6510223439) (lf 6510223439)) (lf 3211559)) (node (node (lf 81000834017446539126980612) (lf 1144000075715215388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 981901274516242516) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 7305766433879904206896) (lf 120410684874907) (lf 120410684874907)) (lf 3457387)) (node (node (lf 14161207443) (lf 123151745384488) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 828750301493461000) (lf 12886417590) (lf 12886417590)) (lf 16040648871) (lf 85767007469579)) (node (node (lf 121506572181645) (lf 8634058105779951190060) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 6272586616372495335436) (lf 14161584323) (lf 14161584323)) (lf 25233924214) (lf 981890277923356683))) (node (node (node (lf 4630585349) (lf 5771984920) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 8265096208204882935862) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 118759605141536) (lf 6107619411) (lf 6107619411)) (lf 3391797)) (node (node (lf 81605370723245044590002182) (lf 954848888547278876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 1008926170815397978) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701903) (lf 999907981276201030) (lf 69825498701903) (lf 69825498701903)) (lf 3408249)) (node (node (lf 954848892909928580) (lf 864785690750517292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532525) (lf 7231889363602151653384) (lf 532525) (lf 532525)) (lf 1071986469458493610) (lf 94561490010119)) (node (node (lf 6375858207) (lf 954863182198259764) (lf 6375858207) (lf 6375858207)) (node (lf 5436399685) (lf 7305586274501646270484) (lf 5436399685) (lf 5436399685)) (lf 140203706269886) (lf 1008922874092453972))) (node (node (node (lf 1105927) (lf 1144037459110920216) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 954868679890862144) (lf 15771984035) (lf 15771984035)) (node (lf 117112149942421) (lf 118759605174308) (lf 117112149942421) (lf 117112149942421)) (lf 3457353)) (node (node (lf 1187857) (lf 9371927859933582409756) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 5460866824533992112136) (lf 3691421747) (lf 3691421747)) (node (lf 53332689952801) (lf 999917877686157380) (lf 53332689952801) (lf 53332689952801)) (lf 85770966892555)) (node (node (lf 18143619751945) (lf 819749697698054188) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117047) (lf 7453367386077380771848) (lf 140200686117047) (lf 140200686117047)) (lf 16040943823) (lf 5100699659)) (node (node (lf 53328528744465) (lf 1144019866924613684) (lf 53328528744465) (lf 53328528744465)) (node (lf 1053962173196812426) (lf 936849887495585812) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 3178765) (lf 128650914381835))) (node (node (node (lf 9195012228) (lf 8043555121041219354652) (lf 9195012228) (lf 9195012228)) (node (lf 130304007577741) (lf 1008922871206674508) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034163412) (lf 8191237165519779430438) (lf 15034163412) (lf 15034163412)) (lf 3424599)) (node (node (lf 11879456905) (lf 119852807651368) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 7453151213295266594824) (lf 101717107957911) (lf 101717107957911)) (lf 1013431976714764448) (lf 105562176487448)) (node (node (lf 18143888236565) (lf 94565516804140) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 5903624713299868942348) (lf 106115691389089) (lf 106115691389089)) (lf 679987) (lf 139647037456436)) (node (node (lf 8265006124671624773776) (lf 119852807929908) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449731147) (lf 7305631311597431685142) (lf 7449731147) (lf 7449731147)) (lf 3293463) (lf 105557411561496))))) (node (node (node (node (node (lf 155653) (lf 94561490010136) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 139646433148980) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 828759098526138390) (lf 14027448519) (lf 14027448519)) (lf 3244315)) (node (node (lf 221195) (lf 9371720694350722990108) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 139646433149004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 8191291208715307974694) (lf 52232909840411) (lf 52232909840411)) (lf 3473755)) (node (node (lf 7674638256168252833928) (lf 139646432870440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 828744803935240200) (lf 135802102669463) (lf 135802102669463)) (lf 1941669) (lf 119855827861528)) (node (node (lf 2214830093) (lf 8265096202707324796972) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272032) (lf 828743704692031500) (lf 106115624272032) (lf 106115624272032)) (lf 16510501042) (lf 981884780365135879))) (node (node (node (lf 1597575) (lf 8053489688) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 864791189114060854) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 1071975468637208598) (lf 7584096337) (lf 7584096337)) (lf 3457321)) (node (node (lf 702640716170477700) (lf 8264961085922410414108) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 1053958868554301524) (lf 16040468655) (lf 16040468655)) (node (lf 15101305051) (lf 972886382974910512) (lf 15101305051) (lf 15101305051)) (lf 3375473)) (node (node (lf 29139004497941) (lf 1053958868151468072) (lf 29139004497941) (lf 29139004497941)) (node (lf 1573049) (lf 8191075019440519381000) (lf 1573049) (lf 1573049)) (lf 61030076604459) (lf 85771236081692)) (node (node (lf 990879889489035404) (lf 1008900882047959084) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5167947843) (lf 7305703363693911605260) (lf 5167947843) (lf 5167947843)) (lf 1933532) (lf 1144019866924613643))) (node (node (node (lf 4630814725) (lf 116555749425176) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732508168) (lf 8634058111277509328950) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14295916691) (lf 7674737335355692335136) (lf 14295916691) (lf 14295916691)) (lf 3277119)) (node (node (lf 1695889) (lf 85769960652828) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 9371999951612480929882) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140202833862863) (lf 1071971072872398928) (lf 140202833862863) (lf 140202833862863)) (lf 3539321)) (node (node (lf 84023517438318590189256710) (lf 1008900880973856812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 972874285662470152) (lf 1564735) (lf 1564735)) (lf 1941677) (lf 954857684640038923)) (node (node (lf 10671579287) (lf 100063074762804) (lf 10671579287) (lf 10671579287)) (node (lf 180325276237832) (lf 7305631310497920057364) (lf 180325276237832) (lf 180325276237832)) (lf 3318163) (lf 8053768203))) (node (node (node (lf 1122439) (lf 819740897712603164) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 981890277923536960) (lf 24741897609229) (lf 24741897609229)) (node (lf 990910679573217476) (lf 972886382169604132) (lf 990910679573217476) (lf 990910679573217476)) (lf 3391821)) (node (node (lf 2214731785) (lf 1144000075715772444) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 972854494452875272) (lf 1466515) (lf 1466515)) (node (lf 193520556703776) (lf 999917877820375110) (lf 193520556703776) (lf 193520556703776)) (lf 123154362793995)) (node (node (lf 10404098780955983101962) (lf 864785692227010604) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114325167) (lf 7674737322161552801800) (lf 17114325167) (lf 17114325167)) (lf 1144045712696787118) (lf 5771788299)) (node (node (lf 87046201075363972919787536) (lf 128649974612020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 972885281584218132) (lf 44535388872717) (lf 44535388872717)) (lf 3211535) (lf 85764591550488)))) (node (node (node (node (lf 548875) (lf 94565516541976) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 119854821228596) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 936849887629803542) (lf 14966972619) (lf 14966972619)) (lf 3178785)) (node (node (lf 1269899) (lf 954848888547082268) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 119854821228620) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 7305793452179133595690) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408225)) (node (node (lf 3422724115) (lf 954868679756480552) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 972859992011096072) (lf 135801968320663) (lf 135801968320663)) (lf 1958087) (lf 8053260299)) (node (node (lf 121506840682651) (lf 9371900847131911159852) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 7453151215494289850380) (lf 5033730115) (lf 5033730115)) (lf 8121147447) (lf 1053942375476805643))) (node (node (node (lf 1597587) (lf 1008906378532012056) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 8633941017687197483062) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027440272) (lf 7305649331493499338784) (lf 14027440272) (lf 14027440272)) (lf 3309867)) (node (node (lf 647185) (lf 864776895462899740) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1053965465221333078) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 891820490707484740) (lf 15101304989) (lf 15101304989)) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 119854284357672) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12013887643) (lf 972867688592605192) (lf 12013887643) (lf 12013887643)) (lf 1630361895557480490) (lf 100059182333959)) (node (node (lf 4228128799) (lf 1053936878858616876) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 7305766414088694906892) (lf 14295801989) (lf 14295801989)) (lf 1720444884563640382) (lf 7516815371))) (node (node (node (lf 13221568645) (lf 1008926169741606936) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1008906379606097974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 828753601907441700) (lf 1744981) (lf 1744981)) (lf 3457347)) (node (node (lf 1302663) (lf 954848890426392604) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1053965466160939104) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621479630) (lf 7674737351848366751806) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359103)) (node (node (lf 86871553228934) (lf 1144008871808237612) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 118759604944904) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 69826572574799) (lf 1053936877918584843)) (node (node (lf 14966579351) (lf 954868679756480564) (lf 14966579351) (lf 14966579351)) (node (lf 58829174300739) (lf 7674584206371291693076) (lf 58829174300739) (lf 58829174300739)) (lf 3547567) (lf 1144034160575987723))) (node (node (node (lf 2751537157) (lf 85769423487004) (lf 2751537157) (lf 2751537157)) (node (lf 97318390292621) (lf 9371927879724791709760) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 7305703377987562766374) (lf 52232641470535) (lf 52232641470535)) (lf 3342673)) (node (node (lf 5436088337) (lf 1053936877918584872) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 6051198663690790535176) (lf 30239992635415) (lf 30239992635415)) (lf 123710025179297) (lf 94567060045848)) (node (node (lf 10537361555) (lf 864785693971841068) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 7674755336560062316552) (lf 1581121) (lf 1581121)) (lf 1657386792661942320) (lf 123154631229492)) (node (node (lf 106113677893777) (lf 116554004594740) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695823) (lf 972891878654083092) (lf 1695823) (lf 1695823)) (lf 3326223) (lf 85767007469592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411659800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 123153356161076) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 7674728322658879438870) (lf 16040845519) (lf 16040845519)) (lf 3195173)) (node (node (lf 42334217805837) (lf 1053928081825628188) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 128650914381900) (lf 4228243499) (lf 4228243499)) (node (lf 121510733439131) (lf 891813893100847152) (lf 121510733439131) (lf 121510733439131)) (lf 3359083)) (node (node (lf 14161191059) (lf 105561169854504) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7305604282303086018568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1630375) (lf 85770967089180)) (node (node (lf 88521223348365) (lf 94565516886060) (lf 88521223348365) (lf 88521223348365)) (node (lf 97322144410151951708749891) (lf 8781316788803793485836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2089207) (lf 1144014369366392843))) (node (node (node (lf 872488965) (lf 1053947873035026456) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 1053942375476985910) (lf 11745419427) (lf 11745419427)) (node (lf 1728595) (lf 882806692772347936) (lf 1728595) (lf 1728595)) (lf 3211569)) (node (node (lf 385055) (lf 8633941003393546321948) (lf 385055) (lf 385055)) (node (lf 62125695688745) (lf 128650914381910) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690034775) (lf 999906881764573252) (lf 53332690034775) (lf 53332690034775)) (lf 3473779)) (node (node (lf 954848892909928580) (lf 8053981224) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11946770586) (lf 7674593206973476683784) (lf 11946770586) (lf 11946770586)) (lf 131407411765419) (lf 123154362794024)) (node (node (lf 6375596059) (lf 1144008871808794668) (lf 6375596059) (lf 6375596059)) (node (lf 5839118407) (lf 972886380558991372) (lf 5839118407) (lf 5839118407)) (lf 140204243271902) (lf 116557292945492))) (node (node (node (lf 11074183301) (lf 1053965465221333016) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9371999931821271629878) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530437) (lf 7305703376888051138596) (lf 119311307530437) (lf 119311307530437)) (lf 3293511)) (node (node (lf 1695903) (lf 8634058096983858167836) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 1144037459111116896) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144037465621381278) (lf 7674755369545411149892) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3473791)) (node (node (lf 18143619768341) (lf 8043600165833586163756) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 7674701293364533772296) (lf 12953575599) (lf 12953575599)) (lf 13503584177088541343790) (lf 100059182432267)) (node (node (lf 53328528793625) (lf 1053947873035026484) (lf 53328528793625) (lf 53328528793625)) (node (lf 981897982089117834) (lf 972868788909555732) (lf 981897982089117834) (lf 981897982089117834)) (lf 3227913) (lf 123154362990688))) (node (node (node (lf 79790579942186610048679940) (lf 774704902915325980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125901) (lf 1144019866925006912) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672326) (lf 7305766428382346068006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473749)) (node (node (lf 11879456909) (lf 105557411659816) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7010429355525432049672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123709890896033) (lf 100064618266648)) (node (node (lf 14698111123) (lf 981879282807177260) (lf 14698111123) (lf 14698111123)) (node (lf 4362477601) (lf 999917873659625480) (lf 4362477601) (lf 4362477601)) (lf 974931) (lf 7516618763)) (node (node (lf 864779649745649808) (lf 116555749425204) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449747535) (lf 7305604289999667413014) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 1144000075715018776)))) (node (node (node (node (lf 1335429) (lf 119852807651352) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 1144042956669141044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7583965263) (lf 8191246163922941165590) (lf 7583965263) (lf 7583965263)) (lf 3227943)) (node (node (lf 95117487743109) (lf 7084369465202851627036) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600047) (lf 8634085149367948017748) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867210) (lf 7305793455477668479024) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506539)) (node (node (lf 12013756563) (lf 128649974612008) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 7231844327605877866504) (lf 12886417590) (lf 12886417590)) (lf 16577519783) (lf 954848891969896476)) (node (node (lf 720662262378037388) (lf 981879284283686956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 7305604284502109274124) (lf 13624729795) (lf 13624729795)) (lf 25233924214) (lf 1008911878707740736))) (node (node (node (lf 1409392645) (lf 123151745384472) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 8634031089679745056822) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151171) (lf 7305766425083811184672) (lf 5839151171) (lf 5839151171)) (lf 3473717)) (node (node (lf 1187979) (lf 981870486714155036) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1008926171352268890) (lf 62126769446957) (lf 62126769446957)) (node (lf 69825498701855) (lf 936859785516154954) (lf 69825498701855) (lf 69825498701855)) (lf 3424633)) (node (node (lf 116558702747780) (lf 94563100688428) (lf 116558702747780) (lf 116558702747780)) (node (lf 532509) (lf 7305676339897124077576) (lf 532509) (lf 532509)) (lf 129758144315562) (lf 94561490010123)) (node (node (lf 10805829787) (lf 100061329932340) (lf 10805829787) (lf 10805829787)) (node (lf 4765294601) (lf 7674521155976508391444) (lf 4765294601) (lf 4765294601)) (lf 1148553160883421374) (lf 116556286296075))) (node (node (node (lf 73735) (lf 128650914381848) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 8043735284817523802176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237829) (lf 7305766427282834440228) (lf 121510599237829) (lf 121510599237829)) (lf 3490121)) (node (node (lf 1140957193) (lf 1008892085954936860) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 828739306377019400) (lf 1499315) (lf 1499315)) (node (lf 193520556818512) (lf 7674755370644922777670) (lf 193520556818512) (lf 193520556818512)) (lf 9060024331)) (node (node (lf 1261021641035644936) (lf 819749698234925100) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200686117039) (lf 7674728314962298044424) (lf 140200686117039) (lf 140200686117039)) (lf 16040943791) (lf 9328754740)) (node (node (lf 53330676293657) (lf 116553870311476) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478159274122) (lf 118759605043220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195149) (lf 128652189565034))) (node (node (node (lf 9664798854) (lf 8264916049926136627228) (lf 9664798854) (lf 9664798854)) (node (lf 130303739076749) (lf 1053958868151468108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777876) (lf 7674737338654227218470) (lf 1777876) (lf 1777876)) (lf 3490135)) (node (node (lf 14026940553) (lf 123151745187880) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 7674512142180183867400) (lf 105015777091751) (lf 105015777091751)) (lf 1013431976714698912) (lf 105557411430411)) (node (node (lf 15944730714125) (lf 94566053675052) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 6051198665889813790732) (lf 106115691323553) (lf 106115691323553)) (lf 1666396739890462770) (lf 139646432870411)) (node (node (lf 1008911880453079184) (lf 123151745466420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6375989319) (lf 7674566193072293806102) (lf 6375989319) (lf 6375989319)) (lf 3326231) (lf 5100601368))))) (node (node (node (node (node (lf 286725) (lf 864785690750451736) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 1008926169741606964) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 7305703369191469744150) (lf 14966989007) (lf 14966989007)) (lf 3277083)) (node (node (lf 352267) (lf 819740897712701468) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 1008926169741606988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224275530) (lf 999917875672891430) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490139)) (node (node (lf 1204243) (lf 100060658843688) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 7231799291609604079624) (lf 105015642841255) (lf 105015642841255)) (lf 1613989) (lf 123154362794008)) (node (node (lf 1946329101) (lf 8634031084182186917932) (lf 1946329101) (lf 1946329101)) (node (lf 106115624206496) (lf 7010429357724455305228) (lf 106115624206496) (lf 106115624206496)) (lf 2023543) (lf 981884783385329718))) (node (node (node (lf 1204363) (lf 139646432870424) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 7822284278442500816950) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553901350691461298487312) (lf 7305631313796454940698) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3162411)) (node (node (lf 774698310208405636) (lf 8633895967397272535068) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 1053958869091172436) (lf 11745452199) (lf 11745452199)) (node (lf 14832853205) (lf 8191246178216592326704) (lf 14832853205) (lf 14832853205)) (lf 3408241)) (node (node (lf 46731190542357) (lf 116555749425192) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259563) (lf 828752500516749320) (lf 12819259563) (lf 12819259563)) (lf 1630363545429098570) (lf 1144000075715018763)) (node (node (lf 1302559) (lf 1008900882584829996) (lf 1302559) (lf 1302559)) (node (lf 5704818755) (lf 882806691430170636) (lf 5704818755) (lf 5704818755)) (lf 2089087) (lf 9060401228))) (node (node (node (lf 9463472261) (lf 116556286296088) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732491784) (lf 981884781841825846) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 972886381901168672) (lf 14698569923) (lf 14698569923)) (lf 3309887)) (node (node (lf 1302667) (lf 1144000075715411996) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 119854821408858) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 140202833862815) (lf 122060287705182) (lf 140202833862815) (lf 140202833862815)) (lf 3187075)) (node (node (lf 84023517546408279848181766) (lf 1053936877918650412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 882806691161735176) (lf 69823350956087) (lf 69823350956087)) (lf 1957999) (lf 94563771711499)) (node (node (lf 12819095707) (lf 100063611633716) (lf 12819095707) (lf 12819095707)) (node (lf 180325276221448) (lf 7674566191972782178324) (lf 180325276221448) (lf 180325276221448)) (lf 3350935) (lf 139647037456470))) (node (node (node (lf 1237127) (lf 864776894657396764) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 8634058116775067467840) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217428) (lf 972891879727824932) (lf 990910679573217428) (lf 990910679573217428)) (lf 3440973)) (node (node (lf 3288473609) (lf 94561490010152) (lf 3288473609) (lf 3288473609)) (node (lf 3557072917) (lf 5534689829625983565832) (lf 3557072917) (lf 3557072917)) (node (lf 123710025212121) (lf 8191291228506517274698) (lf 123710025212121) (lf 123710025212121)) (lf 85770966892568)) (node (node (lf 10404368998033136959498) (lf 8043645201829859950636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325151) (lf 972886380290555912) (lf 17114325151) (lf 17114325151)) (lf 62129856716849) (lf 119852807651339)) (node (node (lf 106113677910173) (lf 7516815412) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495239061920104516) (lf 7674737328758622568468) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3244303) (lf 774704900767711256)))) (node (node (node (node (lf 286739) (lf 94566053412888) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1144034160575987764) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 118759605059606) (lf 16040714443) (lf 16040714443)) (lf 3211553)) (node (node (lf 1400971) (lf 85767678754844) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1144034160575987788) (lf 4228259887) (lf 4228259887)) (node (lf 12765570287405265141786) (lf 7674728333653995716650) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440993)) (node (node (lf 1812127763) (lf 105558888153128) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 8191029983444245594120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1958055) (lf 139647037456408)) (node (node (lf 86322065875085) (lf 981879282807259180) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 7674512144379207122956) (lf 5033746499) (lf 5033746499)) (lf 8523800663) (lf 100064618741814))) (node (node (node (lf 1597603) (lf 100063074762776) (lf 1597603) (lf 1597603)) (node (lf 10846928731713944436742) (lf 864791191529979958) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 123159329751184) (lf 7305658338692754096160) (lf 123159329751184) (lf 123159329751184)) (lf 3326251)) (node (node (lf 385035) (lf 7822284264148849655836) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 123152819290198) (lf 16040452263) (lf 16040452263)) (node (lf 14832803997) (lf 909834889216999492) (lf 14832803997) (lf 14832803997)) (lf 3506545)) (node (node (lf 83418980732527781374738436) (lf 1144034160575987752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12752142506) (lf 828753600028393480) (lf 12752142506) (lf 12752142506)) (lf 131407546245323) (lf 100059182333963)) (node (node (lf 6375612447) (lf 9371999926323713490988) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 7305793435686459179020) (lf 116561454579844) (lf 116561454579844)) (lf 1720444884563509310) (lf 9060679756))) (node (node (node (lf 10000375941) (lf 119854284357656) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 9371954895824997842998) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 186922681647172) (lf 7305658340891777351716) (lf 186922681647172) (lf 186922681647172)) (lf 3211591)) (node (node (lf 1433735) (lf 954848890963263516) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 9371999954911015813216) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008928926708908190) (lf 7674737355146901635140) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3383707)) (node (node (lf 100065692762246) (lf 7084369473998944649260) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 999900281473581064) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69826572574767) (lf 94565516541963)) (node (node (lf 14966841503) (lf 105558888153140) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 972867689397911572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3383707) (lf 1053965465221333003))) (node (node (node (lf 1677860873) (lf 774704901304713244) (lf 1677860873) (lf 1677860873)) (node (lf 130304007577771) (lf 1008911877701107776) (lf 130304007577771) (lf 130304007577771)) (node (lf 47834326425623) (lf 891813892429758502) (lf 47834326425623) (lf 47834326425623)) (lf 3375445)) (node (node (lf 5436219409) (lf 94565516541992) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 6124985639985762959368) (lf 34638307581975) (lf 34638307581975)) (lf 123710025113761) (lf 3489857543)) (node (node (lf 120407060603027) (lf 864785694508711980) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 972891877848776712) (lf 4362592305) (lf 4362592305)) (lf 1657386792661942320) (lf 128651921014836)) (node (node (lf 123705863938193) (lf 981901273039798324) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436465227) (lf 8191291198819703324692) (lf 5436465227) (lf 5436465227)) (lf 3195157) (lf 954848888546885656)))) (node (node (node (node (lf 1106053) (lf 5100699672) (lf 1106053) (lf 1106053)) (node (lf 801734203301724323) (lf 1144037459110920244) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1712209) (lf 8191237156723686408214) (lf 1712209) (lf 1712209)) (lf 3227941)) (node (node (lf 80999653353768227677749252) (lf 85769423585308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 8053981260) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 936849889374634032) (lf 122610245066907) (lf 122610245066907)) (lf 3391851)) (node (node (lf 10403111059) (lf 116553870311464) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 7674539163777948139528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577847495) (lf 85765396856843)) (node (node (lf 121506840682645) (lf 1144008871808516140) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 7305586270103599759372) (lf 13356277955) (lf 13356277955)) (lf 17114783927) (lf 954868679756480523))) (node (node (node (lf 1409359877) (lf 105560632983576) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 100063074943030) (lf 12282290339) (lf 12282290339)) (node (lf 5839167571) (lf 891813892027105312) (lf 5839167571) (lf 5839167571)) (lf 3309873)) (node (node (lf 647199) (lf 864776897878818844) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 139646433427542) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701915) (lf 936857586492899398) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 116558702747794) (lf 139646433361960) (lf 116558702747794) (lf 116558702747794)) (node (lf 104465551409306) (lf 972868788104249352) (lf 104465551409306) (lf 104465551409306)) (lf 130857723322570) (lf 128652189450280)) (node (node (lf 4228112407) (lf 864791188308672564) (lf 4228112407) (lf 4228112407)) (node (lf 12027664488512300269574) (lf 972891878117212172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140204243271870) (lf 1008922871206674439))) (node (node (node (lf 13221666949) (lf 123152819290136) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 1144014369366868022) (lf 11745452195) (lf 11745452195)) (node (lf 119311307530389) (lf 891813892295540772) (lf 119311307530389) (lf 119311307530389)) (lf 3342663)) (node (node (lf 1695919) (lf 981870488190664732) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 128650914431082) (lf 105564995944592) (lf 105564995944592)) (node (lf 1144036915530023070) (lf 972891881875308612) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3506559)) (node (node (lf 13745439023113) (lf 8264961094718503436332) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 972881982243979272) (lf 12953575583) (lf 12953575583)) (lf 13503584176538449985582) (lf 105557411659787)) (node (node (lf 53328528777241) (lf 105560632983604) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053955576127045770) (lf 882806691967041556) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3260681) (lf 123153356161035))) (node (node (node (lf 79174032212100) (lf 7822194192156302082076) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 1144019866925072448) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 7305793449980110340134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490133)) (node (node (lf 14026940557) (lf 5100699688) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 7231790284410349322248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123709622460577) (lf 100059182202891)) (node (node (lf 8043492070650799079562) (lf 1008900880974053420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 5534689831825006821388) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 974899) (lf 8053489675)) (node (node (lf 1008894837821505680) (lf 116556286296116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 828750302432985110) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 94560953106456)))) (node (node (node (node (lf 1597573) (lf 123151745187864) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8053981236) (lf 11611185315) (lf 11611185315)) (node (lf 6510223437) (lf 972888580253368342) (lf 6510223437) (lf 6510223437)) (lf 3260711)) (node (node (lf 95118293082253) (lf 819740899189112860) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 1008922872280514644) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867162) (lf 7674728336952530599984) (lf 999920078253867162) (lf 999920078253867162)) (lf 3285391)) (node (node (lf 14161240211) (lf 7516815400) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 7305631303900850290696) (lf 12886417590) (lf 12886417590)) (lf 135255903748262) (lf 1053928081825431563)) (node (node (lf 990879889489084564) (lf 981879284820557868) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (lf 25233924214) (lf 1053947873035026443))) (node (node (node (lf 2483134469) (lf 7516815384) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 954863184077553718) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151123) (lf 7305793446681575456800) (lf 5839151123) (lf 5839151123)) (lf 3359031)) (node (node (lf 1187975) (lf 1008892084881031196) (lf 1187975) (lf 1187975)) (node (lf 62125695672337) (lf 9371954915616207143002) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364451415) (lf 999910180299456586) (lf 69825364451415) (lf 69825364451415)) (lf 3449251)) (node (node (lf 47830836387863) (lf 954857684640104492) (lf 47830836387863) (lf 47830836387863)) (node (lf 434221) (lf 828759097586614280) (lf 434221) (lf 434221)) (lf 130857655943338) (lf 819749693805658123)) (node (node (lf 10805829783) (lf 981884780365135924) (lf 10805829783) (lf 10805829783)) (node (lf 5436399625) (lf 972859992816402452) (lf 5436399625) (lf 5436399625)) (lf 3162371) (lf 119855827861590))) (node (node (node (lf 188423) (lf 139646433427480) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8265096213702441074752) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 7305793448880598712356) (lf 121510599237781) (lf 121510599237781)) (lf 3195211)) (node (node (lf 2214731789) (lf 1008892086491807772) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 7231754255613330292744) (lf 12282388643) (lf 12282388643)) (node (lf 193520556818464) (lf 8191264204709729747014) (lf 193520556818464) (lf 193520556818464)) (lf 100064618266635)) (node (node (lf 1261025489527685128) (lf 9371765739143089799212) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819292335) (lf 972885280778911752) (lf 12819292335) (lf 12819292335)) (lf 140203773485231) (lf 116557292929076)) (node (node (lf 87045020344130017658339344) (lf 5771984948) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388921925) (lf 7674701299961603538964) (lf 44535388921925) (lf 44535388921925)) (lf 3244301) (lf 8053981195))) (node (node (node (lf 9664798852) (lf 8633850931400998748188) (lf 9664798852) (lf 9664798852)) (node (lf 792728653582860428) (lf 116555749425228) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1835225) (lf 972886382303821862) (lf 1835225) (lf 1835225)) (lf 3359067)) (node (node (lf 11879587985) (lf 128649974415400) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 972858892499451912) (lf 105015777091735) (lf 105015777091735)) (lf 1013430876934635680) (lf 9060319256)) (node (node (lf 1946378261) (lf 1144008871808434220) (lf 1946378261) (lf 1946378261)) (node (lf 106115288670369) (lf 6124985642184786214924) (lf 106115288670369) (lf 106115288670369)) (lf 2023635) (lf 100060658843655)) (node (node (lf 1008911880453062800) (lf 128649974693940) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449731143) (lf 972865490508840982) (lf 7449731143) (lf 7449731143)) (lf 3424537) (lf 123151745089560))))) (node (node (node (node (node (lf 155659) (lf 954857684640038936) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 1053962166686400564) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 882806692101259286) (lf 16040730831) (lf 16040730831)) (lf 3293467)) (node (node (lf 614411) (lf 864776894657495068) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1053962166686400588) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275482) (lf 1071975469710950438) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3318163)) (node (node (lf 1543675923) (lf 100063074762792) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 7305586267904576503816) (lf 105015642841239) (lf 105015642841239)) (lf 15839297700) (lf 9060614168)) (node (node (lf 88521223397525) (lf 954857686519414828) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115221553312) (lf 7231790286609372577804) (lf 106115221553312) (lf 106115221553312)) (lf 8523817079) (lf 1008906381149601846))) (node (node (node (lf 1335435) (lf 864791188308672536) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 864791189785149494) (lf 30239724199971) (lf 30239724199971)) (node (lf 15034097870) (lf 936849887898239002) (lf 15034097870) (lf 15034097870)) (lf 3195179)) (node (node (lf 774704907479523466) (lf 819740901605031964) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226795) (lf 1053962166686400598) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 972891880533131312) (lf 14832853149) (lf 14832853149)) (lf 3441009)) (node (node (lf 46732801155093) (lf 1144030862041055272) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259547) (lf 7231862342004387381256) (lf 12819259547) (lf 12819259547)) (lf 1630363545429098538) (lf 3489988615)) (node (node (lf 2214846491) (lf 9371954890327439704108) (lf 2214846491) (lf 2214846491)) (node (lf 5704884293) (lf 909828289194442764) (lf 5704884293) (lf 5704884293)) (lf 69826438225983) (lf 123154362794060))) (node (node (node (lf 10000343173) (lf 1144030862041055256) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 9371927874227233570870) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 8191246169420499304480) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 1433739) (lf 8265096193911231774748) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1144034160576168026) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202699612367) (lf 7305793463174249873470) (lf 140202699612367) (lf 140202699612367)) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 94565516607532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672815) (lf 891813890416492552) (lf 69823216672815) (lf 69823216672815)) (lf 69826572574827) (lf 981879282806915083)) (node (node (lf 14966579355) (lf 1144014369366392884) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 972865490374623252) (lf 1663051) (lf 1663051)) (lf 3482023) (lf 119854821228555))) (node (node (node (lf 1368199) (lf 85767007567900) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 981890279399964736) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990909030104334484) (lf 8191291207615796346916) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457357)) (node (node (lf 5435957257) (lf 864785690750451752) (lf 5435957257) (lf 5435957257)) (node (lf 1387137825643986964) (lf 5682263782215928414216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025212113) (lf 999917878491463760) (lf 123710025212113) (lf 123710025212113)) (lf 2684551175)) (node (node (lf 10671595675) (lf 8265006130714777223212) (lf 10671595675) (lf 10671595675)) (node (lf 140200551833759) (lf 8191246156226359771144) (lf 140200551833759) (lf 140200551833759)) (lf 202317723713616) (lf 123151745187847)) (node (node (lf 123705863954589) (lf 8053686324) (lf 123705863954589) (lf 123705863954589)) (node (lf 1495239061920104460) (lf 972886381095862292) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260687) (lf 85765396856856)))) (node (node (node (node (lf 548883) (lf 1144008871808172056) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1053965465221333044) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 7305766419586253045782) (lf 14966972615) (lf 14966972615)) (lf 3244321)) (node (node (lf 1663115) (lf 981870486713958428) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 123153356161100) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350227) (lf 7674737340853250474026) (lf 122610379350227) (lf 122610379350227)) (lf 3490145)) (node (node (lf 10134659219) (lf 981890277923356712) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 828747002958528520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2023623) (lf 85764591550475)) (node (node (lf 121506572230805) (lf 1008900880974135340) (lf 121506572230805) (lf 121506572230805)) (node (lf 5570617411) (lf 972858892767887372) (lf 5570617411) (lf 5570617411)) (lf 8523800631) (lf 100064618807350))) (node (node (node (lf 7158066364012550996100) (lf 105558217064472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012546469894) (lf 9371810780636921724982) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 123159329751184) (lf 7305676353091263610912) (lf 123159329751184) (lf 123159329751184)) (lf 3391789)) (node (node (lf 647179) (lf 864776896133988380) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 123153356161110) (lf 16040583343) (lf 16040583343)) (node (lf 1008927827197329564) (lf 936856486981271620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359091)) (node (node (lf 117108525670547) (lf 123152819290152) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752142490) (lf 7231871349203642138632) (lf 12752142490) (lf 12752142490)) (lf 131407546245291) (lf 9060319272)) (node (node (lf 2080595991) (lf 94566053969964) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 7674728317161321299980) (lf 1630279) (lf 1630279)) (lf 140204310257855) (lf 8053686283))) (node (node (node (lf 11074117765) (lf 119854821228568) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 1053942375879884854) (lf 11745468587) (lf 11745468587)) (node (lf 186922681647124) (lf 7674593222366639472676) (lf 186922681647124) (lf 186922681647124)) (lf 3227975)) (node (node (lf 1695879) (lf 9371900838335818137628) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 123153356292192) (lf 97318457409680) (lf 97318457409680)) (node (lf 1144037465621479582) (lf 972886384317087812) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408255)) (node (node (lf 100066162565254) (lf 819749695282135084) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732696719070564040734) (lf 1071957875511640072) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826438324303) (lf 94566053412875)) (node (node (lf 1318945) (lf 981890277923356724) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 7305658332095684329492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3178761) (lf 123154362925152))) (node (node (node (lf 2751602697) (lf 6715389547731715719196) (lf 2751602697) (lf 2751602697)) (node (lf 95119232770189) (lf 1053947873974894656) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 936849888703545382) (lf 52232641372183) (lf 52232641372183)) (lf 3391829)) (node (node (lf 9731940489) (lf 1144008871808172072) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 6493920521460625080328) (lf 65424633159703) (lf 65424633159703)) (lf 123709890961617) (lf 9060122648)) (node (node (lf 14698127515) (lf 9371810775139363586092) (lf 14698127515) (lf 14698127515)) (node (lf 4362592289) (lf 8191291192222633558024) (lf 4362592289) (lf 4362592289)) (lf 202317723467824) (lf 128649974415371)) (node (node (lf 123708011454621) (lf 1008922871206674484) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 8781587009179482718228) (lf 5436465223) (lf 5436465223)) (lf 3227925) (lf 85769423388696)))) (node (node (node (node (lf 1138821) (lf 116553870114840) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 128650377510964) (lf 1351717) (lf 1351717)) (node (lf 5436465229) (lf 7674737329858134196246) (lf 5436465229) (lf 5436465229)) (lf 3162407)) (node (node (lf 81000833945388945089052676) (lf 85769960456220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 116555749441620) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 118759605272624) (lf 122610245001371) (lf 122610245001371)) (lf 3441003)) (node (node (lf 12013723795) (lf 119852807847976) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 972862191034384392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577847463) (lf 864776894657298443)) (node (node (lf 121506840682637) (lf 8265123224305089069100) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 972859992279531532) (lf 13624713411) (lf 13624713411)) (lf 2023607) (lf 105558888153099))) (node (node (node (lf 2483101701) (lf 1144019866924613656) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1144014369366573110) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 936849888300892192) (lf 6107603027) (lf 6107603027)) (lf 3375413)) (node (node (lf 647215) (lf 864776898415689756) (lf 647215) (lf 647215)) (node (lf 26941055115281) (lf 8634085152666482901082) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825498701911) (lf 118760544862278) (lf 69825498701911) (lf 69825498701911)) (lf 3375481)) (node (node (lf 116558232961156) (lf 819749693805723692) (lf 116558232961156) (lf 116558232961156)) (node (lf 532533) (lf 828755799051681800) (lf 532533) (lf 532533)) (lf 130857723322538) (lf 9060679720)) (node (node (lf 6375596055) (lf 100060658843700) (lf 6375596055) (lf 6375596055)) (node (lf 113263053914246) (lf 828744804740546580) (lf 113263053914246) (lf 113263053914246)) (lf 140204243140798) (lf 1008922871206674443))) (node (node (node (lf 13221798021) (lf 123153356161048) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 105561169952832) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 936849888569327652) (lf 121510330785989) (lf 121510330785989)) (lf 3424585)) (node (node (lf 7600842271574581133446) (lf 981870488727535644) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1144042956669255786) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 8191291225207982391364) (lf 1843297) (lf 1843297)) (lf 9059893259)) (node (node (lf 18143619768329) (lf 8633895976193365557292) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114341567) (lf 7305793433487435923464) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 105562444922932)) (node (node (lf 53328528777233) (lf 105561169854516) (lf 53328528777233) (lf 53328528777233)) (node (lf 1053962173398212746) (lf 891813891221798932) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 3293449) (lf 128650914381831))) (node (node (node (lf 79174032212100) (lf 774704903586414620) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 981901273039798348) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034163412) (lf 7674728331454972461094) (lf 15034163412) (lf 15034163412)) (lf 3359063)) (node (node (lf 10805715081) (lf 116553870114856) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 7305577260705321746440) (lf 101717107957927) (lf 101717107957927)) (lf 1013431976714764496) (lf 105557411430407)) (node (node (lf 1286173) (lf 1053936877918847020) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 5682263784414951669772) (lf 106115691389105) (lf 106115691389105)) (lf 811091) (lf 9329115188)) (node (node (lf 1008911880453079196) (lf 1144030862041055284) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989323) (lf 7231844335302459260950) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 3489988632)))) (node (node (node (node (lf 1204359) (lf 128649974415384) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 139646433361972) (lf 11611185285) (lf 11611185285)) (node (lf 7583965261) (lf 972891878788300822) (lf 7583965261) (lf 7583965261)) (lf 3309863)) (node (node (lf 95118293049477) (lf 7822239228152575868956) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1008922872817385556) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253801626) (lf 8191237171017337569328) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309935)) (node (node (lf 7748434236364146507923) (lf 8053686312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515702) (lf 7674566185375712411656) (lf 1515702) (lf 1515702)) (lf 1925227) (lf 85769423388683)) (node (node (lf 990879889489084556) (lf 9371927868729675431980) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 7305658327697637818380) (lf 14161633475) (lf 14161633475)) (lf 3080313) (lf 105560632983563))) (node (node (node (lf 4630618117) (lf 8053686296) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 9371900852629469298742) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 7674728328156437577760) (lf 14698586323) (lf 14698586323)) (lf 3522871)) (node (node (lf 1302673) (lf 1053928081825824796) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 1053962167089184858) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825364418639) (lf 118761215950928) (lf 69825364418639) (lf 69825364418639)) (lf 3473785)) (node (node (lf 47832447000599) (lf 94563771777068) (lf 47832447000599) (lf 47832447000599)) (node (lf 434205) (lf 7305703361494888349704) (lf 434205) (lf 434205)) (lf 1941739) (lf 864785690750451723)) (node (node (lf 12819112095) (lf 1008906378532012084) (lf 12819112095) (lf 12819112095)) (node (lf 5436383241) (lf 828750302298767380) (lf 5436383241) (lf 5436383241)) (lf 3195139) (lf 123154362794070))) (node (node (node (lf 319495) (lf 774704900767809564) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 8634031095177303195712) (lf 3288703019) (lf 3288703019)) (node (lf 119311307415701) (lf 7674728330355460833316) (lf 119311307415701) (lf 119311307415701)) (lf 3342667)) (node (node (lf 3288473613) (lf 1053928082765594652) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 7305541231908302716936) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457250336) (lf 972891882009526342) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 9060319243)) (node (node (lf 1261025489527668744) (lf 864785691555921964) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819292319) (lf 8191237149027105013768) (lf 12819292319) (lf 12819292319)) (lf 17114718415) (lf 116553870114827)) (node (node (lf 87046200935750735069642768) (lf 119852807847988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 7305793440084505690132) (lf 44535388921869) (lf 44535388921869)) (lf 3293453) (lf 139647037456496))) (node (node (node (lf 1138699) (lf 774704905331245084) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 1144030862041055308) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034163412) (lf 8191246172719034187814) (lf 15034163412) (lf 15034163412)) (lf 3391835)) (node (node (lf 14027071633) (lf 7516618792) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 8191020976244990836744) (lf 135802505339063) (lf 135802505339063)) (lf 7181459523) (lf 116557292929048)) (node (node (lf 18143888187405) (lf 954857684774584364) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 6272559594774731063308) (lf 869299194036617376) (lf 869299194036617376)) (lf 2023603) (lf 100064618446902)) (node (node (lf 1335331) (lf 7516897332) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 7305649325995941199894) (lf 7449862223) (lf 7449862223)) (lf 3490073) (lf 7516520472))))))
set_option maxRecDepth 524288 in
private def p23717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e635e86788caf1af432b45fd8d7a17f2331c6c90cc518be364862e80271ad400946158d6a18522f7c6b50bdd178636285e08b7b1b142de468f8d221a3a342c6910d0919d634886748cd31a44334465b8d22196a1c9c6ab07251a4e35586988ccf1aac33346598d5619622e0c6cd0b811a1e36686928c8f191c350464b8d0e1a7a308c69d0c2116fe36385be8c271b1c309457b8d6615ea2e0c6af0af50e4e32583928027170400945bf8b7e004a2dec5bd002536c6071805b1b6137be0d882930691356602f8d589adf043402e8d6e9b4b019c6d24d2d811a34b267ec06919f9342607f8d0887a7023c1e940a58112029211bc067046d0f5604783d487b3023c1ec425b811a096a0a7c065029d054603281508143022405040a78112029a0a6c0650299052e032814a99df022c6774175811605d2687c39b1a1d07f602581fc9bdb183c0ee4db19b6201ca0a4c065029101e607280789bd703c4051c089014536f66de834e9bd313d42174de7838213ac0fa4de589d607da32fc5410501191634386448c4f191c32f45e7820e054c0a040ef8116071c6f040758c4e0932024c04900e902e62f380b8808b011403180ee9a0b0124682407b817e032c03d4de38202100c06b4de18202377e20280d69b0b361404c4ddd81f2376e031807a80fb012c03e4dc38c021932561c38d1b852a9e5618ab7096e2a9a6b8cd71017135661488d589bb304046ea4dd78c9a1976363865c9bab023414e80d687af023c1eb4d73817235cc0a143db811e0f6a6e9c067053e035a6e8c1b10106374230fc2ed0c3d374608682ed1b25373e06182d29b9b00cc04c4dcb8ba618a22f5c5eb017137262d3834e9b8f117c23f4dc580b6055c0a14dc38a460f3a6d3c1571b4d17862f080b89b83356c1154dbd9b7a02e2358c6c90d6215ea6dfc05b047600dc0394d6582ae038c11e828b0c3f016c6bd86870c3e08a400680051ac935ee02d85d70bf235ea6b8cd71045d0d362d3834c9b7b179c321c69d0c8536ee12e82ca8c571a1c3154db986ee0c8a6dbc0650396052a32ac6470ca936d61bb82d29b0b361405c4db3809e09bc10582208bc7178c05c4db19b1e07726d7c2fb070935ae0298d6a9b5b174c2ee4dab887212cc2434d4f80ce353a6d4c4370899092604282489b4f016c07181a903ba05042fa860e9b1b18ac34385de8cd7022407982751b19192635d86488b8b17143354da5853e08da311c6ab0c45351e21b8d468b93172433a4d4f853e353a6d1c6cf0cff1b2433f4da189ba10c42ce46bb8d7a1aea2f4c5e9017119ee33d86910da919be364866e9b3f07bc1c24d9d8b1a12dc2d64d5381e2354a365c6cd0d96350a6b5c2090441189e05c8d6b0c4d189636286249b370cdc4b74d998092346a6cbc06301f601ea6cac2030461186e35a861a9b1f183c2e9c6b50ba501e602f823d1b1d011e031804700f1364e02e80b91ae6051a6c8c0ff09ea07ea6c7c03500e5176e36385da8c6318c41624d8d809e02826bfc08500be080c6bf824b0c32362e36386269ae335c430d4d8983de0e1a6c3c05f1afd36162f086c50bb1360e32a85c5817217142f545e58bca02e2327c6b50c9d360630f86870ca535fe101822a9afb0e3423783b49af701cc00181409af301246814633812a0b0c2ed86c70c6535de047840101ad35d66b980b88c6b18d405c45f58d6a17d26b9c5f51ae31ad42f246358bce34540a045c38b8618d26a9c0890326354a2f8c6c50be1358602e803701c6055c6aac073017235542e746058d3a181230bcd610c2d35be0d781409adb1b1430b46018d8e18026b5c6c70bc535a60748d6783ba02e46aa860a8293043c0a445f78bee1a7430e4d65828201cc6b1c5f11ac31b142e745ed8d8e17b26afc5c30c3d357636786958d921a526adc61f0172170c2f44d59840608a26abc2c30c6302e43188d558d8a17826a9c04d0141354603382ab1a9f082411b46a988be04da2e3c5c70d51353600e802d0441352e025807481df03bc03b4cf58b0e33d231fc4231a4d172e2e5863e9a9308442c14d47889e351633a859d0b93172436045cd8b9a1b2a6a1c5870b5918e636486388b9b173435b859c9a83161c2ce46718ce2113a31ec6cd0c7934fe26d866f0d921a2a69ec439090d34ee21b844e9a7304fc17946718d7a19c22ffc5c90bfd19b6336867d8d9a19f269bc67d0d9a1ada69ac1f101ad19de36686769a670cbc19882e104b534c62c88d2f827e11d2696c2a504b534ae2d485671a531b2c36686a29a4f1664692c4db08631aec35e868c884f109c06184309a4710d42264d21803200ac1d6420d841a082c1994d1f865e0ccc046820b054e096a68ec357065d346e0318078899f0e6c2674d19811e10241cd83da876f01a41db4d178ca2345634e85f68a1f143c2c14d138192033c0174d11841a160a687c06908120eda686c41301ad044e08984489a17070426641fd81ee340a0fbc1fd017e07da684c4ed1a0f10142174d0580c603e403b4d0380c601da680c0fd06fa0b4a267c08f08120f4a265c4cf01a6132a67fc1c109da1014268407580c603ec03a4cfd88060eda67dc3c90a5133e61e4848a99ef161c28e854519eb166c2d586b719e71b343654cf18b121672677c11d02e933b62c5859c88831104221802e99d712cc674c43909092a3e20f8423151d) (ReplayFast.packedGroup 6 0x3c06093845099c701a40318b73077a338a626c06900ce018c5988c4d047e31aa77fc06316e53bf606780bd085e339a5dfcbb7177e2bc4032806317eb054c5814bbf80ca2edc0318b18976f2efc0ab8159176d2efe5df815517e9051e11885f7028d3bee584815315f53b8e00f8015026d35c60aa8c0a8f6711742d147618f66049c3b046d59ae21b52698cee31a613be60ab815917753bde2d18ef5895a0eb2389c35707091bfe38986fe9de7129c2d14ef180ce01941b082db062d3bbe0388b189ddb033c775c0bd0851314611e823b18a13ba611e86e89dcf01a40318b4704763152772c06900c62d1c11e8c929dc719dc3444ee1824e39c2716c1ab1c593b7e14586cc9dbb0b6c1974edb8386052a76cc2011d730a64115404b8096346a6e4c2a504da0b3a6c6c39707a535262ca85b4983b352411b4b53890605923aec1b905363722144c2891b1918b60d7810d028d188602e81b70bd10dc61488230869716942d88b5306e20d2a15ec1b5028d0ade043852304060adc366822b0d3a188415e86470aa10ade15b824b0c5a362c32385e30582154215bc2b9056e3ae42a841e783ce3b5238dc14b062d1bfe37286ff02521bba389c75d0e26049c38d475d824a048c3ae4b97827e2e5c60f83df18393b5e2c985b29dab12ac27d4d5d8b2a0d642db4525896a3b542bb85730a4a35742d44ed5896a0c9c7684ed38b42067c0ce804d01493b4625a84849d9f023c046853a9d9b18e41734ecb883e159a764c08f0116129c24f4ec7804e08da762ccf30b553b0e25885450b713b0609b81a09d7f0f246754ebd8a8a16d275dc089011a150c1404eb78112022c75b4eb98c9617a275bc4ab03de067a75ac3c909093ace047808b094a3ac269cc5911a713ac621f84a09d5f16840cf4ead802e009c1104eab8daa1a3c26f46c38b8e159a2e5c58b05e616742e586c29d531b046764ea7896a121a109c2130b053a962598ea38cfe1a2c26e4ea1810a0a242f44dd787ea0e341da8dd7079d3a7e27584d29d3b040421645bd80be08042de4e9b87f20e341da4e99821a35ca74bc2970372179210cc23b0402086274ac0fd037e035a749c0fd0382035a748ccb1077e32fa747c40308553a361be837919311b2e36586b69d1739fc06b808b06653a262b48e878b8e1afa6d1cda3090d3a161e9853c9d0703fc0788b8c9b1b09846c64e8180a604da6c6c0951b1a09226d6cdad012939fe04682a701ad39f6083810d16ed35ce02e8d729b97372c1244e7b84c239e610182489cef015c0174e758b2e160a6bac0c3018216c42b14693838604540a84571835235d40a243278d0a1b5434186930a8e14942b885a885ab0c9c6fd42cd85aa03041664e7386a20b6c1964d2b884634aa738c435089d04ee25485a2826b04ec00c81349cdf151c2d54e6d887e118a735c5430b4539a62a085a29ccf129421f84649ccb10d4337844c9cc705bc0d046618cc2397a730c2530665397e2a385288d0f07bc1c146618d0e198272ec68b09b5396e25a84888ce3020c0438e35086e19c43404e59894e395e0b7849c9cab15cc2ce4e53887e126a0f6c087010a14a20f3c1ed03ce035a726c69b0cd23932728c53f0b45393e04380811c9b107c1f34e4b84a614da724c2530659391e20e83e69c8b199c3414e43810e020471f4e418d761a5a71fc42107cd38f62d7832e9c771a0471cc6bb0b3938de1ab85b49c6b10dc245465380be194c3278d5f1c671794004822a9c630064110457b872a0eda0eec1dd0af60252717c051014537fe07f8dfe9bbf070407f8dde9a2f017423786b31a2e051a716c28d06e20d22715c28d06e238a62f48e278c8a0d22712c4ab0345388e15083771c09388604584c30982035c00f81749c3f12546774e1d81f201f270dc1b505da050212fc2910406097a70cc3951be1385e29f853a9c2b0b3c06a842a9c2713c42d14e1189de168a66eccdd07e20fec66d4cdd99ca0fbc66e45158a2a160a707c5a509a9383625685a29c1701140cd439d873a160a03ac085052601d2704cd7f0759381e21b84848c2f08046df86170451381608082d29c070e5467e4e018032340a6ffc4ed03f137f60d881629bf70da46fcc2db066537de1aa80d69beb0a840e68de09a1b07346864df38a76158a306c02b076d15ee2ed860c87270e4c2bd4d0d855e34326c7cd8f03bd37c620783b69bd7140c2d1425f80f2173c312825f049535f66be85a29bc711bc0a34dd18c1607826e6c0210441371612e80a484f709ec2d14dc185d20c626cac379063136162d882af06d135fe1cc85829afb013c13d80a49adf01cc6b18d6e9ae31a3c26d4d65851608e4319c0df007a09943194d61886e0e9c2264315809a064c6f5430d861a15fc18a4633810218ca561c0811b091b3602f8dc08d93017c6b846c783523582362c08715851af614b8dd08d6b01846ca46b387ee35f22f3c1a90bcd01de03480768d5f01a46f146ab83523712350c1a91ac91a7e0408dcc8d3b0a446bf469980a60882039c05b00e5058e04181628453017c114409981020262125c085049505960418164812b020404a43b580c20ed2116c05f045908c602f82308457017c115422f80be08ba0a3c05d028d050e02e8142828b01740a2414180ba05021e6c0870799025e04080968d2310841f2424d810a09321e7c087079d)) (q (ReplayFast.packedGroup 6 0x8140318069168e2d9c0338b3100ca2c1c06780cb03c20ba41768b5109aa0d5c18e41e183c21e042bac5951de1078606780cb09a9010e102806300d204345b384eb163a03ac0328b070352019c598805909821c3402187c10f8a161c6a086b719e616b42d4829705da0fcc6c985e5001a186c118404380c608140348065160e019c598800f168e04345b384eb163a06a407584c10aea139409f80430f1e0c8c00f80150262168c1a583511b3d010e031820500d201945838067166204345b384eb163a06a407584c10aea16242cc86b719e6018c034806716622d1c021829705162d446dc8b3e8087018c0348065160e2d9c386810d098203ac0d4800f0086016400f80150dde16b43d385e10c161de40988177066e0782377c06300d20194583813f16ce1c3408684c101d606a4007804300b21bbc6de87a788361f7a377c06300d22d9c38680eb0b520fcc377470d80d2018c043808316c2125c58946ef80c601a40328b07035201642f0860b00c601a40328b070352007c00a813102ee0dbc0f0457580b21b5c38487010e1a16246a086b719e619dc2d685a908e60a5c17683f3087a18d2102c10d00d2019c0328205077e0eec1c88ce118f6305c2758c4301c6055c0d487090e0216242cc86b90d6e18e467986770aea11cc21c870309821c342d682970c3e08ec17386ee840b003c0868043040a13a427287a71dc6117c2d18503019a02f400a80210a8614fc37e8707014a1bac12d841f175e32341318c5e88db30f41de8c3e840b081423683bd040e1aa666b84f5188111b60348cd1040f117c771420580d2007c00a82050d523342102c0e30f4e019c0328059077a2ba4771845f0e021b5c3848c15196631e41d9858908da166435b8205040e0a5c1458cc91c46327a574c0e300ce019400f801519ae3084641845f035214140998c6702ee363c6df47a7803e0054354806900ca1e9c1de8cd1182213ac78e47a78f4e335c60984eb02ae30fa3d3c4e909ea30540ab8c408cb732bc2748cb2821b11f432d80430fa6033c065806900ce04341de87bf0b12166435f85c71dfa134c2c9851d0a8a159c3e7410d8cb6010c3e9806500c62c2c08687bf08e216641d086bf0cb20f143d387ce821b033c05e806316ba0ee40864ae7804600541d6465b8cb6010c0348063019e02f421787cf16c61e9e20f87a68327032c05e806903ea07ec0bb819306d635945d9473785da332a2fec5050bfa318a270c06900ce31f2007c4e1001e01a40318af70cb7010c39b44e1801e01a40318af707222f945f38be900ca2ee42758bc302ae01a40318af71956019c5e785051e262f22007c00f00861384776865a95cb08f4399465b87760ef432d8be08e6f1c1403887328cb7196c2828bca8cb7019c5e885fd84761cca270c00f07760ef4021806509c217f45f584eb178a038c77c806717a22f640328bbb00b21c0436b870908da11c41d985990d6e08141038299052e2fbc5ee8cf51e4917f603284e909da2f8c5de8bc702ae019c2828bcd0dd113865f68391819e02f4215400f80c62bfc021800f08fa2bf2007c06300ce2bb40328ae515e2033c02c85fd15d206a457e84e915f632ac1f780eb001e0e442708207010e020c57c8ae7092e3632270c06300ce2bb406680bd052e0a2c5798db515dd081e0d480b90bd218446af82068723018c0338aed040214145754207835208c4174813f06420dac0f14205840e08142e0400f80c6019c576806515ca016437087c10722138414b82ed0bca364c327800f0769138603184e116010e4614c85e50c9e0ed40078391071e364c17782eb0b32170435b45fd89d62bf2270caf319ea16c43e2404380c6135c785873700863bb457d404389ae1cdc785806900c6010c7768b62821b10a45b640439e161cdc0218063003e3bb45948b6d1d0211746f540438e6e3c2c02184e10d1a1aec2fe815f0b3e1c22021c7371dda010a057c65b0d81010e785806316da018c7858b6f1b8e2d6c23f83890086117408680af16821b662d1834b819a02f42a182ce815f01940318b090352019c5998201047203a40578ede821b018c04080830dae2b8458a81d5031a1b62057c06700c62ccc1458065161206a406780cb00b202bc1fe83f516e208ac5b586190c3a16fc321810d162a125c1a584d08e6f11f47858f110e6d197632e86189e4f0a5c30f47379e4e0eec78580cf017a019c2178c8119aa1414632823b0e6d3ca60338c81051608ec0328c1f019602f40ab8c4903ea07ec0bb819306d618cc5da4f279e16033c05e80690852337a792c5b10e193c8e0658f21817a07ea788cd250b3d309665a8b9b877632ba0bdcb9b184a05ec5ce4b9b82fe05e45cd4f0b9e220efc785841d00d211f4667806900ce31f42828c6304761cba2bac5790aea11ca78fc5f102813c760ab8c3c9e3714042d14f1980d201945fc815517853c5e36d85e09e2b161c2d44f1384761ba2788c0691e16018c787c47d16c9360e6c183b49e1b0de40fd4f0b87720ef40318f0b08fa2d7274cc1af1d313c2e0118015075a140406780cb1e16338c26684a50b453c2e2808f0988b6168a783cbd3168d1e363c687869e0b0efc6084f0380c62d12655c06919560ef41df8bde995701a40318af707722bd25dfc06500c62efa3c6c4230f192f4e1de83bf19552f365e9823b1799) (q (ReplayFast.packedGroup 6 0x1a40328b0706f22d440da806716620df459f828b05da07cc07684191b261af40408b1303122b7a20cc41908361f3a212c06900c62d940328b07020e07cc0f7832283e7019c03480631662019458380cb017a379c0f981f516ce0df41bc84f5036e2cfc5a88b63051603b417683f10dc2364a010c06300d200845b243719e360c56011801509520eb2010c06300d20e445b18261001e01945838107168e0c5409f8153027a2c7427884eb16ce168c2a183f100ce01a40318b31019a02f41b8802105160a5c59f8e8d05a10086212806700d2018c59880cd00b2008405c85e50c0a190c30d831d1676096c298852f16c22da45a9875d16260ca45a84425819a01a40318021010a021c59d8b610a62096a1b8c0bd00d2018c00a80e1014a2b7a18ec20306e10c56031806907222d8c37e841f0e0d098603180691e1d04ce034806316362c7c021c3b91639003e021800f08f902661dc8b32807f2b841dc8adc801f0c742398043001e0334034806500c6016401084d708ba13bc371813301322d5c58e8b0715ee13d42d181b716c60c541f88adf010200fc07083e31a022cfc14584251586159412e826116d22cec297825a813304cc03280630d962bd45828b1b036e13d42d18b5b062a2b740708099007a140c59346cb8d9613d409985fc8d970e241dc83fb019a018c02c86cb0db62c7c0db846f062a2b846808b410e0619541da470381020a2c06f85ea8dc713bc18e8473008601a40318b47168a2c641dc84f5169117f625885fc89df003c25881cf008611cc18e85fd0267007c00a84ef095212ac09986ca8db701940318b0507722c22365c06319562bea2fec39109f51716743856688bb0c74239806900ce018c5988b2f07720e44599431d80d2019c18e845d077e17141c88c7a8b8b010c2e285fd1c22033c77585fd8b8a11741df831d008601a42fe8be48d8f0bb4350469982ae363c03945fd803e00543d981368b8b11741df831d00d2008434c85c5040608041c88c8f0bfa318234cc06907222f922e2c45d077e0c7400784b1019e01a4032802306960e4460b8ca1036e039411e86db1dbe14fc1fb83d519b9139e27a8eec88bb0c742398043001e01a40328bdf182206dc2738ccd01ce0fc423e845d187a13c42d1869900d2019c63a834b193608f414585c504551a66034806718ea00841018201191631742fec2710d311716034806718ea0a2c02c861b1abe1794750808119162eb41398d5288bb01a45ef84b1039e11ec22e84fa89cf3bb4239831d00d20194608804309ea30f40ab84150782196438486bf0b3d0c761de83bb08e6003c06780bd00ca0c74380846f09cd0c7623983bb077a033c05e8065063a139e2158c12863b01c418e800e88e7010c22dc015004611562808f09075910962e2842483270624051413986ee0782057c0af0781043622d83ac8087064c011801f002a010c25584a9075a04e408641958b921132021ceed00850436034806315fa2f9c1dd8be28087064c007806908aa11cc0ca810d0086138466f8c45077e13642fe8cce821b11cc0ca806700ca04341dd83bd19aa320460f850508de319411d8730832b032c05e819503e911ce00f8015095612a40994193801e12c4033806500c61b641c8818d08aa064c02183fb16862db45858b3501da0a2c1dc846f16ba1b8428286211656357c100823904520bb45aa84f7019602f4786810c832711cc03484e10962019466f8ca318320efc1f8823d0516333c2828c6309ee064c62284d90dc61b1a239c4b100ce01941dd83bd19aa320460f8ca70a0a11cc63284f71e5111ce1fd8059036e11bc37080e5047a0a2c2f08d730b9e000c039445580d211545f383bd17d511560318afc863b11bc398418d80d20c7465b83bd197d0436032806316422db458584d908de1efa021c06900c62d92007c00f021a010c2398455077a0eec365818d19b2139c66a46cb88e6115402186ca8ddf080c36646cb87220eec1de8f1b19a91156007804308e60e440348cdf077e115466746178522361a2ecc23b0c2d15d6158823d189911ce021800f00d2018c1c88b6500c62db41dc845516b911863658d4088ab063478d431d80c62d2a131c2391dbd081e32c83c4840b155c2da418d8046005423083ac80870e44102800f00c6010c0c68b6f0772081c5af41e1819a02f4169418d801e0434102804309d613940c683b903c2019c0318207165d07860f085a3017a018c00a82070a86140c0528b27007a2b720f0c06500c6168c1038b05163606a4075809987de018c02c81e11672021414885e10bb214fc06780bd00c6008c00a85430a0602941ea8b2715ba2d6413183df0131078606680210a8614fc12d418d821a13942d1820500c6003c0868ee308be2d6c22a84e509d60784260806500c62c2400f801502620c742398497031a2dac1f08ae088e7033c05e802309423b4c2a083d4863b1bf43d687a50f6204fc6a0877f0d6e33cc6a1834302de3b720f0c20500c6003c771845f16b6019458480cf0196135418e86fd0f4a078409f85950efd0c7603180cf00460f4c5b580bd002a0f8457085430149078637e87a5027e3bc43bf4043840a01a40318b6303c2010c102806300d22d9c0328b07019e032c26a831d0e1204fc2ba878e863b16242cc86b70cee11cc21c8703027e15d43c241e18086) (ReplayFast.packedGroup 6 0x32e40db83f103c2324c177828b00f23c5c2e741e180da0084007806500d230240aa8107001a02542738cb501ce025c65c81b707e202840bdc37b03c1042e6df850518a9028603280691812019c6368059061a32a414b82ed0dba18d204bc06d00d200340328c09012a139c65a806718da12c478587d3012e02841a182ed061a1e1a050c0691926073c654837b0f360dd4324859e812f0084034806d001a02542738cb509623c2c0338ae518d902560348cb700db0034034810b00da328c03680a1001e008401a809502aa041c04b84e100f217442f68109817a008c00a80a3075a05dc1c94097812a055401a806909c208f403c85d10c2614146318bb30402099410d409580d2019460c406d8142003c010800d021601a403284e70a0a11740bd815500da305c6028bff012e303c04a8b9503e6097c0c4810917e50256032806900ce05546008035017a01640408265012a05dc0918de70432306c30a83f11d2d0256100828b0c6602541b585dd0c3609866e0822884bf0194034806718020a2c2738c17017a016400a81f30312097c5f986070c0a020c0d885c30172106c6e282c484bf01940348177031237f45f9409786f2140404b409584ca02520bdc021001e003408580690142141422e803500ca05ec07380730b9e17c412f8ee9180a041c70d8e8d19323c8c6ca84eb05d232940db814084bf01a4282810b006a019c0328c0118d6041c032806900ce300407386d700b2117403985cf0be2097c639828d036a178420b86fc84bf0194034806718020de46ca8f2305d213ac0a081b718fd05ee010800d00d2139c085806718f63ba465040a1804201a41c880a108fa0084034800d0722028427885a3004201a4007800d07220284278812102f60de40f7847b0196007c2338581087e05d4197417b8042003c1c8817b02aa1be42a183390dd505ee03480651e0a305a096c1ef0dfd04362a182d082170df419140a1999e0efc66f40979c263c8a006c021001e01a4033800d186a30b40508c31012e042c13c8275185608ec05e8015014601a406785a30e5e12ac2148733083a310a085c0bd002a029204bc06900ca2fe40838067185a048478c803500b2008c00a8b9d0102036c085810d0bba025404b825d04c230ac6df82010ba216fc2f683a3025a30f422583ac821b01a45ce80db00ca2fe40838067185a048478c85d30bea36fc70d8c2b187614147118c3d077e310a085c069173a036c0328bf9020e019c61681211e3200d406680bd02f6043461d81b5052e0bb470d861f0bf208ec3228c2b06920dac165825d04d2042c617410d819a02f40348377065230bc6dd810b80ce01a461682030522036c0408059049218a431585d30026177c6df869f18560e8c2828c3c8143003c0348065001a2fe40838067185a04840108f1900f20a2c2e786250be2386c61d810b01422e740bd83291cf630ba050c00f00420034034810b02ee048478c8067185a01e42eb85c3051608f407280bd002a028412e833b0585042e034806517f2041c0908f1900ce30b403c85cf0ba217b42ed80e5006a0164096844b15ce30f41d383a5012e10645ce8c2f1b6630ac36f85bc801b003c010803500d2019c032815907220434175825f016606a40d58c01182e30141df8079047a30442e785d11ada17b4573844b025a003408582290b961c2212fc021001e0564034806700ca109463d8c17194201e412f8cde884b0084007815901c600d40348067077e0f2c0ef860f0ba601cc22e842500f2141463a442580d2141464d4393889604b2177c06900ce3b9463642eb821a0084071800f006a01a409080bd00ce019417582ef07960e4c6368c0908e606a434c84ab1c4a35f4773439385de0f2c01083bf05d60434007815901c6016421d81a907260ddc0ef860f0bea37042f343cb89ae10921c9c00f0042043417783bf05d60f2c21d810707260dac0f043cb80d2019c0118015079631d221dc06900ca008c00a8c1107973bd436c439382b200d403481a91b4e36c4176823b198e141462d42ef821a0e44010800f00d2019c0328cb518f6305c08381e106d60ddc39b8da685d70434010800f02b21b9212fc1a9020e056407180350ba217542f68611025a077c22584d708fd04361c88021001e056407180bd00d2019c032801502ee05fc0bc810d18f6305c5d88c290352028412e825f0cd609ac6308c8f1b7e08041488dca84bf01940348c1700ce31ec650852f00f208f430f85cf199618941948e79191d0436007817f02ee01a405e8065002a04340518b94821b05dc007817f00d202f40338015021a028c5cf410d8352003c083817700420efc277817f02b2038c01a806900b207cc5d68bb3021a1b645d1852f00f208f4350861f0b9e174417782eb175617c419486ab1742021412f84190bc210ec1e584ff072504360118015021914be034828b052e0a4464c8329191113be0bb8069017a0054051817a88e70e44010800f02b201a465a84250e0911762ba8069189a08ec6294261802a37320f9c0bd002a028a010c06900c6003c5a3802103e62c74130845d07222d8a22ec4d700c601a40328b070352041c0a981430bea183c05e801501d6077c0bb817f01462b7a212c4d91e15106604282030b7d07ce034806316ca01945838107019e02f421281f308522d8a0f9cf2300c6)))) (q (q (ReplayFast.packedGroup 6 0xf520a1c14305860632162c4130552035a161c33d0a861d3213ac42109b5050e0a1818c84cb0ca41c24143867a050c0ca4263866e0cf439f425f8afe0cb2113cee10b9233c20cac5430a7e1d2a0a1c195067a050c2a18087010202143a88e4d1cbd050e19b8195067a021c04285430e7e0d5c0a1825f0d821a6c1138ebd0a51097e2588083010e19a43428e4309121d242608746844f16142cd874e8287021c04285b90b6e15142c2852902861d3a10cc1ef1da907ce0b780ca83c3082411b41958a8606520efc33d0e99065619e874083270b6c187418d8ee606342a1873b05721ca20c6c7730eea064c0c681950a8a14fc3b785470ef607762c98e36832b021c04285290a7e1dba0c6c6970d7606342cd858b0ea5064e3aa854306721cea0c6c6970d2a1aec3528d410ad21dec2a2817b86b235220a1ce410b3904e62b78e870b3d04ce19f8341129104265db8b4a81b703e4169406d866609a468f4033806601b2065c43f093902662c3812c812b0e2c1ee83cc80f3083c696406d81b636b4039405981ee376a01fc40b092e1342010c1c906d10056129827e801f184c30c400d802a003c006806500420ef41c88c1e804301940318b0a802b003c006803f019e02f4011801508521154010403f8722003400783710043019436d83bb077a304a007c00d00d20084084803f07760ef41c88095001e11b4275806d0d51003e04a8021001a00fc1dd83bd02120e440338c77001e055402c807900da327466b834b09ca168a04ac47d004101b6007803f02aa01b4006403f801e04840068021021202540a9847d00c611ec2548467087e026409984eb01960ee45af846f0f7a0ee406780bd00c6008c00a87a507a62d641ef8483007e064c58840cb89d6033c06580630046007c5b78b5b08de1ef43d283d316d6120c1f08b15007e06240ba409980c613d427485fd16450256010847d0e12135c36b810900420034007812100d2019c031870108f611bc23884a908ce16642be86bf0a3a171c2a287070ace15a420a83b9012a2d7c04c84eb163504b62e685a88133054c145809882170804131410988b6008204cc0eb0352041c02c809906e6078a066c4e909021332050c1a901d235ca04cc60f0c1617d42f083b30285025e06e81dc812b019c0318099165d01e60d480e3020e01e411e828b0b9e174c2f88d6d0d560ecc719406f8b3e10dc0ca40358892160a010c06f001a00d41de83bb0722335418a800f0042033427e80951a02329a04ac06719020554774406f80de00d400781550e1101be06780bd0852003401a83bd077633540338c8100de11bc23885990d821a3c2828c650476136c399406f801e00d40aa8700806b003401a806f07661c02037c03500c6003c03786d71642019c59a8021001a025417482ed16aa025c0318b21001a2db41dc83cb16ba1c1418a84fc812f06a40338063166a041c06780bd00b2388c5a1828b01d202e46b9861108de3bfc21780cd019602f403184d703c6077c1b5817702f20da47108b16812b1b5c0d48063020e016404a863501d60e445b6409580ce018c59a828b052e2d0c09c8b5480df00d4010800d001e018c0378b6d07720fbc5ae80a1012a025c08481b502162d52084c10700c601640a086350be6020400085ed02122b8a04bc063019a03b404b410b8042042c17f8ef100c600340378b6d07722d740078121019e032c0db8ce315ce399c26a410b812a00d4379409581960ba4010800f020e00d4031806f16da00341f78095019a019c59a82ed16aa0da408583b916ba0c5427b85931b0a01a428e410b8196018c0078021020e00d4006806f16da0fbc04a8f208143019c0318b35019a0a2c04bcd01168502560338063166a01641be837916862d5414580ed05da06d436b863480df00d40068eed00c613b40368b72806b018c006800f0242032c05e8153164200d45ae83b916da01bc0fd84f309da11a45b9846f0ec101be0908eed09e611a4096403580c6003c0a98b2100ce2cd40108121019602f4011801507222db41b881f503f60de45aa82ed1dee019c03285a115ce11943c6857d0b020c5a010c00f00c6008401a806f02aa2d2a037c03500ca303201ac00f024200845df8063001a019401a8b03077a139c6b84035801e00840aa845b00c6003c0908021177e003478183b909ce2d22010c063004200d40c68b49001a0ee422d8b44806b033c05e842900c601940108b03001a1c045a5846f09d22d32010c02100de1ba2010c00d077a01a40338021072230946378dbf0a0a315a010c021006a116c0c64035806a033c05e8065012a37a46064095819e02f46f4800d1dda13b4662806d88de1c0201ac391001e019436b85cf0be2174400683bd006a019c02c8c37181631bc2f381a9020e050c1d883b30b7e089c2f040218b9e17c400683bd0776003c0328cb1195e301c083802109ea196c619846f0d55008600683bb077a3bb4657400d819e02f40348021001a01b404a809717a637a465a4097812a003c032806900da3024010815500ce31b400684e7196a039c04b85cf0215025e0368021001e01940348c0902aa041c006809509ce32d4073809709d632e40db83f1014207840bd8c9283c301a40338c6d00b208f41458f16812f00840368069001e00340328c0902aa02542738cb501ce019c6368059012e) (q (ReplayFast.packedGroup 6 0x1f0419e899712ea263c1e4843919e234dc2424b178b0215f419781c7162b1334589c4130b691c6e22185810afa0d84557832d038e01e438d425f807e1f0419e8967132e25d44c7835719e2097c2dc86b9048e151434a8cfa96230d5c2db403f895a00fc57ac43f1d6607cc0b784a108162ba42694aeb8a8e1084588499599da107469247b1872e0f523d3c5471e2900fe265803e8f4b0cf44d2403f807e1e9c3d2833d135a26c44be84210792265435ec4b30d7a33aa21dc63f12f100fe57587b115d61e9c01f833d0f7e2bd421d83c912f52bd625a897907922c4a575c03f0f4e2bac19e8af513312c4636a8f1495d7161c25a8337067a2c445758b15025b151c0964b15867a12d44bc83c915f60c7c65e4b13884e10746724aeb92be0f245754b11867a12d437589a912ee108457d8957161334946764aff83d60e1257dc6131ce6165c0b3816b00f22bda573c33d13351e9e3d38ae70f592bde1a882db0e352b9e3e0833d134625d41e48ae695db12f478a476f9d12350201fc08f0ede102c01f84d115d303440e68d328fa7108c2e28d408edf0cf457481f3078e1f4c4d9899f1b361dbc4ae858b0b3a1ae433f8ceb13291f4e19e8ae903e61f4c576899d15eb266c2c3854712e61084577c5c50b392bb61e3843b135e161c2ce86b90cfe33ac4c94aeb88760cdc4b54ae983e61f4c1e3833d132e268c4d38ae7931e2b9621c84bd064e1212571c4bd0b511dbe73983d70ede0f624b3c33d066e259a312c4390c492b8609081cf03392abe16d8361065d264616d836106591f4e3e98ae113222abc18ac4a7062a0baa557c7bf13221f041e3833d130a26642ee89ac93232abc4c8470d9ce60d44386499193221efa570c6330dd52b7e19e89988cf319e43404a538b0e162c5294add851e355a4c8c7c1078e1bac1eb83d901aa00b412d8e73067a26644ab858b0b3a1ae433f8ceb13211bae19b86ea8de71f4c3798892955f07cc3e9478f8f1e275a534c4bd096a2aba4b7c94b068222624b4c079065922de199832f054e096a45ac59d0d720cf433f896712ca33ac4b148b1883a136a44dcc6f047a2d22445c133112d1c0e19f870290fb0b6c1ae832c8be317c46a1452f8a5e096a438c43912fd20de19e89808e5f34946a0470985b60cd2383c72f12890d2e384834b0e0d1c2619b833f0e111f7e19e898e8fa70cf419f887c8f9f0cfc1a0894a8f8b049c22747c1867a26823dfc33d13551e6e19b879a8f7b0cf443c478d8f1a27423d9ce390cca0f923d8c33d13391eb619e89968f4f0cf44d347a5867a267a3cdc33d12d91e3e19c89488f1b0ce44a14787939e0ce44a047858efe1e0619b833d12dd1dfe4a5833913b11de619b8a6c8edf0354016825a8ec325744ca813f101d0dc65c4846f17210c3649e834111150bbe2d082ef06e21034186475d8672275a3a6c10b16f91d2e1a088848e6f0ce44e44733896e16a224cc4990b051cc64d5833d14311cbe19c89d28e1b01e40c94709867a21c2383c86d0672221a382c70111151c0e19e888085d7129c17546f9873e160a374c34112750d2e19d86e8862b0c541a5818d0df11c0619e88748dff0cdc37ec33d12c11be60b78ec08de70d044a246eb867a25a2374c34112710c56014802b06291b96158827e8dc7222419d89c88dc3128c2d146df8afe347236ec40107a91b6e1b086d98b2a16da36bc2db1ce90e6e1cd840907a91b2e2c0832e84bf097c2db46c586660cb40e281748c4b12f424245ed8c4a17b2098c547097a0262088c11102611af633f8e5c8d6b0cdc41b46b38846159a355c1270d530b64173469f866e29ba34dc1271a8d1a6619b8a748d2f0cdc5344689943a17f450946858b1e0d142d5466d8056007409b466986c219a2335c4150acd19a62ca85ba8cb7164c28e447393da11cc4f84649838604540ba45798af2113a319c35708d9189619f8337116d17b644b833b13ad14062f685008c3f0cfc465461582c2184e1a88edc8c1f0cfc46f460b8d72166a239c47313ed17f6505843b144117ce35d859e8be30d0c0b0832e88e727cc21d89ee88b7116c23945e7867e179a2f6c33f066e22d22f3c3371161177e21b8ed08bbb10dc76885871c75176e21b8e350cda11322ebc34308c1172e56584b51581172619f889a8b873a445a545bf8cfa1a222dec1bb070915d66a284508ae30b24142453189c610c6218859e89bb12dc26e452f8416141a294cd410b32162450145258a8e33d2280c8950676275227fca1b1b3a27f227bc21f0a0d13ce19f88c689df01742b844e7853a0b4a272ce411cbd1386270833f066e22b2270c88b0676272a239c8930676274a238c1db0fcd11b62c985b688bb0c7c1c141f9837607e222dc337067e22ca144c2a90ac506c62c3858b138d01d60d8807481bf037c1444455836e345a00ac541002910ee2a38524885306cc5a9442582023a3a20cc2a11d29105e0e08e9e879b040416743cb852609221d9c3f50d890ec614a86b4874b018435942ff894e0bfa0f9c4a503e502561f68094807f071c01f43a3822a3b6a1c9c1cd1b090e460e08dfe871714fc29a4375838e387a0c6c18d069602921b8c3d707aa0e7c72b434b8036007418ac25b01aa0f52186c5a10b6616e42be832909390bfe0b7849e85df1684175c16f058712742c08332831b0304061825b005a) (ReplayFast.packedGroup 6 0x2c9a21dc2d905e5081e21d803f040e12242ed89e713ea282c3588a188bb710ec01f82070912176c2ee89df137a0e9c67686b90cde348c4fc45dd8bba10dc1d385f31b520f2433a8ea9138117764db858b042617744f483570b3a1afc2e389e5084618fc76185668bbb162c25a863f13c9176e21d803f040e12244ed89ed083a27c41e486bd13d512264f089bf142627bc2ed8a048877081c21d44738bbe113221dc17708e612242ee833d087626744d5897b0d6310dc35845f3874e10742f9443b866e0cf421d897312a6162c1d3841d0b3a1ae436086630cde1a3c1f4845109b6138c01d8127035a025a21dc337067a10ec2ed878082630f240988cf88f0310dc4ab86b1874e10741e485f3889a0f942efc6670ce510ee4a7895f0b16164c58884b10875177619e89a512ea25544cb85db874e162c2ed4489807e2c5c19e8985130225c41e4841d0d7a25fa239c03f02ee12242f9833d08e626744d5897b0bbe26ca239c337067a11cc4a98973133e162c1d3841d0b3a1ae436086630cde1a3c1f4845109b6138c01d81270976025a239c33d0bba11cc4ae89ad0b160e9c20e83c90f65177621b833d129e25f44bb82d90b16177425a8e390b3a1b4435c85a90a421ac22f9c03f09120cf44d28975134e265c2c383a70bb735146d44489962e20dc19e898b12e22624239c587096a107469342078f0200fc1038aaf02c2059c0b586db15ee12c423985db0f0e10dc598868b09b6108c59a447393b627b44f8848913dd081e3c084730bb6081c4f38a21141628642efc3c9074e10742ef8e4507c9081e2f989df141a0e9c20e85870b3a206c47c86bf00e2081a2f9c5f30d022cec0b086130efe1c1c10983c90bbd2cee59f8e3513d20f2450d45db93c2281450783c9074e176c30a878c88e700fc4ed89ed13e20f2423947818f022cec557816702d62bdc3cd4b3b8f36184c0b087a5067a26cc4ce89ab167625ea052c19d034203c405247818f022d1c309816702d62bdc0b08b43067a167c35c86bf0cfe171c5a989ad12fa267c5aac43719f12d4e59f8999133625cc5a8c4210a5f151c2b3425b8a5e096c00d802d07592d0e3098161067a25d44cb8b4313412d1e3c0861302ce05ac5a38af79ce601e42ca8af6968f00fc3c0861302c22c5c19e89851302262c4b88b3b896a12223c0c781155e058459d833d066e1bac4af896516870f241d385da8f032cec3c0833d066e259c375895f12ca2d061e485dc967f10dc7534b3b807e1bfa594c79b0f1d2ba637f8ae8963b0ae43b74b17867a260a57ac2e106592ba649e8339139528a60628ae8807f28a401f4ae588161ec2244c3c9083a122201fc4ad007e10fc27f47378b321b0434784db08422cd22dfc339126d00fe256803f09fd084e39b893a826312140b08b1c807f04c401f85bf04261e345728a19141628744f38b2914012b964dd8b3515ca18fa4ddc58b0b1226ea2dfc57d06ae2c5c588448989b616fc2444ae5944612cc3c34a23927e0ce44e64131895a2bd409845298816134a1bfc37f141a12cc501437f896e12d44fc4187883e1712098c03f144614a41bf82db02620c7c1a18381070603f40c382cf053a0cc21bfc4ad09fe00fc1bf8161065e0d0c098468987922b92294c4ad0a52160427f45fd91e60ce44724529895a00fc2fe8343065e05841bf84ff88fa118a098c689026214a435c86b70cfe33cc27f8b3b0a4a28344f48ebf14052cee4ff8d9d143d17f609885fd0a521adc67984ff166a14943bf4b35928e0ce44ea437f944616042be8433007e04bc1bf803f167d288e25684670b02288c59c816116692ce645b819d0342006c0f580a4966b00fc51184ad08ce110c2c0857d08660dfe09885fd0a521ae435f86c1167619fc2e3868f06862cd4197832d02ce01e457b831f16721084271856f039e0ac41bf4b3993c62ce44ef4a23895a119c2c0803f1446058459fc68908662cc435c85289447288c19781bf03392cee35b8cf30d7219fc27f8b3913f236745064b399b5633e44ee4b3593fe36ac50445fd943a286450589e7079217f2344ca191416279c1e48688826328144fd8a0f142a284c0988a10966319fc598833913a6272467c89ce9663251449d8cf912812cae1978331011a097a58ec4b10dbd00fe01f8a29895a3c6a513c08b011a0cc245ac4131a15131e06184cc84bf0b84171802e807f12b401f825f116a10fc75981f302de131c25884a107aa00b445b857f163a2abc19b8a290f3616742c58589144d28a6360868f067a136c4af842112d522d65958a29007e084c12f84ad08ce22d41ab8b3116670cc4197808d0afe2c72598c167030e13341c28b2f81aa030c1674b2b945200fc109825f162e0d5c45a4a29807e084c12f8a290dbe22d619b88b48dbf1b7c5884a29866e12b45148467030e00fc109825f116a28b61ab845c916b22d43cd4a29807e097c2be8b11066e0cf4375896512be25ac5948962944706740d080f103f522d6511858b1169288e5148a23144e28b45948a2a916b0cf437588b512ca0f244af4b2988461c6e1e486bc84270b6c1b08595155e0cb40b38b2904b6084c38d86da96530d8416d832d01aa0aa42668668964f0a7412d425f8f4a00fc256825f087e3acc0f9816f098e12841ea802d116e15fc4b38b1d86ae34cc19887c1855216d212fc25f0962))) (q (ReplayFast.packedGroup 6 0x28aa5dfc05507592ef62da82a90f820cc408d817497770a8c7494bb783e20e125d9ce7306a209a41c24571813a15c20cdc05100aa066a5d8c0c10186158a5d7c0d101a6158a5d6c08b011e128208fc57d0afe047a2e8c6010ba1145e28b8582975707bc7124ba3866e27d25d0c02f02d62caa5cfc9ef1b5228125cecbb716322fd45784b95811602341994b21811e2c825b9c1cd065d127e269849e8b7f0cdc2df483f868633d2358c6b1107d04b616c812c96d300a47184b21872e00ba585c00d01ad2bf65858bc715fa055c5de4b0b96422c2c0ac8bfc9643054c0aa8b2096c7184c18f424b8a46092a5adc3230b852d1e5a58c97047a31c259ac0bf16692cb62378e98868b129c223816d068a19d633a84a0868b129c1a2849d07aa05b4689416982d21272539c5970d32160a1cfc39f164a31446254a678626259608c8582922736a44cb469985ba244a1cfc699073d244e16f802e856f0a6415b491183b61ad620e84e28d3308fc11c8b2c825f12b4220802f025e119231dc33712250e7e6348c5116790d16253849a858702740cf4199866e2442011c6c30c7500862a082530a6e2594010816f094e0b0c19882af0b6207346fd40218a82094c29b855716c6150412985370a7610341e9839f072e1b5c0118021099e25940478e69095a11fc18d869703320d1414082a301b604221a2c09d03220cc46868a69198904b609685aa85ab275c50e82bf1201066634c8a208043150412985370a7610341e9839f0dae2cfc2a082530a7614dc20683d312ca007401183c70042155c04e8281056215145ad85a3066212b40b08199068a0b542b48b4714e50d1635286a70cfe1aec72a848a85ab350404c84b50d721afc33f85c71c6a15a454e41bf868a33d20ccc19914d60cdc50641999a8233d435f85c70ad229141a28a66821332dc65883bb169500864b2854104a614dc29d840d011e04242d18b7300420cca084c55d01ae0d945b44021863615142d184ad16e60cc41a182af05aa008416981bf0502340c0cc847719ea042435a882496e7059c0c880d705460a024b2c5411de6094c2a0853b0a6e10344b2808f07a6008c5b7833102ce035c163828116e306442d14b6f86a637da5b4c16706612d8e2a08b3f8956168a4b2c09d05920a023c7c5411c190bfe72c82ff088a0f5233cc78f12c916462c88439079212f459f867909092d862c3858b14a92d7e0b784a096b7030405f836896b30cf44754b3f897a2cfa5abc13f18192d4e19b89c0921f243c40d4b47866e287a5a1c5250f09298e21b843514c52cfe21c8d2e809b05bc026467b8b1a19ec2d44b3b867a23b259cc58d097a10e46d185a8966b030c26a4b3386ca059c1974a2d83de28b2438c43710e11f061b187c106592cc60b7832e8be312f42f8467b8cf611d258bc5870be21672473c337067a239a2f8c6b90d6e19fc67985f1090d2bfe14680ed1aad267657f899c8d2f1a5c505419386c216540c948ef867a23ba584c4b5109d2bfe19e8a0a95ef12c42a285ba95d70cf44f74ae1867a27d2514caff01ad26b6123852a934f3b14351496980e209120c9c2db12d2064a4c7c98f067a27ea3d6c7ad1409259e2c68439097a368c2d6478d92ce1e324d0c161033926565738a0892ff0cf44d849779d4633aa4a7c573090d243e19b8b349037206c4ea4837867a273a40dc33d12d51ece256816f1d611e961e483e48f1f0cdc4a046eb8dd6274a383c6eb0e0d1bf637e89ca826f107c1f2404d833a067c02681368f0310844ee477f857e04e23aecd3109b51cde2c985b48dff03fc0fd80d308591b4e15d82b9121d1b4615c8568862b0ae409c42078a8e1dba00dc16f094e0c5410388b71672006c0148136840f129c0b782068d7b0e9c20e85f39a7e36a22eec5471a55173634786ac814b0294177c0510341096e03c82fb0659081e2c082e30942102c1ea801d026e0292096cecd0d9d00fe103816f0be604b44a4803f0d1a1d7201fc20702de00fc2f9812d143a284c4f384211432252451083150a8e12c412d8613138a1e6c36985c70ad60ae4480425b8be61e3c096c03f040e05bc2f985dd025a2abc34689bb04b612c439b821284b705bc253849d093e1604177825a825b177401f820702de17cc253831509621af430985cd0da204b44f489c708422c22368c61313c6294c37f45cd82de129c50f85870b9a350c78a83430f011af625885a30d7a073c3bf870704262cd42108eab0f4d1af65148ed30186134a2eec20702de1af434685dd0da21aec2f9861319da26fa35ec5f30f19177601f82070be6284450783150bba28522f9c03f040e05bc2f986130d1a0c5425886bd0f4a0cf44d5897b136626bc4ad84210daa1e6e2a3858f0b511e06198832f0a8a01e42c0857f0a3a0e6c25046bd807e081c0b785f30d1a0c5425886130d7a0cf43c0879b0f66162c2ce86b70d8233cc34787a709b610844be47b3929e2bac4ae479b92b226544bc478194a626a44bb86ff8842349a35ec03f040e05bc2f9868d062a12c419e89a71342268c096c58702591a361ab8b328be717cc3cd467588160f5212dc333065e0a9c12d45f3840e05bc253803f12ce1bfc19b833d12be25ac4b184210b12167471c86b90d1a19bc2718ae11ce1177e1d38d22862b05bc2538315093d177625887a68bb7049c69d44898416) (q (ReplayFast.packedGroup 6 0x2dfc1458b81052e2e1405b80b1015a04140158019004a097c1948b77090610a430186090c4e0f3c04a851f170e01b45bd8201002600dc70e8ad898bb0a645c9807b080e3172654c1b9187e0bf45c24ca780f6052a652c14b16e918b614c846f0c59328e1f983fd07f22e345c48b8b011e1aba650c2a301ae0b4c2098d5c8bc306d402e80e70b9e001c2f08297051a2df45c08ddd15b2146464fc3bd1711326e1de8c828beb06d402e80e70002000c0a085f5077a2e2428c8b9319330fcc14d85e485f32e140da8b75187e0be41964c43853a326a3a6c08718850a560808dda84972dfc0ff829504951b7602c8b7901d21d3436e8d9916f501ee03d8c0b171a327c5c480d3191b0efc64c40e781ce03ac6464c9f98162e341de807a993b142c5c44c9b84d20f3264cc57b170d323e07480e5191b2de402c8ad880f701ec56c4c8b8952119a644c3fd07f2310c5c44c838a262e22005c00b076932063228e2c98ff30040428b7e98fb09a41674c7b85d208da63ccb8d18ef0ef463b4233852a08ca323cc0116fd00e601b803916f614145c345518aa22e342a9c0d5018210aa2a8c2a516fe021414f8b81055a2e4c02e828701aa034407683f30aca17ac2f186470c0215442a985230b4a169c5c58b9109aa120424b8b771cfa05920a3c0070012051a316c2310bee18b215bc3f9056d31de6818ad883c731a40f14c758bd219141748e2c98e706a40d58c7196ea0c245c24965822e2592637cad9020231b61de8b8c98d70ddc1c94c6982ae3142633c46f18a130ae0e685b10a6630ac26a406380c603e406b4c65877a2e342748b8e98c706ac14685e098c30fbc1f98b8918bf142c5c94c5d85160a445c08dd916fd316e1ce8cfc98af35fc73b4c5580ce303c0398b7b0062082401c802f1afe2e1a629cb83182f0c045ba474d8352069c5ba83a316ed1b76289874c846714345c942118772012c5c3415183fa3a0a016c2330422083c104827d05060cb401680fd06f60432016c20f04120a0c2a085a104220ccc13e8b7f046608d40168029004e019c0d181750902314c5c681011bc21b7460b8b911716101c0a88b9316ea148c2378dd698a7083c0148b7904ba2dfc11a81ff07de03ac2868b93052a018404282491b16178c0d48c5182a22dd2620c37d170507f61de83b915b207f45c346ef86022e0a2d7c2fb17050b4606182a704d20b42183c0850ddd019602b81a5035a06ac0d481a717222e145ba8b77080a13a4032808b022a134c26686930b5e12541838d11188108e611c823d16f62b64024cc5100922e32628c3bd189b366456c4c4b892e346245bc08501062dfc318c32916ed0c96145805f0d9a17a431881ff0406192c12e8b7f0aa20ca428f8325116d31166878b889887343c5c54c419afe00ba61fc1a5029d14262848582987b150c2834b5d987a2d741de8cd4987b0ee41dd8b6c927b30f449e8875024e21b249ec123024a24f261ec8070fca04a44014169894e05a20a2c157028930c60428c30838b0ccc0e2832c987710842714c37886e0494227449f81920314047808b093d30c61498634985f3aec1104c2d8a823b3a29ccdf30a7130ae26984a3094130a6046808b1bf130961d28dc308512c762a38b1c84cb09941404c218056094c1718bd11c2e0ccc206817307a53076046808f1c2d13de2a183ab09ed299e129801514530a0c07980a286570cac2c147818f0227fa116c201047608b242ac16f0c25214e1638a2890971004215483b84a639ca415c20b17d120264668127112d1b962cb8316891f07040dd86de890b0cac1ba85828627091c372430f980214720e4c30f06260724533814a87870d5c1c043af84a20cca16bc8550b261ff442b88090b3e1ae435f867f0b8e0b5c219883b0b46107c2b385450b6612c4247884b090a0f1c1e4853510a50bc620f856e85af20ec2c9858305ae215c3fe88550b3e1adc31e86bf0b8e196420f81390efe159c418854502f616d4415834306b6162c60e82f10cb608f41d783c29013150c404883b183f0ae420f81389777104c5dd4b73838e2dca60cc4a3095605d2231c05508c5253e21c8eb48a4f151c293449989320cca33ec4b519e619f44a785a897bf2f7c2b74c179d8e035a607c037181d175611e85d4982b12a427481cb08ca110c0a54c1389523c6a608c48102e9303e11f8072981b04042154c0b817e034c2154c0988021ec2603cdd51ce60c7a5ccc1cb029d2a0e04280831731024e3b08093146e210409f8a82980b207440c84b7104907ee07b81bd03f5300610782a5046d2ffe0a7814d017e38025fec00b00221b325fcc3ff07e6136a5fac53f0a6d0bd602e805f05e912e62a584b90b51043e087814c965707240a7449d893a1284205839716de2caa5f9c2b10add1dbe67a876f17b30d0c5ec4bef83720fc47144aff87e206e457f40af815e16625f6c547107e0e14158876e97d3015c5904be784ae093c01f4be5836e378a5f1c4e91a0d0a2629982888197129406546cb82de1b2a5f0c57f0afa05bc71e8e58887b041c21e847497bf3a1c2cd4bdd85b639225ecc2b107012f462a08e4a96bf129c5af4bcf894a39b231ac05d0c692f360d58e2a97973a6c6c0822e8bab18742ea8073179300141154bc7967e00fa163c2c9058e035a5e1c357070a0b243464b538b2615842da4a2b96a6) (ReplayFast.packedGroup 6 0x39c3008b8d019a0592002c06d1712017c5ba8105003e009403d800501b2039c06b8b8d080a10045c88c25171500160368b8907fa01d45be805f16ea06bc041805d002617a42f58d5f0caa058c14a8b810472012475c8ad9002200141da813f1aa90a5602f8b7500ea2df40b18b8305da2e140368b8906ee093606d8ad91c0a31b20b1c06d17120ff402f8b75035e004c041805d0bd2357c03a8b7d020a18d43648231047208045c08b7b00e2047e6828ad8823301b45c4805f16ea041400f802500f6036407380d7171a10142008b9108aa2e2a03ac02900ea0aac2d7823680eb017c0b0811f005201d40738c8f171a2e046d2829f052a381416f831115b20df40718b7880eb00ac00c801f004a00a45c7807517023694539844108f501d65c2850d172601d40368b8907fa045e0368b8900be2dd404181af020a004c6c98b8f08de2e4402e85e90c8a178c3008bcd0692058c5bc836b02ee3792058c06d1712017c5ba8083035e04140098d93171e11bc5c8805d0bd219142f186011bfa37bc0bb8bcd06d637945bc407580da2e245c983fd00be2dd40d7808300ba004c082802b005201ec17481191702323c11b8c010bc617a406a8b7f0c02192c0b284811d0a0f6c5c58523085215547078b9080db017c5ba802b00da06dc6f88b9080db017c5ba811700ea2df45c182ed170a093456c80b105d20174009802b0032007c012807b050e0adc5c086af06ee2e341b480e70b4a164c12f82bd04762dec2858583172604745bb80830bd2192c2aa851f00d90af6015802500be2dd408b82ed170a004c058824d15b20a1c03d8b83056e2e041bb86af171a039c1838b7f06522ddc04186cd04022dec16883b6856f0adc208860c856f004c64780b1049a2b6411e830716fe017c5ba811705da2e145c982b7064a020c31842b7972600ac2b28cfd17190a1e15082a717022dfc647823d060d01d608b82e900523694600823717022dfc1558c8f00ea2e12126c0191a3508b668d8ad883672e1473f8b7e834f017c5ba801f004a01ec6fa8101170a374c1768b7c82370ca45bf41178c1a103c5c8805f16ea0fac0db8403171a039c082801308122e2c0438b8f0c6a01742f48d5f018600646818ad902ae2de42898b7d08fa11ec11684f108862dec2828466822b17dc18e4075810a017c5ba8013020a009403d81b500ea2e0408a8b7d053e045c6e9806301fa2b645bc8157023218d465185191725046614f802918f5045e02f8b75036a021402e801307d6103c20484110bd22e445c58b930c96148c2d38554822b017c5ba82ed040606d4042805d0026045431486410bca09341a7854f18bd01d602f8b75036a021402e801300ea2ddc08b8b8b02322df417681150c8217941a4834f1c5a0fb41fb836b0b4a2de45c68b91072205b467f411980ea2ddc08e811b079d045e03a8b77023a046c08b83cf16f9045e03a8b7700be2dd40da808500ba004c082820305da045431486410bca09341248349069e147c15a8c4b1ab22e4430e84bf1a2a0af208ac61b063901d602f8b75036a0174082811502ca12042898b7d040604645c58d190a3e01d428581168233017c5ba81b50a262df402e82b718bd045e5c983f9099e2e2a08ac05f16ea06d4042805d0026181405c80b187d6183203bc6070c8a18ac301861b04060bb41e58229056a37ba02fc05f00ee2e4c1548115055e02c203bc05f00ee2e0408a82a1053a02c608b833480ef01dc5be8b8306020a1a03bc05f01820064058823d04722b6403b8b888093323c085804916f502c60158419191e02c408a8b770106004c03d86c905d2053a058c05f018204545bb8119022e06cc0d38b9116f2016456c850f17120ef46328d071719017e015805f01620edc5c440b187aa2e4c17e8025003e01ec02f80d701b217445c280b116fa04545bb801307fa0dea28ac6191b1609321eac115022e04641ea86ef171614543138b888ddf14cc19943d580be046408b802b0a2a2e2431383d51715189e17e8025003e01ec02f80d701b217445c280b116fa04545bb801307ea0dee1bd81a702a22de21bdc0830d920ba459542fd8232045c17e850f17110bf6012801f00f6017c06b80b116fa08e45c0806318dd017e02f85d1170a01ec0738b8d05fa2b6407280e317022de41bd8d91171d0bf60738b8d00b22de407482951701017e2e88b8500be2e0c17e8c3e80bf006402f840908022e245c680c318ed017e08a8b770106004c1f580b116fa017c05c86050186041400c8b8b08522e44207840518f22e22304c01f004a01ec06c80e701ae101c5c645d1822a0d0c28dc117065d10661f983fd171a33f45c440b18dde02c21e7c51b0b050a1e03d814e80270a1c5c9850d00250a1e0098287005208dc14d8b850b5e004a058c029046d02b65c680a9971202561de821115b1004e0548287020a00ac00c801f004a01ec5be8299052e0a2c1488b93170a2e045bf80130832035c0318b7915b2097c1948b77012a01b45bd8d751722142408c844716ea0f6c0ab8b8b1b7e1744214409596fa0a445bf8297170a0ca40098299172601ec04a8b910b6230ac22384d4812b2df41488b7f05322e4c2998b8b0a3e0a5c5c2832916ee02dc08284830852182431383cf071a3272009cb7d05322e4c2068b8b08222e241c684131722007c62e8b8d0522))))) (q (q (q (ReplayFast.packedGroup 6 0x354007824d00262df4066806d15b231045bc80e307d6035406780c900b6001403d8de1080231745c88b8b035a021c2f2864f074a3292009c0130b4202545c680251802353c1414025800a01ec2138c190c25004e06a82ce801f2e2406a800f059e03540368ad900f6168c086826d04ee2dfc5bd823b16fa2e0c680837716f22e14009802d1b49003e5c4806d15b231b41f580d5019e03240368ad900f601646f0840117260b3c5c88b8b007209740128b7d001e2dec6218b7f0a461a72007ced9001e02d2012c38d1c0a01b456c8077076a19343288d8b1a2a190c07782e900be01245ba8145004903be6d28c010495012602f804906120a6c5c24077800a01ec03b40b584ba080410d40b198d22de2055c06d077e2b6203bcb8308de305c633407598a6319a036c06d172632746cb8211171901b603a8d9700da2e3203ac74d1b2e2e341f98ddd0dba2e02036c2111711018e0db801f16e9017e0db81b918e1004e5c1806317020a7c149808500be31cc07182e900ce01ec1808c9b16ea2e3400984ef186239f404580ef0d5e0dc2009c101053e01ec1f58ca31ba6004c5c940638526091c0428c7301c6019c02d80050562018c11f8b7b18ea08240368b8700ae2c842898b8b07ea2e22036c3bb1905018e5c085af170a018c045870880c7017c63982e9191e001416d8e2d0c8219142e98d7b18aa0c2c5ba405f82ae314a02cc06301f62b6402c8b8100be14345be823d05162de4647800500f6142c5c483bb170e14145bd8201045635b42e78c0f02ae3292031c4070855017e5c780ff080e37a202cc4071819012617483091c0a2e141b5834c804b31045bc401f800a329a005c00d002601ec00582a31bc1004e0478b8b07ea3272005cb7915b22e04005850d16f9002e0ab80ab016a02dc002807b0d421b1c1748b8507260dac00584d703c618442ea400b8b620fac2694005805601b45c4800516ee002c1f583fb07ea2e4403a8b8a801701dc5be800b172201ec5c7801301ce323c0318b8d1702035427481a705460a742668b9316fe0c7432e80b0802701b45c4805f16ea2e3c0058b91000a2ddc00f8025002606a40da8b79170a016456c80491bbe31b2024c4eb0182035420b8d0b06b605b40fc401380ee2df40368b89022a2e1400982a1054e2e045bf8085040608e476f40138026012408b8b928027017c5ba807716fa04145c18115170a00145bb805d0026178c6c5811b044a042c5c0837706522dfc124825d0599042e085823d0231046e03b8b7d000a2ddc00983070235045602f8b7500ee2df41768105822a2e4c0248104823331345bd410580be2dd400981050c6a01742f2861b00ee2df4364823104022dec0388c4c822b045403b8b7d00162e440028b7700da2e2402f8b7500ba004c00f81170bca1b2430d823904622e0410080ef16f62e341de811e822f01b403b854500162e440028b77003e009403d80871716102c24b80d70cb62cd208ac07700162e440028b7700da01ec06a8115010a021c5bf8b8b0552125c32d84d4822b04545c0807716fa017c5ba805d0026179430d806d1712004c11c822e822b01dc5be805f16ea0174009829d16fe02146ad831c80ef017c5ba807705562e140da8550816300145bb806d1712120424b83b3171501de0028b77023a00ac00c801f004a00a4539823680eb125c1e94063803e009403d80d901ce035c2028b8c801700a40318b7d00160aac63d806316fa002c155805f16ea06dc0368b8908de00145bb8013020a04646c980850235002e0318b7d170a01d403b8b8500da2e24082805f16ea01d45f285fb0caa06dc23780130016364a03bcc8f17020a7c08c407580c62df4174805f16ea06dc0148551046d018e02f8b7500c60bb403b8b8480c7018c5c0806d171201d402f8b75036e11bc00981050232051c6c9407780c62e041748b8306ee0c8203ac06d1712017c5ba8105053a0a845bf8b8505da04545f24049800a2ddc015804880c70064031822c802308e40084063991e017c5ba81b700da2e242378013047a0042024c085010e2dfc5c5840d0a6605cc1ed40118ca62ff41da400580da2e2402f8b7500ba004c04181af00ea2df40318b81191e00145c8846f07f617ac32a83b500220e243668b87047a012c56c400580ee2e14012801f022e00145c9816100da2e2401580190b6201241fa8b8b051202c2024c005172601dc5c285b1004a018c5c08049003e01ec647811701ae017c5ba81af0106017400981050bc618040b28481166901de0318b8100ea2df402f8b7505da01da031c005172601d45be805f16ea06bc041806d1712004c082801f004a01ec1518609022e035c03180fd02022b645bc8b8d02ae0fbc5c18b2d0c6a2e4417482ed18d62e1208bc005172601b45c48407019b02545c640b184be0cca03bc049191e01d45be811700da2e2402f8b75003e009403d83eb07de035c5c680fb1d062b643638b788093323c0028b9300ea2df402f8b75035e01b45c48013020a00ac03d80d5055e0aa45c28b7f05da01dc058816507f60fd42408b9117160f6c2ae84d4800b01d45be805f16ea06bc041806d1712004c1fe8005019a2e04647804902c62b6417682871709033600280d500da2e2403a8b7d00be2dd40d7810500f60a741508b7f170a080c176862d0762058c5c88b8f0c32) (q (ReplayFast.packedGroup 6 0x2ddc6b78031006e2dec13482208013003c0808b8d000e2df4002801f16ea01b456c800316f2055c00080b70166036414d85f5172601cc2e785e11e3d001e5c1801f16ea01b456c800316f2055c00780d9000e2dec01b8001052e2e141458b8106ee0a445bf800506320ba46b78630800f000414b8b8505162e041bb8291000e2dfa002c00100da2b640028b7d05160a5c148823b17022e145bf8b7b17060ddc003c269059900160008007170a0a340044003801e03f45c0800302a22e22001c001051e2e4c145851916f900060078001000631847414003800201b4005800f0206000c5c580051889000e00f8b7500da0fe41fb8002801700040028b89001e030403d8ca318bd001600f8b75001e01b41f783fd07f62e3474180039726002c5c84001800200145be8003000f16bc007806d15b235445bd823f000e2e02001c00516fa000400f8b7500da2b64001815717062de417d8d9480070124000800516fa22dc00f8b75001e03640368ad900b6355400180370c6a2dec174802c800b00145bd8201002200942e78d6d045500960028b7b00da2b6401b8011003e2dd400780d9018600940394005803e2dd400780bd00da2b64002803902ae2de474183bf170e017c6af8063010a021c5bf882b1715018e0368ad9001e007c5ba815716f23a0c1df8b8701b218845c88e19193d017e008800f003e2dd40368ad90072055c5bc8e83077e2e1c02b805f00022e0c1bc826080bf01b456c83bf170e003c05e80bb000a07fc01783bd072a2e2201cc001116e00e4024c00f003e2dd40d48b791d0606dc5c8806d15b20efc5c381fd1c322e2201cc011001e03640368ad900b617946aa861b17910046007806d15b208f45c08101171a003c061806d00222b62000c01f16ea003c06c806d15b22e140008b8101fa2de40ab803916fa0bb42ec804916f500e60008009970201b456c800f000f040403a4001800e01b456c8001047e08f40318b7b04122df2000c00f01b2007c5ba8b85036a00040048b7d05da1b22004c00700da2b64004803716f600b6104800f018208da004c007003e2dd45c281b500da2b6402d800f01b20004002807b1aaa31a402f8b788003001c5c2801f16ea003c06080bd000a0214043800100122dfc5c5802d16f6082c5f48b8700c600e42e78d6d00ca07845be406585da08a2031c00f018201b456c823d046e2df201cc00f01b201b456c800500f60efc0398e83016100b6003801f16ea2e140368ad9047e00b45be82ed0e5900b663f8007803e2dd45c281b5001e036405e806d15b20014174802d16fa018c0428087000e2dfc5c5820f00ca2e1c5f48b7b00722e34741810116f22e040ab806880bf017c00740698282358c6074065801e01b456c8065170204041df8b8c80cb018c00382e9003e2dd40da800f00da2b640558e8316f2055c0a08c810bf1018e1748039001e03640368ad900b62e34741810116f22f345c0405f82a2320a02cc20918ad00b6174801f16ea2e140da800f01b201b456c802d1e4e176411e8b7b170201260078101015900b600f8b75001e030c0368ad9004b055c5bc8e8300230efc5c3857b193d003e0088b89001e009420780631721009602c8b8d00222e240368c8d15b1003e02c8b8d00da2b64024801117120e540088b89076e01645c6802d00222e240368ad9001e017c5be823d191e10442048b93171615940438025064a2e1202cc05900ca2e2c5c980111712100c03d80690152025473f8b7f0a46017c5be8203001e0a2c0368ad9047a145430b40a980ca2e2c04380111712100c0168069001e017c5be828b00da2b6411e8c8f00f60c1c0d98025805a003c02f8b7d051601b456c823d191e001403d80250d9102565c281b903562e446848b7880cb0044622402d99122e4c64e8011800a01ec03282e918a20044032802d170a01b456c807b036e06a45c88b79170631947864065802202545c6806d15b2003c02f8b7d051608f402c8b9300ca02a45e5884b171502a6002807b027a3292032c05f16fa02545c6806d15b2003c1458011191e0eec5c38b8f000a01ec2ec8b7b00ca2de40a58b75036e34245c84011800a01ec0a58095171a004403bc05917250046007805f16fa2dd404a8b8d0516323c1fe801108de2e3c5f18b90805b06d4016405f80da2b6402f807599362e3202fcc8300ea0a94156807700be2e2c5fa8c0880ef01b456c83bb170d01d6033807b00722e346bb8b8b0a262e2401c8b8d00bf017c5c8840500da2b64632842e80bf00e45c6800f000a01ec02c8b9300be0a3c1c683f5010e323c0368ad900b6001403d85e50c9e0e9403a83b480bf017c0db8c508073144c054400f9702003c01c851316f900e60368ad9016a08ec5bd803900ee2e3205ac039171a039c5c0800f00d201ec5c180cd1baa02d41f5840f081210445bd8b9117162e4c10080871db20a646af80e30d9903365c18039171a039c5c0800f00d201b456c805b00f62dfc04282910c2e186c6af80cf019a035c1f5840f0bd22e44071cca90c422dd2066cb7f011e03345c540cf96fe0214073806d15b2016c15182a117262e1417c8c98819b142c29e8b930a461cd205ac039015b2e340368ad900ef1414024c3bf170d00e65c08425001f003c21580ac805b0ba461f8b74804b0ba41768c5080270a7463e400f9712) (ReplayFast.packedGroup 6 0x2e9a14fcba919760f84657429d898a16da11cc5b7116a16d2085c10b0add069e2c081a6818b0314068823885330d5c58a8b10852f0dd40ba82e30b050a562608632836b00fc1a5400d801a06d20fcc00d03f102ae00680aa812b003404a41e7801a079a149c00d19410a460068852851700345394289801a301a143c00d058d09f6006849c84ef00345b7412f801a04ba135c00d0d31097e006825e84c30034745402f801a00ba126c00d0881092e26082fe849305bc557423b9a1e147211cc00d01a6302c0f34233884232ea118c4b11dad08be00685931dae029c2db8545055e19ac0f342058b260812116c6cb16bd08ae0b783308453155c5e84225898216ca0fac00d05d6396412881f48437155c76b40fd81fa139a0c3c1870b31052e4b2814a842b2c645a684d91691084624083d2841f10e423a420b8aae196a104c1eb0585015602a82ee840721fc19f894681570d5c51380aa8403152420d856681ef03dc1c341fd8872296a0fcc58303eb111c222802e83c70fb405c405d8cde01720f0c005081a2f420dbc01500ce02a40798e2e82c72f440b18004828b1b8c19b8144836b023416241b3942a12f44fd41af9b6e0c5a094c0490fde04a441041a9867e21da0d3c07b0a3905ce1478bf91aad05b6210856e82a3155c29a40e181c205420b2c3a11879058e20683d282a30f7c1f68ac2829305244048125024627d20a4c8450fe204a4411414785a609f20a2c33f1155050619b80b68237163439940298052046a09ec4a51ca504ae0408a82823f0d8c5de411b80320d1208cc2dd1ce900965ae8025199d045e7838cb4816f02dc50b410b86e614c205bc81f143202dc507810b13a6076c2cf86c10d1e040a08ac4a71cd5042e50b810b1436286405b8a0f13fa12dc2c6863e8217042c50c410d8b0215f458884951a39042e08589fd0b1202dc5078a1713c610842cc86c10d1e136c25883570b71042e4fe8589016e283c50b854508462bba082c385056203fa081c42309c503ae6ae831e808310d42c4859d1b421ae435b86c10cde19dc3478e711a4611d421e84db008206a40a9812b01d617bc6f640e7846a085205bc0b71431035e1d18612817b192419740b7816e12c43b68771017a286c26084c5098627f450385890872040c2cd86b90cfe121c0b080d708b60b1c1ab8331070a093c69a40d7816e12c405e8a1b0982281c4fe84390b12040c2cd86b90cfe121c0b080e713e212a42d184c307ae278c262876d0ee22abc4e080d7033e068427684eb02922e5c40f40d7813a09cc06b83630661040e05e8a1b016e130450389fd087212c4383868d02c2121c34086bb19e1039e05b80bd1436130450389fd08721624258859d0d7219bc33f8d3b090e05f444984ab01e2168c0f780e681ff3a242cd40fb8826158a078c4371a76121c077c1211341036603883c4816f02dc50d8a19017b207c05e80d9112502f60678a17143202f44a2831511f9039e2a1870681c716ac694856a81b3161c1a089450a86168c2cd84a909461ae44f88a070cde30da067c543167d03365f98386816f286405b80bd942e107c4f140b7816e1b6c4e040b7942e3b5c2a285c519d900960128cde816b269c2b340b384b20852058c53f007d02b619b880281570d5c04ac095162102a629f8506814f164c261855f0b6502561c18381177616d203dc39d076d01de07880a680eb014c02781a080b7016c11e828b1aa901ce1298c2100421b12036c423083a2a22034c78113f5019e2a0825305050196210856680c730642d1405f883e1b0a02ec573089d016603c86e480930124092812711290126465812313e500e62598976806f01740308bb8805b07d407e8380804b2d741df8b6480230e8c188400b80ce0162003c57d0afe001c012800b005a09742c980090f59002e012857d0afe164c00480070016265c2bf802c801700942bf80071a8200dc003857d0afe002c2c980091a821adc6798011156e2ae42be857f172a00342c28e6f06860cb412884f717420ea40074037887217c2016c4bd08722c5a012c9fb00161f7c00fc4ad1cd5002e003800b003e00942c9857f0afa002401640258b2612042658d410d6e19dc288858508ee0092016c7ad000e350435b86770afe15f42848511003e002c2cb85930b0a00245e884cb08ee009455b8ab90a4a151c1a1802d0d260cba012c439097a118423a82ed1909007e00585970afe009400f8343065e0cb43498c01005b15fc2be850908ee321c1768c22804b001c5568547155600844c7401f99ea001a008cbd104a6151441f832c801f12b427f400b8016150c7068597000e350435c866f148228e42ef8a308017165c4aa833d137d001e2be857f0b26001c004ce5916be2dcc29440078012164c558857d000e1ae4337800b09fe164c50a8abd0b0a2a8434d88588013164c55e8ab10872161400386b70b2e293450a82d90b820024353866515a20e84548841f0ace0f942a283c70a420e2c566400b895a2a442ef8aa080131aec003c59319e22ac2002c54104a614ea001c001180209ac14f80f31b920b2c3098b7101e609ac053400180060ba40038b7d000208cc323400380da000c000800f000a2e04081828f00ed00160038b7d000200141198b7e800b00245c2800716fa001400f8b7500da2b640018b7902ae003c06c820f0652))) (q (ReplayFast.packedGroup 6 0x2d4a1c7c42309b617342b64035806a141a1c4c423083e22f21afcef91df505a62648168863b36a453e40359afe00d2177cda912e50b9653c82c514ed017e02f867284d32c641348c3285af05bc253844507a2128213eca2904fd09a61dd8c34839b073420e842312390736497841f123103160e680c4846b151c490422f980214345fa422785420b3a107cd0f0a160e2a100cc9319220eec59e41fd8926160a0fdc269091107de2018e9c83570e74689807a8203040470a40b58a8e02d208bc11703562e6c5a441db884e00920dfc41d152906ae5e983b9168905e611a81c882bf060c1f440cb887e032c1cb84a080c301841c7846b1b05057621886b482b7107c3bf414f8842019461d82750ade2fe414781ad1ad105360228e1d050904962a38eca821f298c0fe410b8a8e061a065c43f0cea032a023c33713dd00060008a2b0002011c0a08832808f042c0238001055222ca085c0010281011e00080b7066e00043758001016e150c2c5801f14be1a6c7798a64800300040238827066e2042023c047000216fc11789b4808f042c02380010795042e02380010b9226d2023c543008e000459f833711e226fc4e184230efd011e00089b50b3e1ae4337801f144a049c02e830708a2085c0b240018002011c0a783ce8003011c1a58001008e042c190835e8217011c0858001066a0c840fb810f026a0f5415f847f03f60bba087c1f707aa13dc68d83b51ddd00060238001069501a621183148003011c2c585990d8217fc08785430b16166436085ff0d7218e4190831d026a01a419f89cb024a01c40af8af1030601140004069915a01a4443410f86420c7427b8d1b021e01c413e813f02b6057458181790d262c3a087c071115e04fc0a68b0282171404023c047021e06ac08580ad867202b2085c1bf0a86042c3bf8b3f08460b5c42c410b8a86162c2cc86bf0b8e2cfc3fe8423021506ae02381ab100a0cf440941ab8a862cfc02386fb0dee1fe408781770b161664360868f0d7e171c41884230ade159c15982c10a92138c69381ad1acd043e1c98047864206ac08781db008e0b3410782bf0401083e023839483b7011c487410f83560c8402382cd1036043c0ed89390572080623d8c9683b706ac02388f3021f0cf44b0822712c5011e2a18b3f008d01a62c581270aea1aa41d082170a0d011e0d580470402083c2c585990d821a3c0ed877f08f2043c03441db83b623ea107c58b0b321b043478a1112222792100c04703562754479832113a211fc2118071197e365c5a54047866e06ac100832108f2043c52c812717b6011c0388b4a8403242c113890c835706ac1ee820105ca1dfc19b841f041d0b9600f890e84030f74067839483570c841ee83db095a0f7c0d587571cd60b3449c8315163a0ae44e6841513b204fc1c48b99180506ae2c585990d7e171c35b84ad07ba0f6c1ef84d702ee1b042ff863d0c460b6419e82f5003e1cfc4b1813f1a720804038815b02ba0b940d5824505820ecc6e843df9cd60e521edc3db13a90f7600f81b487b70cf400f896a809b00a4026414f866e053a0edc1db187623d21afc337067611ec1af888c87ab0cdc19d8860879f1fa419f8812876b0cdc1da41fb9bba325a0a7c33b0fcd043e1908b57029e1a4c08781fb1c150f2e19d833711090ef62a382070a4a1e9c57f8566825304a40248842876f107c1f4414d829a1a4c595851a86bf053c5ff8b56837b0cf46ab414f96ae053c08781bd05dd09f64e6833f115d09ce1af827283eb3b240fa411f894e398a014c02b005103965d6827c80b7039402d40d181a2047a1d9c0e918c50e362a08a66845f0cf44a6420f8b3e1adc33b86bf0b8e20544dd89e507661d6c4ee838d045e04fc4ef84b1041d0ed619d847111210ece4f289c9136e06fc4f443b18a8a061a1b2c5831afe11645df426186ca0d8c13043a586ca2dcc23641fd83fa29621cac8e70bf90e4e41a833710410e462a3811a871b029c12541bf8a8e06fa1c4c0a71dae15840f3437b867e1c021a6c33f069a21ba1bbc33f0fdd0dce19f88a686e3101c2b14369886e3ad21b3c33f067a217a1a7c34f10be0cf4430434f867e0d3a1aec861069f0d04472434d867a1d2a1a2c593063e02aa19ac4a91cd50c9659a84fa852f164c34682951622071c14b430b9b522822101c20306160d0444a431d91e60cfc432431983de00fa0d7c595035e35720d1c287176d014e027805303450c4616d8e0881eb03d414042f987520be2185c33d04050c264f280b707922822183c59d0d7219bc31c857905cd0c061cc86d685ff034405f82ce85fb23fc19f886a85f30eac16f42ef96962f6c0ac8c3880f316544c88079056d0a762ca836705390bb616d83510c2639cc03c83a30dc90bae05f80c309a1016616d83510c2639cc324805885bf093414542d1889a1382165c35d06be2c2a008c2db00210b1e2318464858b161c25a8d2685873574209817a808312dc02042bd86a20e0a05ec0bd062d0046008832e855f0b6c157832e856f0b6c5578361055f0e8c18b42ad88260a42155c5610abe2c2a154c33f016d0a9e2b3828d01da2fba152c5590ab62c2a11dc23b0a6909ce16d81c7065d08ae258846c83d7059c14341e583d60794685800d045506261ab827904e61c4c0c48330853f0a7c15283df07ba2e92152ccad07c6) (q (ReplayFast.packedGroup 6 0x37c0b9833f136e02dc19f810b0a861b8408189bc82e72294442889d069a150c37088a1020710dc1e48c3d074211cc09b40df836226e206cc0d900ca0cfc4df80df136e167c35c86630842074206cc065113a228c210859f01be04e435c85430562198c0b9406582060cfc01e80650b160362032c1030b16166c35c833f00ca19bc0c2833d10e6150c3708c3d11760e846d441bd8a8e0c7c3b741858206162c2cd86b9067a0cfc337803d047e0eca032c58b0206019419f803d01b322e411f870480cb040c2c5859b067e1afc2e386590126019443388bd117e0cf443985430a0e109c1d0863f0d6607fc25885450a8e14442d988c480cb040c2c5859b067e0b6435b863d05ea1b0434786bf0b8e0f8c1b581850e1e0364032816d187609d40a783ff051e03a40e981bc830b040c2c5833f07c60dac19e8185074208fc43d833d012d08fe2cd86b90463198c11f4185867a0f8c1b58c3d07e60e9c04b41038b16166c35f85c7012602dc14b810311122244210806516a2349c2a282311131040e2c5830d052e166c08183a1187a0e9c37441038d821a3c35c866f0cc611440c08185076e040c4f04297861a162c2cd86b90cde0c5414b8889074e0d3a14bc59b01260d0435f85c707c6141c2a1829707d90c56186858b0b361ae433783a1062a0d3e691888c862b0e842cd8093007a0d0435c866f062a24ec2a186e103ad0c562cd83410d721afc2e3866307c608fc14bc0b7052e04944a5430d807a162c2cd86b90cc6276c186823f8a86016a11ec373138506c619f889e82170d0449b4093847a042c2cf86bf0cb206c41b9810b0b3e1afc32c80a9071a024a0d8c42701520e8411788f1137e07fc4e1410b821602a411e838d0699042e054853f044a06c40854225814e155c2c98151044a363211ec0a9071a08f2030c3fb00c108f6101858b0b361afc32c823d012708bc05483a10126109c1b3833f067a07fc43d40938406109c1ae81ff012508f6054838d047a162c2cd86b9007a02a41d0853f067a1b84337830d067e36a443c423d8b1602a4085c38d0215075e4ed8da913bd042e01e80a90742166c35c866f0a7e1b841868da901ef25041a0888e81bf0d343a5893681b3042c47d406b8842036202dc41f01b100f6035859f0d7e196406f85430a0e0eac13e8c01074200f4213805b01ee075c0ff833f118107fe21183c5027208fc11e8c4e83af016c035803d067e22f2035c59f0d72198c06f854307c6141c1d0805b01ee00f41b581d703fe167c360868f0d7e196435c866304ba01aa0ffc1ff1495075e06f85430a0e0e8402d80f707c609741b581d7012f167c360868f0d7e196435c866300d7057420e88b1078a0fa40d6806b00e20cfc04b41d7807a037c02d85430b3e1ae40eb858b0cc60c54158841f17bd0c560b9841f03af0cfc46d405b807a016c4db8885137e05740ea881083a3150c0eb89c281b307445ef405b862a162c2cd86c10d1e1afc2e38659007a03dc06f854307c60dac28383a100b6225444487150e220e2406c814e80b7037c2a18507075609f460083a1007a109c18a858b0b361b0434786bf0cb203dc1a789e50eb2108c31f80af09c60f140d683fb03aa01ac09c805b047e313a1a7c0df062a162c0afc5430a0e0e842cd86b90cc6057420e815e862b162c2cd803d01be278435c86630a8628440ffc41f03af04e40e8c2b102e70a14048816507d103de06f80f702e6097401e83e306d607342cf81ff0d7e1b04482872d10c61cac48385c70d1e1ad445880650ade07440eb83ff15b907fe07b80df02e60f8c12e836b03fe0cfc43341ff8b160b642cd86b70c7a0bd4360868f0d7e171c19f870f10d6108431f81870ade30ec5fc828f01d206b46ab4173807a042e19f886881ef00f406f825d07c60dac47d87270e52218447888f50b3e162c360868f0d6a07440eb88ff0b3e1b04347841d027205cc0c340df807a0d3c1f180df067a03dc101859f0d821a3c35f85c70846138c0e780cd863e033207bc03d067e21ea06fc59f0d821a3c10180930846138c18a886d03aa0fd2049ca111286307c4f0403d895239ac01e407798b22d2c11f8c96807b080c19a8077007a0ef41f182b102720a5c379833f083e081c4624077807a0ef418f83e300ee1bcc19f833d0702220c1a1852480ef0a5c1f1403d877a0f8c05b8297007a0ac41038139083e27a201ec31f07c600f407b8dda807b0f8c1de8297036202dc2cf86b719e60c7c1b5810b07ea0e041c3839f00e20d0c1a98b2b00ee300411b8b2515b62cf459b8b031cde07fc01e809301bd0ef629f813a86f70fbc448430d86f60c32085c6f3077a0cfc19e888310e6161c08543bd836216641fb83bd11110fde3798599030e0ef42a3889887eb0fd419f833d0fc90fd640183410fcd0fce1f7887b067a22421f7c34107dd0ef635b8cf30d7e171c3e78341067e1cec39c83bc87df0cfc4a143bd877a02da1f6c341067e24ea1f5c7f311323c0446743e5898a2c2a1f1c00101520d2c1c6c38d00a2019a170cc1d04be07e4059c2e101650f8648a8da9122d0f7e348806507b70f1c1ed43dd8a16133c1c543db8a8a0e2a059c22f01650f5629f8034828f023404480bb018e051a1e7c0bf098d0f2e1368d9e876b177c45743b390ea21cc2ef8876873b0ae413343979536108453d435b86b6) (ReplayFast.packedGroup 6 0x2cbc6c6838b02a215142cf86bf0166171c2b480cc812f165c049c4af05b607f4309401b877a006a01ec5a30c260af40f48c18803714fc370800705b602a4690859707a9001e01e8007003e025c01e803f007a025c000801b145a00040f78092812f00f4003806f8a7e3832003c01b007a001c0528097000204542a185a306ae037c15885930b6a151461e83a10b3e3a2403740978036001c04b803d0002029406580d90a860dac0bb859f0d721afc35b86c10cde1a542e38cf30d1e03bc07882070f4e14942a382b1051a06e40f6856704fe0d2407683f1048e190c72f80b90efa0f243c140f1949a28fc4e38a370f261e4452385db029d03be05b878914761e2c5198a531486292434d814e81b328f45278a35149629545a08a44814b001c01e803f012f00f42558e6b007a001c0008a2d000e00f400081ef0036024e04b8093067a02dc5f689c68127255c5f6895c800f00f4010800680df28f40378a44800f024c003805b845e01361ee820a800f006c05483a100b6025c026801b01520e8402d8093007a08bc04b85871a8202cc1ee833d000d025e4e1833d12b101365268a3700ca167a00dc03d014a150c706803d014a036400085430b16025c00d85a306ae037c158804c81bf037c142404d81fe151439b401b812e013400d80a501b2162c2a185070b361afc2e386b90cc60e840778091039a159c1f48235123503be2cd86bf0b8e150c14282b1039a15ba04bc58b009a036400080970b361ae433f80ef124a24c448e892b086e04c2077c04d0036036404b8925126224d448e892b168224ba06fc1970e25025e04b80a48197150c253857102de30f402a80cb075a0e6407240d9807a0084052c01b007a029401f40cd867a0332059c6b90cde2e7c0eb806502510296049858b007a006c2cd80a90742307402680b301b212b41d583a9025e00bc22f816b0149036635c866f07c2036459d833d00ca23a206cc6b90cde2e7c03288fe812700f429f8ef2803700f42558e6b007a016c0008a2d007a016c00081ef009a006c06c88ef009a016c01e800103de006c06c8bed16b1006e00d805b012625fc02d801b01260cf44bc880b133626a42c88992812728244f28a1f016e20842c889fe803700f400d805b00022cfc0f7858b0b32013404980df05b21adc31e8cf302de07cc3d98eaf0962063419e833106860bcc2d6876081bf00f400081ef01b302dc5f68902812700f40008b3f03de013447f816f03e61ecc75784b1031a0cf419885d71361006e01e805b000207bc2c585990d7219fc33784ab009a006c04980d9067a07bc25588eb17da267c4be80ef1315036605b810b02062fb407789e88127037c19e8a0913ca27cc07780b6803700f402d801b0001016e29f8b3f0079013602d803d0126013400f803e809b00f4049800100b6013416c858b03de3adc18f83831b120d0c1508599067a007c35b8b2f020218f40f382f30962118451687608127016c026858b007a02a411783a100d6024c2cd833d01b20f743c780078416001c032897312fa108c1624007800e25d41d8851c81b3162c049859b0d7e196402d80a9007a01ac21383a1045e07fc05483ab0752001c17040cd934625e44cd841d058a26c2049c03d00b601ac05483a1009a162c2cc833d0d7e196400f89a312f210741e280711015016e0498c3d01e200f406c80010126150c2c58599167e1ae4331815f019a016c53c8357045618fa066c3a1019a162c2cc86b90cde348c6d48a810b16166435c80f10462024a0afc0f1019a00f406c80930a86162c59f85990d72198c2a1815f00b629fc53c842305c9057e1d085990d721a543378543089a36a42bb823f150e2a3410383130a4d03c601e80d90126150c02680cd167e05942c585990d7219fc33780f102be2a8c54e8a99079233ac54b415f9e0236a442640f1863a2a2206cc03d0042024a066c093012f045401e4093807a024c000803f145a006c0f784ab009a162c2cc833d0d721afc337867f0b8e037c04b80d9007a00040f784ab01e212c476a84150199037e4d48979130e03bc4cd40d9931606f44c24097933206f44cf4093807a01ac05483a10a7e0134779858b0b320cf435c866f0126025c03282ef12e1025e4c38da91335024e489898280d714fc59f404d807a01342568e6b007a024c01f803d000202dc18f86871b120d0c08082190962118451680df1296307c50f404d807a162c02680cf022a166435c866f00d6276c04b89de80d7166435c866f0cc6150c28380d9074201ac094c30b13e50136049803d007e024c01e8001009a28b401e404d800202dc2c580df03de042c2cd86b90cfe19bc25580ef009a040a085c9f317da27da077cb5501de34ea081ca0917da2832026c1ef0956013206fc93b13ca2c744f440d993de27841d38b9e812702a41d0853f0b1600f459f80931c1a27cc4ed89ef00ca166a049c03d089614fc59f80a90742162c2cc86b90cde36a47798a0903ae2814032c6bf0b8e1ae433183de807b019411e803d00ca024c30f89f28127162c01e8065012627942cc83a70d7219bc094845081270194049833f0b16166c35c82030cde150c37088d5012f10dc61e83a10899024e2c58093067e01941018a1102be2792049c06507c60dac44a886b067a080c44a88c111b630f41d0809680cb024c01e806501b2)))) (q (q (ReplayFast.packedGroup 6 0x28542c3859b0d7e171c4f08125020a3b2a125ca110b2623ec76582f10a8a0afc71b89d0845f096c15741b7830606da0d1c4f50dfd066e0d1819a8437130410d8295045e092c14a85ec8497029c260821b0495093e5058a01049e279a0bbc33f0fe1051e19e880c8127208441188150126205c40c8cf10d7219bc2ef41058a8a095a008c3230021024e0bb88151032162420f8cf10d7e061c2e385450ade0ac40828813028e05ec0494147903233c4360868f07ea0cd40a3425797a202da127c94f016d05de40a824f0d7e171c765854502ed093e678881882ef205420f856f020a204c0bb80b7024a0774412417782ee1bb41b5806b103a090e094859e847f01ac013c1ef17da02da00bc027002e30ba11ec19104f508d64178337102908c63f8833f104508be36d8000817b0b6c05e422b901a0cf4411422786aa0e12112c1f103d20d6c0538b0a84070a945e8406f80de27cc4f2859f0d7219bc2ef89fe8307001410e821f18420f44017413d849e0d4c198406f844a28444f2806f0406167c360868f116212c435c866302ba107444a818307ce0f1c09e80050611080e101806f80de089a073c4ad1c1a39ac29f80e6844f12b41128e6b01cd089600381cd895237aa082c2bf0fed011e5758983153e29e40238a3913de0414550858b0b361afc19f85c7118e008454d8125153904164f78aeb1306041401084f2820b164c0238a9f00022bac4c18e6b162202ac082849116c504160238a9f00020d5c2da85451622104c51c858b1a16041454e4047839a011c52e41cd953e2bac4c1883b15360dac17487b50f6e2a740e68aa11a82081c2a386bf013233d42e382a6839b2bac4c187b902f60d64161859513de0cfc46382db0f8207341484221894e39a210cc2bb057223ca105c33d120107fe1c38227070507f62098b0a82eb0d8475e402d863e00b20a8c58d0a8e2b8a07cc4b70daa046a02bc4810995014e01f801980323942015c0530441006600c861309261b5a00cc3510c2620ec2d08e7304ae096400c8b3f1c1a063c0c58385059e2cbc74e80f90056015c003402b8b4200ac02bc22100ae0f7423f8024805702a46c6815f08fe05446248b6d17d60bac0ac8ce710ae2c2442e40198c2620ec1a881fd02ea006416d8b9519de00ac14541fd85fe16f20f5c7031115079e1e38545071602da0f2cd410d721a5433f84b5079211847688e5b068615dc0b089ad066106de01081b683af165c17c831083a3087c10e802e839b0e945d741a38346201415f82b51015068e15c82b5106901ee03d8c5b034506fe06a8dce83631be41e941af978a2c7c0aa8bfa834f2f5c57883bb17a9068e20784fa83371ffc3fa82bb0ff102ce12880b2805b00b41c141978a860874283419389ee09320c6cea51b55061615f82b5128d05e64408123101905ce37c83d882d71de45094165974629820b1ca71066e28720afca8f037e2b3a0a7c2db06c239220a3cc05103a09d440a40118b2a004209cc08d01120a02098c307024e2012097c35716661f0458882ad0b6904a6360868f0d7e171c35c86631c86053a08fcd410d6e33cc2c381199cde2f64103410b8a8a2f4207bc0f7067e1ef407b4103803a058a00dc01b12dd03fe49f8341111903f61ab820481e3104c0f240ef8176068a073c03f0405037e1ac81ae81b335740bd859506b20b6c30983750173145c1574093863e0f0a033c27702e20cc201ec541002a019c2b88089007a078413b40778b1628fa028ce0d06a20f2c739403d84a600141988bd1081a07aa01ac5410275006e19e833f1105001e003801b007a30f40a3803509ee0ea41358597064605e417c4035807a30f42a18d210742001c2cb801b05b639d47048365086601440338283050a0ac407e807701260b6c2cb80348127167c35c866f04920b4203bc4330b2e0b6c7048051074201dc08f819b1c4a058404940778b3e1ae433782d0807b001c2cb801b007a0c8c008c361002100f6003803d00360c8c03b859700220d0c3838b43121d01de2cb8c1d01520be416e817880973acc21f8bcf02320be201ec03d00360c8c0258193000d012e29f80a9044a11fc21382cd0646012c65f8077039900f600d80b9007a001a065c0c31762069a01ec03d0e0e2ba44878785072a081c29283a7163a0db44af40b9800e006c05483a1007b167c35c866f007a10cc36b403d889a2ba200dc0070196006c01e80b905920b0c2ca861302ce0a24055401b807a006c00f80b8803700f4003801b019602e42a18507019e0e8415882db0c2621540b08e750866024e2cf86b90cde19fc226809302720e5c20f820714fd024e5518a7d19f22a6201ec0cb000e02e42a182c9187a38bc141808d012600f40bd8d5d04e60a4a049c5430506023461e84f701b100f605c8543187a032c1d080070b2e006c69082db0b0610cc01e80930b4500f61a882db05621b8401e80bd06fa088c2cf86b90d7e19bc311844d01be039c19f83eb040e2322073c10b016d037e492884300e2090a065c0070172150c13f8285187a3aec02880cb01b30ea412882de819b12a419240cb86020eb205cc00700360bb2059c2dd01cd02965728bce812f0d441c2401b8152006c1d48c1d000e0eac29f828b08ae168a00dc01b004206dc00dc53f0b46001c054801b074214fc04b84a706a2184c0c583850562) (q (ReplayFast.packedGroup 6 0x144c111859703660b6c10b8b691d5a35ac6cc800b034e029408b8109011e066a052c59f0d7e188c1208394811f05640d18268810b3ab404240878b2e06cc594408596d236640058200810700042ca829d06c20b6c5578d49017a33bc28b4081824e0c1a03cc68b0d4a137c0e7856b05621c4a015c06b1b3e07bc25581fb15ea00aa029c07900a6036201dc92d1592167c3e4808105d2162c01d8a0d067a0cdc19f899f11b2150c59f8ac7151a2af4213863f025205742588071039e366418f82148103291c496885100e2165c564859f0d7e188c01d8217048a09041118ac7057e29ac1a882ae8077001c564403382b206b40bf803300760ce46d84079853a05ec1ac8d5d058639cc00c800d019a01e203fc8e111be151c471404f83e62d7c23e80a4807300e4049833d067e203400f87f0807308ac42282310072215c027885b022a1ac442740398456150c01c8092809f024c0bb80930042051a01cc33f167e1fc201ac081067200e401a86b90b3616243a2807f0106053c01c80350d72013c040407f80fe00e401a86b919da35043c9407f807200d435c8083045233b40ea404f9a82013a01ac085032a01fc33f808301020dac01a8259011e08843b182430ec900d601a808280e706dc039407f810a095404083370cfe020c03f81830275020e04181410101020e0418081010e0984027408782560202041c24b0d7200e4040836b00020774557803901020dac00082db1cea10cc33f8083010e077c2588495091a05a20efc03901020dac36c800083bb00e4040836b06c200020cac337010102160408339066e1cea040c0390b3e021435c86630ee6077c2a1808701020cfc38f8b3f0f56391c3e8413b8106021c135408584761ae433180851c9e1d62042c1dd0276097435c8085032a198c043808103da2cfc01082630f9907b62a286bf0b8e0cfc2b3841f0e31077609d825d0d7202140ca825703ba2cfc0f641dd8d72198c043808103ba38fc12d41ed867e07b212dcbd10f5107b65e8871c83bb2f443e640858d2a021c0428e5f0a5607b42bb854503ba1dec2a1867f0106021c24587cb067e3bcc392413b8d7204ec01c8007042e1a540f68545010a021c72f825b03ba1d4212dc69503da198c3178087010202141338565067a0f9c3ac413b84b6065413b87470e82021c04186b90cfe38d43a186631c8604ec3a442778d72198c3a08e430dc21d2212dc33d0d721ca4317803904b609ce10b800684d71d7c71a876484c738fc3d4425b810202141ce423b8eaa098c12d823a84c300e4043808509ca350212dc25b0f3e00e4043808504c21ae434a826b0f46397c3ce8bdd0686042c67a426b84c21ae433f825b00fe020c04382db1322092412887991c6a1e540c98e7484c300e42cd85890f2d096e3aa826300720004010833f0e2d095600380388497167c01c423b8e2e0cfc3aa40398eea00e419b87a083ab1cf419e875282d30cdc3b24143888a08ea095c3370ee5013e19b877a807300e4125872080731dd401c84ab1cd6096a01cc70b0faa013c3e38775028604ac3dd803903aa38343904039809e1f543e3808700721f0a095c1270ce1013e02787d90faa05a43ee87e104aa1eba027c77504961c8403f82d702de0cf43a78253007a3984095804f04bd096e19e874e84ab021c04080850cc238fa0b4c357021a092c390816f16be2f8472c8169066216d400680ef0a662f0a125c33f0ee9090e67583c7000903262b38af709b5023e19d8714811b023404780c7019214e205ac58f016906be1af81ae847700bc12f83ae81eb381407a41fd9b5e0e1a0bcc179129107060e081fc82230dd4163811108c908b61d38f00840f10e43ae41a98b2e08ea07fc0ff067a06a20f2c261065905565fb8b1b02aa2f020f1c33d013103b66a086bf0d6e171c67980ed16a20e4441c40ed8726079404981e301da19fc1168613040e05844268dab1091081e42a837681db147c6a086b719e61afc2e3858700021bc437a882d06d6151c10387a7097216ac2b380ed051a12ec71441e585d20794116c5470fa507960f2884d048608b425b8848845b147c6a086b719e6161c2d48d430a8a0d0c598822d02de15fc1cd830f0661090e1bb809283cb12d46a086b719e61e9c0f2883c83c7161c3054199867e1fb2082c093020a0cfc19e87e3019e1fd2082c7fd0ff6039c40086e701260cfc19b824281cf04140cc80e705f9066647f819911fe24cc492833f10d6078c483859f0d7219fc42a8613003224ac0b0893116aa24720f1c925126624a42c5859d0d7219bc2ef891c8373162c21d41b7983a06da0d9c0190e1903c60378a1c81df07bc07840cd817e03ba02cc01900b101460f7885506a239cc00c80511b3e2c9c12a8079079a0334167410591fe0cf419f88ed019e21aa058c0b11c1902665088099016e284c07e82290209026612582e904b20dac3b387690b2e23ec5098e730c26091c0d984851aba28542a3820719ea02646a082c1056606e435c86bf06921a542e386431cbe078c2b341b38496096407e82db0c26284c2cb876b025e05bc50a8a050a8e06cc04c424b93c2284c4df8ced0d7e171c092824b1429096650889e113a2284c2cf88fb0d7e0afc2e382f081fb284c07e8a150b0e250c50888fb05722f7c20f89e081fb096407e878c84b300fc1bd41059422) (ReplayFast.packedGroup 6 0x161c2cd86b719e612e4360868f0c7a1afc2e386b90c72108c35486b317be18fc271854d0b4e12dc0dc810702a60282065c06d00ea009c035833d00d3032407e88f9128201a4504402780da01d406580cd007e0324009803b004e01d2066ca09019701b457380cb00db150c03a8b3f0192004c01d80d11a821afc2e380cd01d22a14543806d0a5d03a60648013007603446a086bf0b8e03340748125156d03a60648013007603446a086bf0b8e03342108b51154e1cba068c02100e9033603a80210192282403a8007042e150c009803b0b0e2afc59f8ab9003e2a64183812701d9023e2c38d410d6e33cc25c86c10d1e108c3e9863f17be138c2a684bb01d2023a065c0c9002600ec03a803f0632051c5f68ade8193267403a8021158a2b040648a8b0a862cfc55d84210a5e1a8c6798391155103264ce854300ea1a5c59f8abb158a00ec1ab802d0b260e142da8b1105621514258838e817b151429b407580ea0cfc19d89cf01ee282450580130076161c2cd86bf0b8e02f405b8bd10a8a3b2c4ef40bd80ea0cfc19d89cf1416004c01d8a09001606f203ac8d700ea228407b858b11aa02f44698bd10a8a061c45d40bd80ea235444785e7002600ec450858b0b361afc2e38125117501d600588d680b702a429f8c1d002e0eac229828a804b109c661401b8332024a008c01b002600442ab8bd1069500460088013004a02f200dc01b017a032460e80071a9a2da402d84a702de083403a802e80b7006c02d80bc8193008405e401b81922644124814f155e164c195801b000d03260088013004b00940da40118022032406584ab1cd202f2065c0cb017a01ac06440cb8436167c35c866f0cfe0d8436d8aaf0962058406580cd01a2121c69e8437152d03461b08aaf0db612c410d859f0d7219bc33f816101962654066c5930b6a15140b0859f0d7e171c35c867f0436004c19c8569021e121c36940cb819626044c685df12e5032e43884868193004c1a580c90023004c00840c9845202f6009800081731c4c016c357144e00b410d81ef03e2164c58885b501a20702059c2db017100b63198357005a16540bd850d055d00b61ab802d01de1cda016c357091e00b2042c89b1929004e02980a50b260d5c0428b1104720a641e78385038e0cc4009800680a7164c0558053063d029e58985b6814b029c1ad83570c66289c06683e4812b13240b886de810b0d5c513810d0b2602142da831f05b6145c15b40858b260252041cb671836055c623406580ca1bf40128a6080df389c052406594c2018e0008ae900b3008427040178752141a005c017067a002a00dcd4d16d21122005c59705b6160c00d800b1852012e02581928017165c01583230015006e2cb80250056005c16d85830866167c35c866f003625843e288048017002c042402b805606ca025c21d01650096012804a8083184c2d1811d183207a413240258b2e045416d8007043a38242a185830082184c23d8d99023a06ac01280651816018a020c017000e165c08a82db1c12150c2c1859f0d7219bc02085131b32019402682fb00b20cbc08e816700c5019623b81da8083165c15b8017000e36cc2cb811518520b6c10e80410b06167c35c866f019635e402c82af0b2e0b6c0fc8e090b060ca40328477084e2d6a032c4ab034219b40894059866e0cfc0a283b509c1012e2cb82db1852010408a8007043a07e40b98e090a86160c7398333038a047467781ab009606fc11e8280809b045c7088108809721f416d832d132239cc61485971be60b2c28e80f51b320bec08b404184a607840028499036100ae16d801906a208ba00dc337002f01bc00b8007039a0264211859f0d821a3c26d80170132006c1bf847d0095006e2cf86bf0b8e006c0bd854500de159c0158423013100ae2cf86bf0b8e05ec2a2806f0ad20ac41ac80170952086c7358d9f00b1006e0378597003600ac04c401b817a165c0948083019e24ec49c815b11c9005e037801b002e02642cb802b8b3e1b0434786bf0b8e0d8421180c88037167c00b80990d7219bc095806f0d821a3c35b8cf30d7e171c35c866f0056277400d8b51016d00ae6ce84dd096e09d41b789db00820604738401b93d627741d38064802f165c2cf86bf0b8e1ae4337801700360d0c03780070a0600ac107804d01fe0bec005402b805601ba07fc1a919ee151448186d1129500ae05b85250255006e00b8007009a03fc00d802b0f0903fe026800701fe140c37040ff80de167c35b8cf30d7219fc0a3813b01fe08fc511414780de1e1c11f80f6809b01bc00b859f0d6e33cc35c867f0cde0134095814713ba04ec4ef41478b3e1ae43378017009a04ac03786b719e619fc0a389eb1ac227e20a3c13b0bbe27b209dc4bd15da05440f38ce88257280c4fb85df13d101362518e6a802f01bc2cf86bf0b8e01341b087370a8a15a415886d9096202dc10d86b90cfe001c0958083070a005c11240838436020a095c0cf1b3e2ba43c3836904250136053821b0b2e01341024129840a029c10d804d8aae0e2c02683050361045610f8006817b0ce410c80bd0b3616244e640bd8b2a1afc2e381750ad1018616d8344806b00d403040a1806a0282052c0350bd1023e01a8d56810f2e7401c40858b2e0b6c0e4400b8b2e06cc16d8513010e0b34047800b0109023e00380868017))) (q (ReplayFast.packedGroup 6 0x13f427c8d4b182a2bf2085c10f021607bc19a833d0255043e1bc8d49063d042e0f7810e814b01a4091806480df33042418c268037029400d406d821601b4259806e821f009c08c410589021352081c48107ad004e0b8801281b70f4400940c982de004a05bc445002502b62538012814b129400940958946004a048c01915f501e60e5814a80bf30b4101404f972a04ba012c543004a013c04c4025804e03c42c980250a8a38dc07681030012135c210805f01fa042438d80ac80bf01e4337805e80f3009c07885931c6e043c35282f0804b150c07880250d2a1a9402786b30131013e0138b3f014a0422012c0270a86009404c8b3f014a0322012c0270b2603b408180f1020a1084012802d06ae2c4438980a709620a1c03c80950cfe04a2012c02701e203b421084d70a86040c004810f0ad61a94331866f0212013c00983c919f61e9471f8247074202444c8828106360094213850b0546036c08b404f81da013c02fc0fd0bbe02ba013c06901da03c40818027023602dc00580af01fa017c2ef411b8206002407880ed0a86163c07e811b0dc21a24009411b81fa026425b85dc820715041298021021208a403480bd003202dc2c781b7002600141e381030d9e16a425e80fc8207040c1148068820719fc0db80130c4a03f2024c11b01f900f62a08253002a078401e8049020609f2064c05906760322098c131014104de09b80e880eb0cdc03a413b867e019209bc33701d902b6009804f887e013a004c009028202b2000c001041504ce000863a800f0004003413180022b82095c00102f1021e000808680ff000403f4039800200e2094c001049d049e0008162824b00040b2411f800205aa08cc00103d50456000815e822700040a4410f80020b52086c0011651042e0008a68821300042f64107800204ca082c0010eed03fe000872281fb000450040f7800229b207ac00114e103be000897a81db00044f340e98002295a072c0011185034600088dc819b000447040cb80022202064c00113ad02de00089c4815f00044fa40ad800229ba050c0011311024e00089ae811f00044d24081800225b203bc001136501d60008a7480df000455a406d80022b4a034c0011441019e000895a80cb000447140638002247a02ec00112910166000889680ab0004480404780022342014c0011151004600088cc8013000454980090026017403180cf1596016456b85cb002200e456a8421040e2aca008c001016e183c0008a510072184c0b0805d019e2b2c000800900262b541b5805915ae1f5c5598011031a2ce40ec81d30a96153403740098002017402c87db0a861b84031816f10aa00a409e8055032e30f411b8047043e11140fa8b5f001203ec1cd857f0a390156253816f041201540a180e480c7000415488de80bb00043984059800202dc307800100b202dc06787be80b3000402c8013016e2b2c01f8a93003e2a942c9833714de2c4425886bc80b3000410d803f094e05bc05b8ef30d3e00b40c4819e809b00044d789ab0a8e26ca013c0011442009c07840258002057c012404b887e004a024c2c900ce0a1a023c4a70052127c0e8403b9de6004a00dc49b0025004656b89671565002e61482db009639d2000c00b0001001e500812311a10006026800700da00ec18f801b008e01246cc80010a061414008847f1d2204240fb8513168d004619f8011167e1fbc3f9859f0b0e1ae4331866f023e01643f5404d800e01b401d831f0036011c024833f1b322d2c281850508fe2d1459f83a70fd501266cc807108f62d2a023c00700760c7c03680f10126167c03885030d7e188c026401b800e00ec18f806d00d21afc311801b01e2024c03885030099006e036803b00d21afc31180071b320c7c0008217003601c41228b4b0562140c23f8d89026a2bc402680488037004442188471052028419e801b008e033c403403b800201b4003803b01ce004410b859f0d7218e402e80630b0e0414040891480c728dc53f86ab1081017610b859f0d7218e435f85c70cde198c008805d020a018c48486ab124d018e76585450b0e049402c8bd1124501762cf86b70c7a1afc2e386b90cde198c31c805d0b0e049402c833d130a25442c3836b05b21aa417a893d011e01ac0234059883e0e9c6b085df00b2375c057405d8b3e1ae43378011067a262c116880e807701b400080f10b3e1adc6798011063e23c448188f70b1600ec08c80b68077167c35f85c70d72198c01d854507160f1c47a8059874e04da01dcecb11e900060368011000e085c000803b0b3e016435b810519e60174478890311e6042c342405d8b3e1ae4031812700ba0c1a02cc059000e00ec000853f00da0c842cf86bf0c46171c026807117a215147658234809b366410b8b4b048a11fc282804d1c22142c5a48565169d0166003803b00da0044000821701e22d84032808100b1019619b88348077243c03680110b3e1afc3118007042e01d4032803b00ee0cf40498395043225a203bc131127101d62cf86bf000e085c31180ad066e0e540388185048901b60038d99000e0734003831f084e11f428285c280d300446a080770b3500ee2c3858b145d009e2a380b68027009c064801300160002013c0750042004c33c8339106e004e03a802700d601b40648013007601a40658997133600644a982730143) (q (ReplayFast.packedGroup 6 0x419a8005023200040f7831f0d0e36240628b2f0202041476a40058b2e00aa000c007004e00040028bd10a8a004419f8016800b001c0028026800f000408c400580220cfc00d400380060064002805d00aa0ae405780fd01da0bc41d38e650d49001601280038006011408940038016003c0168003008a0cfc014800701a203fc00c801b00ca094c2a080bd00120b245e882a506aa0014198828302c2004c10b867d0c6e1aa2004c02d0032001c00d8541008a019412980bd001e000c014858f0cbe00540028217068604b2003c00b003a003c0168019000e011419f80ff00ca00a416c80e50a86014400f80090d12011a00fc5430032003c129803d017a085c173841f00450076007800300590066007801181e20cfc19e80430199003e01081088017002c029810c801700cc001834480030004007803e80070974021861306a200642cb800b000600745888e3706ea02ca001c25d0086036461480110032184c0178c1101a6040c0058597026a044c1a88e7305b6070c18b8baf006a000c13681a5003e00e41288c3d0a2605340eb8c0b006e00c40d7803b00e22bcc5808af90536038201dc0e7083e018a01ac61304ba010c06c8c29002200bc00f8096805f184c08e86d6803b00cc73981fb04de09c4128800f0c2630a42cb8113026a087c36b84850082047423c8bf1005e01b405b401b801e01fc00bc04900c9004600880951cd500460128033007600f400e8009022a30f41d082db004a003c00b801b0a5e0cfc35286a70d461ab4068802901ca0044331866f0cae33cc347879b016a0fa42268c3b09760d1c06e80350781005e2a1801709ee097a01dc025001e006c012803b00e600240078547067e01260688047084603e201dc025003b003c09d400584a62f44002840d06621504046803b00be004c051801d042100ee129832d05c60cc400280bf0136304406d825e8067003c084402d808a046200fc1bb1821006e19f80cc800314fc01980010066006c019801f067a03b200fc04b003e2cfc01d8e0d005a10dc019804d0d4a1a8c33f8cf3067a01a404c8ed107b60122026c03305722cfc0b681e28097003c5e34045867a00ce00780330087010c035800f0122010c0f7845d0086003c077809100ce024c1a1835700ee01342c780451b120ac420f80e2808b003c0254043801e023c021841d01dd010e00780ef001e007c03b80450086028404784b5074e17ca022c00f007e14fc01d4043801e02c2019c081066e0172016c00f0261007e007810d0b2602ac00f831e8043003c086401f801e0244086400f80420094007802d00b2033c00f8075004a01e40048125079201b4093832706d100b602c80cf001e015c00f8e6b005a033c2138115063e11fc65f402d819e150c3098191031e062c132803917660b2461e807d084e045423f8b6d18922ed46738beb00e200ca007c543005a168c0568593001e2c42016c059001e1b6c18d8059001e00b402180c301a60aac76b40438086150c022804f050901162a18059001e010c0228021020600b459f809d085a2c2c0b3811500de32ea027c54300b200840818b3f004a002474e8137066e0f2407a823301ed011659f80c117ce0d8c13f81e5054615fc2dd404380b2150c59f80210012009402180d517ce21f40818044808701640078543167e009401080090086030c08186db008b0c6c19b80e901ee0f2407a8421084e32ea021c21d00b2003c0168543004a2cfc02182db0cd22ccc155404385a60c6c0998237084e04546bc8084805b150c04580bb018e04e436f82d2801f150c007802d074212c459f80250042002400f80790792049c0928e070d06047c3338690805b164c030804e801f00840078357017200b42c98a27014e0a1c0228c3c801f00840218543167e002403d800f0792030c2078405187a35e408a8b6b19a60eec66d400f8042002403d83c9032e010c2a18b3f00b6022404f809d085a045466983a7024a0934007405b80f600840218543167e0c8c02d407b804a01e619b80e880b7109c14f4059815a39aa028c0950b4501161aa81c7044e07ec198401b867a03c2006c00d0c26032408c400d820e006c00680ca803702540f780c90036067a003c045000e044a00dc1ef09560c7c00d4045824207bc255819d17560e8c0228039173a033c025c091063d010e2058102801b0cf402c40078242001c00683350231006e1c385a301e609e40ff400d89522eac0f78045033a0e8c04340078952010c0f881ef06f207a408580071bce00340888330800f03ac09080430216006c2a2803903de001c028401b8952012c00d8466800f001c05286151671014601c854500b60144025405b807204842a284a908ce014400dc4a9003610342d1852d0f61014600380a5010610e459c867b027e05f401440438952010c27d81210072043c18f8d971aba01e402884531c06141402d85970aa60dc428e82f71ce901466ae84a909f60484645857d0b02012c62d807b00a2020e00384bd014901ee041807b161a054c591407b82420eec0ac815480f3035c18f404380862e6418180788087048401c810f09d212a46098c8b0afa160403d80a9035e037c0aa83bf0085037e0ac8153160a0ee458340a98242304c6458581095215f403d84431bba366418f8ddb015207f4060851d01be03ea087c4a908d2) (ReplayFast.packedGroup 0 0x1e002c0018001095239ac000800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23717 : (runProg 6 (evenMask 217) (s23717,get4 s23717 0) p23717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h100 h102 h107 h114 h115 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u120 := (R u116 (R u115 (R u114 Z2693 114) 115) 116)
  have u124 := (R u116 (R u115 (R u114 Z2694 114) 115) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u113 := (R u121 (R u115 (R u114 Z2535 114) 115) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),Z7220,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5717 u102 102) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2295,(R Z7623 u44 44),Z2295,Z2295⟩,Z3737⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,Z6747,Z1375,Z1375⟩,(R u116 (R u114 Z2598 114) 116),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u30 Z664 30),Z5269,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6890,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2963 121),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4796 u76 76) u90 90) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5417 u90 90) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2044,Z7284,Z2044,Z2044⟩,Z3506⟩,⟨⟨Z294,Z4958,Z294,Z294⟩,⟨(R u71 Z1163 71),Z5773,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2346 u125 125),Z7713,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3825⟩,⟨⟨Z440,(R (R Z5147 u84 84) u102 102),Z440,Z440⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z6789 u44 44),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,Z2731,(R Z4115 u124 124)⟩,⟨⟨(R Z703 u94 94),Z5294,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,Z6975,Z1712,Z1712⟩,(R u126 Z3207 126),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4858 u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5474 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z7465,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3609⟩,⟨⟨(R u71 Z321 71),(R (R Z5009 u102 102) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1201,(R Z5833 u124 124),Z1201,Z1201⟩,⟨Z2430,(R Z7760 u28 28),Z2430,Z2430⟩,Z3863⟩,⟨⟨Z514,(R Z5200 u90 90),Z514,Z514⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6834,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2807 126),(R Z4211 u102 102)⟩,⟨⟨(R u71 Z740 71),(R Z5323 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7074,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z3321,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5615 u124 124),Z1079,Z1079⟩,⟨Z2180,Z7547,Z2180,Z2180⟩,Z3671⟩,⟨⟨(R u7 Z338 7),(R (R Z5054 u120 120) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6726,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7824,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,(R Z3939 u107 107)⟩,⟨⟨Z599,Z5237,Z599,Z599⟩,⟨(R u93 Z1592 93),Z6863,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u115 Z2869 115),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z782,(R (R Z5366 u90 90) u102 102),Z782,Z782⟩,⟨Z1931,Z7147,Z1931,Z1931⟩,Z3382,(R Z4731 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4777 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R (R Z5394 u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z7250 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3449⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4941 u90 90) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5729 u102 102) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7636,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3758⟩,⟨⟨(R u1 Z392 1),(R Z5101 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,Z6759,Z1384,Z1384⟩,(R u116 (R u115 Z2644 115) 116),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z680,(R Z5275 u124 124),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6894,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3021 57),Z4353⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4803 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,Z5435,Z938,Z938⟩,⟨(R (R Z2078 u100 100) u102 102),Z7378,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3521⟩,⟨⟨(R u7 Z305 7),(R Z4964 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5794 u107 107) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2386 126),(R Z7734 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3829⟩,⟨⟨Z459,(R (R (R Z5162 u84 84) u107 107) u120 120),Z459,Z459⟩,⟨(R u93 Z1487 93),Z6801,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5307 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1746 114),(R Z6996 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R Z3232 u61 61) u64 64),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u29 29),Z5490,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),(R Z7479 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3616⟩,⟨⟨(R u71 Z326 71),Z5017,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5837 u124 124),Z1222,Z1222⟩,⟨Z2443,Z7773,Z2443,Z2443⟩,Z3875⟩,⟨⟨(R Z540 u76 76),(R (R Z5206 u90 90) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u29 29),(R Z6843 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2828,Z4227⟩,⟨⟨(R u71 Z748 71),(R (R Z5341 u90 90) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z7088,Z1879,Z1879⟩,Z3337,Z4645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5630 u124 124),Z1103,Z1103⟩,⟨(R Z2188 u122 122),(R Z7578 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3677⟩,⟨⟨(R u7 Z342 7),(R Z5066 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6733,Z1341,Z1341⟩,Z2485,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z629,Z5243,Z629,Z629⟩,⟨Z1604,Z6868,Z1604,Z1604⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4287 u90 90)⟩,⟨⟨Z794,(R (R Z5372 u90 90) u102 102),Z794,Z794⟩,⟨(R (R Z1950 u46 46) u54 54),Z7155,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3388,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4784 u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5400 u90 90) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z7265,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3472⟩,⟨⟨Z247,(R Z4945 u90 90),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5737 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2325,(R Z7689 u28 28),Z2325,Z2325⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R Z5124 u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z6771,Z1390,Z1390⟩,(R u116 (R u115 Z2648 115) 116),(R Z4057 u90 90)⟩,⟨⟨Z687,(R Z5281 u107 107),Z687,Z687⟩,⟨(R u1 Z1675 1),Z6898,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3034 57),Z4365⟩⟩,⟨⟨⟨Z35,(R Z4831 u76 76),Z35,Z35⟩,⟨(R Z943 u51 51),(R Z5457 u102 102),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z7437,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z3545⟩,⟨⟨(R u7 Z312 7),Z4983,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,(R Z5801 u107 107),Z1182,Z1182⟩,⟨Z2401,(R (R Z7744 u28 28) u44 44),Z2401,Z2401⟩,Z3835⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5187 u84 84) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6811,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2755,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5311 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1767 36),Z7017,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z3257,(R Z4550 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4882 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R Z5504 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7512 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3647⟩,⟨⟨(R u71 Z330 71),(R (R Z5027 u107 107) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R Z5851 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2451,Z7800,Z2451,Z2451⟩,Z3883⟩,⟨⟨(R Z545 u107 107),Z5212,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1580 93),Z6849,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2848 u51 51),Z4251⟩,⟨⟨Z762,(R Z5345 u90 90),Z762,Z762⟩,⟨Z1914,Z7102,Z1914,Z1914⟩,Z3352,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4924,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1109,(R (R Z5650 u120 120) u124 124),Z1109,Z1109⟩,⟨Z2209,(R (R Z7593 u28 28) u44 44),Z2209,Z2209⟩,Z3710⟩,⟨⟨(R u71 Z362 71),(R (R Z5073 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),(R Z6738 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2493,(R Z3989 u76 76)⟩,⟨⟨(R u93 Z641 93),(R Z5258 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1614,Z6877,Z1614,Z1614⟩,(R u57 Z2939 57),(R Z4300 u90 90)⟩,⟨⟨Z804,(R Z5378 u90 90),Z804,Z804⟩,⟨(R u7 Z1986 7),(R Z7167 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R (R Z5413 u90 90) u124 124),Z885,Z885⟩,⟨(R u36 Z2035 36),(R Z7274 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3500⟩,⟨⟨Z270,(R Z4951 u90 90),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5765 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,Z7698,Z2339,Z2339⟩,Z3806⟩,⟨⟨(R u65 Z428 65),(R (R Z5141 u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6783 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u115 Z2658 115),(R Z4079 u102 102)⟩,⟨⟨Z696,Z5288,Z696,Z696⟩,⟨(R u65 Z1694 65),Z6920,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4439⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z5466,Z971,Z971⟩,⟨(R u57 Z2095 57),(R (R Z7449 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564⟩,⟨⟨(R u7 Z317 7),(R Z5002 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,(R Z5820 u120 120),Z1195,Z1195⟩,⟨Z2409,(R Z7751 u28 28),Z2409,Z2409⟩,Z3859⟩,⟨⟨(R Z491 u90 90),(R Z5195 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6821,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R Z2769 u125 125),(R Z4189 u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5317 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1819 36),Z7046,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z3261 u125 125) u128 128),Z4564⟩⟩,⟨⟨⟨Z88,(R Z4888 u76 76),Z88,Z88⟩,⟨(R u93 Z1067 93),(R Z5608 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2171,(R (R Z7527 u28 28) u44 44),Z2171,Z2171⟩,Z3656⟩,⟨⟨Z334,Z5035,Z334,Z334⟩,⟨(R u57 Z1239 57),Z6713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2463,(R Z7812 u44 44),Z2463,Z2463⟩,Z3899⟩,⟨⟨Z557,(R Z5219 u120 120),Z557,Z557⟩,⟨Z1586,Z6857,Z1586,Z1586⟩,(R u115 Z2863 115),(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z776,(R Z5351 u90 90),Z776,Z776⟩,⟨(R Z1922 u102 102),(R Z7132 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3372,(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4929,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1118,(R Z5710 u102 102),Z1118,Z1118⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z7609,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3719⟩,⟨⟨(R u71 Z366 71),(R (R Z5080 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z6742,Z1370,Z1370⟩,(R Z2503 u128 128),(R Z3998 u76 76)⟩,⟨⟨Z653,(R (R Z5265 u102 102) u120 120),Z653,Z653⟩,⟨Z1638,Z6886,Z1638,Z1638⟩,(R u57 Z2947 57),(R Z4310 u90 90)⟩,⟨⟨Z808,(R (R Z5382 u90 90) u107 107),Z808,Z808⟩,⟨(R u7 Z1993 7),Z7195,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428,(R (R Z4755 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4768 u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R Z5389 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),(R Z7238 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3445⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4936,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5724 u102 102) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,Z7624,Z2310,Z2310⟩,Z3738⟩,⟨⟨Z386,(R (R Z5087 u84 84) u90 90),Z386,Z386⟩,⟨Z1377,(R Z6754 u28 28),Z1377,Z1377⟩,(R u116 (R u114 Z2599 114) 116),(R Z4018 u76 76)⟩,⟨⟨(R u30 Z666 30),Z5270,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6891 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4337⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5432 u102 102),Z917,Z917⟩,⟨(R u36 Z2047 36),(R Z7289 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3512⟩,⟨⟨(R Z295 u102 102),Z4959,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5783 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2377 126),(R Z7714 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3826⟩,⟨⟨Z452,(R Z5153 u84 84),Z452,Z452⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6790,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,Z2735,(R Z4116 u124 124)⟩,⟨⟨(R Z704 u94 94),(R Z5295 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1713 36),Z6985,(R u36 Z1713 36),(R u36 Z1713 36)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4467⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4865 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5484,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z7469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3610⟩,⟨⟨(R u71 Z322 71),(R (R Z5010 u102 102) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,Z5834,Z1203,Z1203⟩,⟨Z2435,(R Z7762 u28 28),Z2435,Z2435⟩,Z3864⟩,⟨⟨Z515,(R Z5201 u90 90),Z515,Z515⟩,⟨Z1553,(R Z6835 u44 44),Z1553,Z1553⟩,(R u126 (R u114 Z2816 114) 126),Z4215⟩,⟨⟨(R u71 Z742 71),(R (R Z5324 u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z7075,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z3326,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5617 u107 107),Z1082,Z1082⟩,⟨(R Z2183 u122 122),(R Z7548 u44 44),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3672⟩,⟨⟨(R u7 Z339 7),(R Z5056 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6727 u44 44),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7827 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3947⟩,⟨⟨(R Z620 u29 29),(R Z5238 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1594 93),Z6864,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2875 u120 120),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z783,(R (R Z5369 u90 90) u102 102),Z783,Z783⟩,⟨Z1937,(R Z7148 u44 44),Z1937,Z1937⟩,Z3384,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4781 u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5395 u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z7252 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5730 u102 102) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7660,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3759⟩,⟨⟨(R u1 Z395 1),(R Z5117 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1387,(R Z6760 u44 44),Z1387,Z1387⟩,(R u116 (R u115 Z2645 115) 116),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z682,Z5276,Z682,Z682⟩,⟨(R u1 Z1666 1),Z6895,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3022 57),Z4355⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4806 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u51 51),Z5439,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7404,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3524⟩,⟨⟨(R u7 Z306 7),(R Z4980 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5798 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R Z7741 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3830⟩,⟨⟨Z461,(R (R Z5169 u84 84) u120 120),Z461,Z461⟩,⟨(R u93 Z1490 93),(R Z6802 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2744 u54 54) u61 61),(R Z4129 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5308 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1758 114),Z7002,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4543 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4876 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5491 u120 120),Z1046,Z1046⟩,⟨Z2136,(R Z7491 u28 28),Z2136,Z2136⟩,Z3627⟩,⟨⟨(R u71 Z327 71),(R Z5018 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5848 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2448 u107 107),Z7777,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3880⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5207 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1577 u29 29),(R (R Z6844 u28 28) u44 44),(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2833,Z4239⟩,⟨⟨(R u71 Z749 71),(R Z5342 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1883,Z7090,Z1883,Z1883⟩,Z3339,Z4647⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4918 u84 84) u120 120),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1105,Z5631,Z1105,Z1105⟩,⟨Z2200,Z7581,Z2200,Z2200⟩,Z3696⟩,⟨⟨(R u7 Z343 7),(R Z5069 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,Z6734,Z1355,Z1355⟩,Z2487,(R Z3982 u76 76)⟩,⟨⟨(R u93 Z631 93),(R Z5244 u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,(R (R Z2902 u54 54) u64 64),(R Z4288 u90 90)⟩,⟨⟨Z798,(R (R Z5373 u90 90) u107 107),Z798,Z798⟩,⟨Z1977,(R Z7163 u44 44),Z1977,Z1977⟩,Z3390,(R (R Z4740 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4786 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5401 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),Z7267,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3489⟩,⟨⟨Z267,(R Z4948 u90 90),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2328,(R Z7690 u28 28),Z2328,Z2328⟩,Z3801⟩,⟨⟨(R u65 Z422 65),(R (R Z5125 u84 84) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z6772,Z1391,Z1391⟩,(R u116 (R u115 Z2649 115) 116),(R Z4058 u90 90)⟩,⟨⟨Z689,(R (R Z5282 u107 107) u120 120),Z689,Z689⟩,⟨Z1680,Z6900,Z1680,Z1680⟩,(R u121 (R u115 Z3055 115) 121),Z4367⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4834 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u115 Z956 115),(R Z5460 u102 102),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z2083,(R Z7445 u28 28),Z2083,Z2083⟩,Z3546⟩,⟨⟨(R u7 Z314 7),Z4987,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1189,(R (R Z5812 u107 107) u124 124),Z1189,Z1189⟩,⟨Z2402,(R Z7745 u28 28),Z2402,Z2402⟩,Z3839⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5190 u84 84) u120 120) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6813,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2761,(R Z4162 u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5312 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1770 36),(R Z7018 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z3258 u125 125) u128 128),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4885 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),Z5505,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2164,Z7515,Z2164,Z2164⟩,Z3649⟩,⟨⟨(R u71 Z331 71),Z5032,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5852 u124 124),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2452 u107 107),Z7803,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3884⟩,⟨⟨Z547,Z5214,Z547,Z547⟩,⟨(R u93 Z1581 93),Z6851,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2850 u51 51),(R Z4255 u90 90)⟩,⟨⟨Z765,(R Z5348 u90 90),Z765,Z765⟩,⟨(R Z1919 u102 102),(R Z7103 u44 44),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3353,(R Z4666 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4926 u102 102),Z162,Z162⟩,⟨Z1112,(R Z5651 u120 120),Z1112,Z1112⟩,⟨(R Z2210 u44 44),Z7598,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3712⟩,⟨⟨(R u71 Z363 71),(R (R Z5075 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z6739,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2495,(R Z3990 u76 76)⟩,⟨⟨(R u93 Z644 93),(R Z5260 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u30 Z1620 30),(R Z6878 u44 44),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u57 Z2940 57),(R (R Z4303 u90 90) u120 120)⟩,⟨⟨(R Z805 u76 76),(R (R Z5379 u90 90) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1987 7),Z7181,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4791 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u50 50),(R Z5414 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u36 Z2036 36),Z7275,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3501⟩,⟨⟨Z285,Z4953,Z285,Z285⟩,⟨(R u7 Z1149 7),Z5770,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2342 u125 125),Z7705,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3808⟩,⟨⟨(R u65 Z430 65),(R (R Z5144 u84 84) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6785,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u115 Z2659 115),Z4082⟩,⟨⟨(R Z699 u94 94),(R Z5289 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),Z6925,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4442⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4852 u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,Z5469,Z973,Z973⟩,⟨(R u57 Z2097 57),Z7454,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3568⟩,⟨⟨(R u71 Z318 71),(R Z5004 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R Z5821 u124 124),Z1197,Z1197⟩,⟨Z2411,(R Z7754 u28 28),Z2411,Z2411⟩,Z3860⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5197 u90 90) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6822,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2770 u113 113) u125 125),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z733 71),(R (R Z5318 u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1822 36),Z7048,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z3263 u125 125),(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4899 u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5609,Z1072,Z1072⟩,⟨Z2173,Z7532,Z2173,Z2173⟩,Z3658⟩,⟨⟨(R u7 Z335 7),(R Z5039 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6721 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7818,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5220 u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1588,Z6858,Z1588,Z1588⟩,(R u115 Z2864 115),(R (R Z4272 u90 90) u102 102)⟩,⟨⟨Z777,(R (R Z5363 u90 90) u102 102),Z777,Z777⟩,⟨Z1923,(R (R Z7133 u28 28) u44 44),Z1923,Z1923⟩,Z3373,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4930,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1121,(R Z5713 u102 102),Z1121,Z1121⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z7613,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,Z3722⟩,⟨⟨(R u71 Z367 71),(R (R Z5081 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,Z6743,Z1372,Z1372⟩,(R Z2504 u128 128),(R Z3999 u76 76)⟩,⟨⟨Z657,(R (R Z5266 u102 102) u124 124),Z657,Z657⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4311 u90 90)⟩,⟨⟨(R Z809 u76 76),(R (R Z5383 u90 90) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1995 7),Z7197,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430,(R (R (R Z4757 u76 76) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4771 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z5390 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),Z7241,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3446⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5725 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7627 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3739⟩,⟨⟨Z387,(R (R Z5091 u84 84) u102 102),Z387,Z387⟩,⟨Z1378,Z6756,Z1378,Z1378⟩,(R u116 (R u114 Z2602 114) 116),(R Z4022 u76 76)⟩,⟨⟨(R u30 Z669 30),Z5273,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6892,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3018,Z4338⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4798 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,Z5433,Z919,Z919⟩,⟨Z2054,Z7300,Z2054,Z2054⟩,Z3517⟩,⟨⟨(R Z296 u102 102),Z4962,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5784 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2380 126),Z7715,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3827⟩,⟨⟨Z453,(R (R Z5154 u84 84) u120 120),Z453,Z453⟩,⟨(R u93 Z1484 93),(R Z6796 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2740 u54 54) u61 61),Z4119⟩,⟨⟨Z705,(R Z5296 u124 124),Z705,Z705⟩,⟨(R u36 Z1714 36),(R Z6993 u28 28),(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z3211,(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4866 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5485 u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R Z7470 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3611⟩,⟨⟨(R u71 Z324 71),(R Z5011 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,(R (R Z5835 u120 120) u124 124),Z1205,Z1205⟩,⟨Z2437,(R (R Z7763 u28 28) u44 44),Z2437,Z2437⟩,Z3866⟩,⟨⟨Z518,(R Z5204 u90 90),Z518,Z518⟩,⟨Z1560,(R Z6840 u28 28),Z1560,Z1560⟩,Z2825,(R Z4219 u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z5325 u90 90) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z7077,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z3328,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5628,Z1088,Z1088⟩,⟨(R Z2185 u122 122),(R Z7557 u44 44),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3674⟩,⟨⟨(R u7 Z340 7),(R (R Z5057 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1305 30),Z6731,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2481,Z7834,Z2481,Z2481⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z625 u29 29),Z5239,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1595 93),(R Z6865 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2888,(R Z4283 u90 90)⟩,⟨⟨Z787,(R (R (R Z5370 u90 90) u102 102) u120 120),Z787,Z787⟩,⟨(R (R Z1945 u46 46) u54 54),Z7153,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3385,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4782 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5396 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R (R Z7253 u28 28) u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4943 u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5731 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2321 u61 61),Z7662,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3760⟩,⟨⟨(R u1 Z398 1),(R (R Z5118 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z6761,Z1388,Z1388⟩,(R u116 (R u115 Z2646 115) 116),(R Z4046 u76 76)⟩,⟨⟨Z683,(R Z5277 u107 107),Z683,Z683⟩,⟨(R u1 Z1672 1),Z6896,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3030 57),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4810 u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u51 51),(R Z5440 u120 120),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7416,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3525⟩,⟨⟨(R u7 Z309 7),Z4981,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z5799 u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2393 126),(R Z7742 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3831⟩,⟨⟨Z462,(R Z5171 u84 84),Z462,Z462⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6808 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2748,(R Z4131 u84 84)⟩,⟨⟨(R u7 Z714 7),Z5309,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7009,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4546 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4880 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),Z5493,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7494,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3644⟩,⟨⟨(R u71 Z328 71),(R Z5019 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5849,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2449 u107 107),Z7798,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3881⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5209,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1578,(R Z6845 u28 28),Z1578,Z1578⟩,Z2834,(R Z4243 u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z5343 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z7091 u44 44),Z1893,Z1893⟩,Z3341,Z4659⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4921 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1106,(R Z5636 u124 124),Z1106,Z1106⟩,⟨Z2204,(R Z7590 u28 28),Z2204,Z2204⟩,Z3707⟩,⟨⟨(R u7 Z344 7),(R (R Z5070 u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6735,Z1358,Z1358⟩,Z2489,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨Z632,(R Z5245 u124 124),Z632,Z632⟩,⟨(R u30 Z1608 30),(R Z6874 u44 44),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R (R Z2903 u52 52) u64 64),(R Z4298 u90 90)⟩,⟨⟨Z799,(R Z5374 u90 90),Z799,Z799⟩,⟨(R u7 Z1981 7),Z7164,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3413,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z859 u113 113),(R Z5402 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z2030,Z7269,Z2030,Z2030⟩,Z3491⟩,⟨⟨Z268,(R (R Z4949 u90 90) u120 120),Z268,Z268⟩,⟨(R u7 Z1145 7),(R (R (R Z5750 u102 102) u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,(R Z7692 u28 28),Z2334,Z2334⟩,Z3803⟩,⟨⟨(R u65 Z424 65),(R (R Z5138 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z6774,Z1392,Z1392⟩,(R u115 Z2656 115),(R Z4059 u90 90)⟩,⟨⟨Z691,(R Z5284 u107 107),Z691,Z691⟩,⟨(R u65 Z1689 65),Z6910,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3057 121),Z4431⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4835 u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u115 Z958 115),(R (R Z5461 u102 102) u120 120),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u57 Z2086 57),(R Z7446 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550⟩,⟨⟨(R u7 Z315 7),(R Z4988 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z5816 u107 107) u124 124),Z1193,Z1193⟩,⟨Z2404,(R Z7749 u28 28),Z2404,Z2404⟩,Z3854⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5191 u84 84) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6814 u44 44),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2766 u113 113) u125 125),(R Z4176 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5314 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u51 51),(R Z7027 u44 44),(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R (R Z3259 u125 125) u128 128),Z4561⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4886 u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1060 93),(R Z5507 u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2166,(R Z7524 u28 28),Z2166,Z2166⟩,Z3651⟩,⟨⟨(R u71 Z332 71),(R Z5033 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5869 u120 120) u124 124),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2453 u107 107),(R Z7808 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3885⟩,⟨⟨Z548,Z5215,Z548,Z548⟩,⟨(R u93 Z1582 93),(R Z6852 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2851 u51 51),(R Z4263 u90 90)⟩,⟨⟨Z771,(R (R Z5349 u90 90) u120 120),Z771,Z771⟩,⟨(R Z1920 u102 102),(R Z7129 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3355,(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4927,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,(R Z5652 u124 124),Z1114,Z1114⟩,⟨(R Z2212 u44 44),Z7605,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3713⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1365 u28 28),Z6740,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2498,(R Z3991 u76 76)⟩,⟨⟨Z647,(R Z5261 u102 102),Z647,Z647⟩,⟨(R (R Z1631 u28 28) u64 64),Z6884,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2941 57),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R Z806 u76 76),(R (R Z5380 u90 90) u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1990 7),(R Z7192 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R (R Z4751 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4792 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z897 114),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z2041 36),(R Z7279 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3503⟩,⟨⟨Z287,(R Z4955 u102 102),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5771 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u125 125),Z7707,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3823⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5145 u84 84) u102 102) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6786,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u115 (R Z2665 u113 113) 115),Z4107⟩,⟨⟨(R Z701 u94 94),(R Z5290 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4455⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4856 u76 76) u102 102) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5470 u120 120),Z976,Z976⟩,⟨(R u57 Z2099 57),Z7461,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3572⟩,⟨⟨(R u71 Z319 71),(R Z5005 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1198,Z5822,Z1198,Z1198⟩,⟨Z2413,(R Z7756 u28 28),Z2413,Z2413⟩,Z3861⟩,⟨⟨Z500,(R Z5198 u90 90),Z500,Z500⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6829 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2771 u113 113) u125 125),Z4195⟩,⟨⟨(R u71 Z736 71),(R Z5319 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1825 36),(R Z7049 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3317,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4903 u76 76) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5610,Z1076,Z1076⟩,⟨Z2175,Z7539,Z2175,Z2175⟩,Z3663⟩,⟨⟨(R u7 Z336 7),(R Z5040 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z6723,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7820,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3915⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5221,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1590 93),(R Z6859 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2866,(R Z4274 u90 90)⟩,⟨⟨Z779,(R (R (R Z5364 u90 90) u102 102) u107 107),Z779,Z779⟩,⟨Z1925,Z7140,Z1925,Z1925⟩,Z3375,(R (R Z4723 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4933,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R (R Z5714 u102 102) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z7614 u44 44),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,Z3733⟩,⟨⟨(R u71 Z368 71),(R (R Z5084 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R Z6744 u44 44),Z1373,Z1373⟩,(R Z2506 u128 128),(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u30 Z658 30),(R Z5267 u102 102),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1649,Z6888,Z1649,Z1649⟩,(R u121 Z2956 121),(R Z4325 u102 102)⟩,⟨⟨(R Z810 u76 76),(R (R Z5386 u90 90) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1996 7),(R Z7198 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3434,(R (R Z4761 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4774 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R Z5393 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),(R Z7249 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3447⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5728 u102 102),Z1129,Z1129⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7629 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),(R (R Z5099 u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z6757,Z1379,Z1379⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z679,(R Z5274 u120 120),Z679,Z679⟩,⟨(R (R Z1658 u94 94) u128 128),Z6893,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u57 Z3019 57),Z4342⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4800 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R Z5434 u107 107),Z928,Z928⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z7357 u28 28),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3519⟩,⟨⟨(R Z297 u102 102),(R Z4963 u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5792 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),(R Z7723 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3828⟩,⟨⟨Z456,(R Z5156 u84 84),Z456,Z456⟩,⟨(R u93 Z1485 93),Z6798,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),Z5297,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1723 36),(R Z6995 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z3231,(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4867 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5487,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3613⟩,⟨⟨(R u71 Z325 71),Z5014,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5836 u120 120),Z1210,Z1210⟩,⟨Z2441,Z7769,Z2441,Z2441⟩,Z3868⟩,⟨⟨Z519,(R (R Z5205 u90 90) u120 120),Z519,Z519⟩,⟨Z1571,(R Z6841 u28 28),Z1571,Z1571⟩,Z2827,Z4223⟩,⟨⟨(R u71 Z746 71),(R Z5326 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z7078 u44 44),Z1871,Z1871⟩,Z3335,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4910 u84 84) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5629 u120 120),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2187 u122 122),Z7558,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3675⟩,⟨⟨(R u7 Z341 7),(R Z5060 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6732,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2482,(R Z7843 u44 44),Z2482,Z2482⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R u93 Z628 93),Z5240,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1598,Z6866,Z1598,Z1598⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4285 u90 90)⟩,⟨⟨Z788,(R (R (R Z5371 u90 90) u102 102) u124 124),Z788,Z788⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7154 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3386,(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4783 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5399 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z7258,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3471⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5736 u102 102) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2322,Z7668,Z2322,Z2322⟩,Z3762⟩,⟨⟨(R u65 Z415 65),(R Z5119 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z6769 u28 28),Z1389,Z1389⟩,(R u116 (R u115 Z2647 115) 116),(R Z4051 u84 84)⟩,⟨⟨Z685,(R Z5278 u107 107),Z685,Z685⟩,⟨(R u1 Z1674 1),(R Z6897 u44 44),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3031 57),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4827 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u51 51),Z5442,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7427,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3528⟩,⟨⟨(R u7 Z310 7),(R Z4982 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5800 u107 107) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2396 u102 102),(R Z7743 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3833⟩,⟨⟨Z473,(R (R Z5175 u84 84) u120 120),Z473,Z473⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6810,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2749,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R u7 Z716 7),(R (R Z5310 u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z7011,Z1765,Z1765⟩,Z3256,(R (R Z4547 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4881 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),(R Z5503 u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7496,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3645⟩,⟨⟨(R u71 Z329 71),Z5020,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5850 u120 120) u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2450 u107 107),(R Z7799 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3882⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5211 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1579 u29 29),(R Z6847 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2839,(R Z4247 u124 124)⟩,⟨⟨Z758,(R Z5344 u90 90),Z758,Z758⟩,⟨Z1897,Z7100,Z1897,Z1897⟩,Z3351,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4922,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1108,(R Z5648 u124 124),Z1108,Z1108⟩,⟨Z2207,(R Z7592 u28 28),Z2207,Z2207⟩,Z3708⟩,⟨⟨(R u71 Z361 71),(R Z5072 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,Z6737,Z1361,Z1361⟩,Z2491,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u93 Z635 93),Z5246,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u30 Z1609 30),Z6875,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4299 u90 90)⟩,⟨⟨Z800,(R Z5375 u90 90),Z800,Z800⟩,⟨(R u7 Z1984 7),Z7166,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3415,(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4789 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5412 u90 90) u120 120),Z864,Z864⟩,⟨(R u36 Z2031 36),Z7273,(R u36 Z2031 36),(R u36 Z2031 36)⟩,Z3498⟩,⟨⟨Z269,(R (R Z4950 u90 90) u124 124),Z269,Z269⟩,⟨(R u7 Z1146 7),(R (R Z5758 u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R (R Z7693 u28 28) u44 44),Z2336,Z2336⟩,Z3805⟩,⟨⟨(R u65 Z427 65),(R (R Z5140 u84 84) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z6775 u44 44),Z1393,Z1393⟩,(R u115 Z2657 115),Z4071⟩,⟨⟨Z693,Z5285,Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z6913 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u115 Z3059 115) 121),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4837 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5463 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),(R Z7448 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3563⟩,⟨⟨(R u7 Z316 7),(R Z4989 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1194,Z5819,Z1194,Z1194⟩,⟨Z2407,(R (R Z7750 u28 28) u44 44),Z2407,Z2407⟩,Z3858⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5193 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6819 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2767 u113 113) u125 125),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5316 u90 90) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7043 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3260 u125 125) u128 128),Z4563⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4887 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1064 93),(R (R Z5606 u102 102) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2167,(R Z7526 u28 28),Z2167,Z2167⟩,Z3654⟩,⟨⟨(R u71 Z333 71),(R Z5034 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5871 u124 124),Z1235,Z1235⟩,⟨Z2454,Z7809,Z2454,Z2454⟩,(R Z3895 u76 76)⟩,⟨⟨Z551,Z5218,Z551,Z551⟩,⟨(R u93 Z1583 93),Z6856,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u115 Z2862 115),(R Z4264 u90 90)⟩,⟨⟨Z773,(R (R Z5350 u90 90) u124 124),Z773,Z773⟩,⟨(R Z1921 u102 102),(R Z7130 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z3357,(R Z4713 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4928 u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1115,(R Z5709 u102 102),Z1115,Z1115⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7607,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3716⟩,⟨⟨(R u71 Z365 71),(R (R Z5078 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,Z6741,Z1369,Z1369⟩,(R Z2501 u128 128),(R Z3997 u76 76)⟩,⟨⟨Z652,(R Z5264 u102 102),Z652,Z652⟩,⟨Z1637,Z6885,Z1637,Z1637⟩,(R u57 Z2945 57),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R Z807 u76 76),(R Z5381 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1992 7),Z7194,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4795 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R (R Z5416 u90 90) u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z2042 36),(R Z7283 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3505⟩,⟨⟨Z290,Z4956,Z290,Z290⟩,⟨(R u71 Z1161 71),(R Z5772 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u125 125),Z7709,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3824⟩,⟨⟨Z436,(R (R (R Z5146 u84 84) u102 102) u124 124),Z436,Z436⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6788,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,Z2719,(R Z4111 u120 120)⟩,⟨⟨(R Z702 u94 94),Z5291,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),Z6964,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4459 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z5472,Z982,Z982⟩,⟨(R u121 Z2115 121),Z7463,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3579⟩,⟨⟨(R u71 Z320 71),(R Z5008 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,(R Z5832 u120 120),Z1200,Z1200⟩,⟨Z2418,(R (R Z7759 u28 28) u44 44),Z2418,Z2418⟩,Z3862⟩,⟨⟨Z503,(R (R Z5199 u90 90) u107 107),Z503,Z503⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6832,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u126 (R u114 Z2803 114) 126),Z4203⟩,⟨⟨(R u71 Z739 71),(R Z5320 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1831 36),(R Z7072 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3319,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1078 30),Z5613,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2177,Z7541,Z2177,Z2177⟩,Z3670⟩,⟨⟨(R u7 Z337 7),(R Z5052 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z6724,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7823 u44 44),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z3931 u102 102)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5236 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1591 93),Z6860,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u115 Z2868 115),(R Z4275 u90 90)⟩,⟨⟨Z780,(R (R Z5365 u90 90) u102 102),Z780,Z780⟩,⟨Z1928,Z7145,Z1928,Z1928⟩,Z3378,(R Z4726 u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4934 u120 120),Z194,Z194⟩,⟨(R Z1124 u94 94),(R Z5716 u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7615,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3735⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,Z6745,Z1374,Z1374⟩,(R u57 Z2524 57),(R Z4010 u76 76)⟩,⟨⟨Z663,(R Z5268 u107 107),Z663,Z663⟩,⟨(R Z1653 u94 94),Z6889,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2957 121),(R Z4326 u102 102)⟩,⟨⟨Z811,(R (R (R Z5387 u90 90) u107 107) u120 120),Z811,Z811⟩,⟨(R u7 Z1997 7),Z7208,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3437,(R (R (R Z4765 u76 76) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23717 ok23717)
