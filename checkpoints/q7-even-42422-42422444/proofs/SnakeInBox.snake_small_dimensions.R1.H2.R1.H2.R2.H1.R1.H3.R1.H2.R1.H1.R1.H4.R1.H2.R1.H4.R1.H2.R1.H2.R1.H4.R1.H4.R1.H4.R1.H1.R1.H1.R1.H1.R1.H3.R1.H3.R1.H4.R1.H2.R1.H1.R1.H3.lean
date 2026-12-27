import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s41445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 7969741114352389636108) (lf 57349)) (node (lf 15235063971) (lf 1080983764853276683) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 8265006130714777223212) (lf 120410282221763) (lf 120410282221763)) (node (lf 9003074083391570215076) (lf 9150621005030519259220) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3252619) (lf 882806693175001126) (lf 221195)) (node (lf 24741897609229) (lf 918820090991247388) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 1008906378532012084) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 9372063007504822370404) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 126450682626059) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 9150611967044938924060) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 1117019159478976564) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 1103473179177041956) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 1035927976698888203) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 1080980466318344232) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 8486484164185122619456) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 6051198663690790535176) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3359063) (lf 8191048004439824875540) (lf 1597573)) (node (lf 94569074278532) (lf 1035953265466703883) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495237412451287052) (lf 9371864818334892130348) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 135805189808295) (lf 8634085150467459645526) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907479523460) (lf 85770966892555) (lf 7969876238833885413418) (lf 774704907479523460)) (node (lf 1062946280693907620) (lf 9150404801462079504412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 1116998268757737524) (lf 14430134467) (lf 14430134467)) (node (lf 140203907735727) (lf 134702523547656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537312389) (lf 1008900880973791243) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 954857684640038952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 8265096208204882935862) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781975) (lf 1103500667102363686) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361549) (lf 1035933474257109003) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289283) (lf 1026943867054456872) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699579551) (lf 8634112159970596012096) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162395) (lf 7305658325498614562824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 8191102048734865047574) (lf 2483200005)) (node (lf 1035927981531652230) (lf 1117024658043895920) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886822541) (lf 9150548925446248644652) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121098281) (lf 8412724223781565628506) (lf 8121098281) (lf 8121098281))) (node (node (lf 1187975) (lf 954848888546885643) (lf 999917876880851032) (lf 1187975)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 1053958868151468084) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107217) (lf 134702523580428) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429905047) (lf 112155286732811) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 125351036878888) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 9150639002936354357302) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563640414) (lf 1103512762401538096) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302683) (lf 981901276059746388) (lf 1302683) (lf 1302683)) (node (lf 12027736546106338197510) (lf 1117024657037197352) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101305049) (lf 8486466156383682871372) (lf 15101305049) (lf 15101305049)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3441003) (lf 8191102056431446442020) (lf 188423)) (node (lf 10994736874783047434250) (lf 774704901304713244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 8855464070661142249516) (lf 7449862223) (lf 7449862223)) (node (lf 131407411962059) (lf 8855464099248444571744) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 3489988619) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 9150548916650155622428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1080983764853276724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1103489670777962516) (lf 2023669) (lf 2023669))) (node (node (lf 1220745) (lf 131950455947316) (lf 1220745) (lf 1220745)) (node (lf 11732696719620923834398) (lf 954868679756480552) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832853149) (lf 8412670166292385923136) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 1103500669249847366) (lf 3326211) (lf 3326211))) (node (node (lf 15100780689) (lf 1026938371845161046) (lf 15100780689) (lf 15100780689)) (node (lf 14027366537) (lf 7084369473998944649260) (lf 14027366537) (lf 14027366537)) (node (lf 15772475619) (lf 9371909876321398472788) (lf 15772475619) (lf 15772475619)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3457357) (lf 7674638245168773726220) (lf 548869)) (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 119860459299010) (lf 8855301941074556616748) (lf 119860459299010) (lf 119860459299010)) (node (lf 7449927751) (lf 9371999948313946046548) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3449251) (lf 972878685722574886) (lf 42334217805837)) (node (lf 3020201997) (lf 1008892084880834588) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 1080963973643681844) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 9372026979807314968678) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013756563) (lf 139646432772107) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 9150620974244193681436) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977364) (lf 1144042956669141044) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8523800663) (lf 1103489671851704356) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579283) (lf 1144014369366392843) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 1008923970718318632) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 9371927879724791709760) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 6124994647185017716744) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3277145) (lf 828753600833699860) (lf 1335443)) (node (lf 1026915284114751620) (lf 1117018060974129252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323595) (lf 8412670155297269645356) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108012517094375590) (lf 8486529212276024311894) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918828892453707908) (lf 85770966990876) (lf 972878686393663536) (lf 918828892453707908)) (node (lf 1433647) (lf 8043645193033766928412) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 981896874993221684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 1103492968507588616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848892909928580) (lf 1035922479140667403) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 8486466144289054965814) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1103489672254357546) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 1116998269764829248) (lf 10537312397) (lf 10537312397)) (node (lf 15369609413) (lf 1144037459110920232) (lf 15369609413) (lf 15369609413)) (node (lf 1144037465621446814) (lf 8855491103254022799424) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293467) (lf 828759097586614280) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 999900282413105174) (lf 10000343173)) (node (lf 2751782949) (lf 85765396955164) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 8634058105779951190060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621361844068057128) (lf 9150612001129799385178) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 1433735) (lf 1026906486007955484) (lf 1071965570347876414) (lf 1433735)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 981902372551442484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990160) (lf 1103492968776024076) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118209782210711) (lf 117653515960331) (lf 118209782210711) (lf 118209782210711)) (node (lf 1392794) (lf 136347495333928) (lf 1392794) (lf 1392794)) (node (lf 122610245066955) (lf 7822338327135587500096) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204243271902) (lf 134703731900490) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579355) (lf 1026937269984591883) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 864785690750517292) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 9150611993433217990732) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 6272559594774731063308) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3162479) (lf 828759099465662500) (lf 1237127)) (node (lf 129204227498147) (lf 7822194192156302082076) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 9150620983040286703660) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071986469458690250) (lf 9150621011627589025888) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14026940553) (lf 112155286634507) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 8634058096983858167836) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441649815) (lf 1035951066443415604) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 1103503964429336596) (lf 2023651) (lf 2023651))) (node (node (lf 14563844233) (lf 136347495333899) (lf 14563844233) (lf 14563844233)) (node (lf 12953526449) (lf 1026926274868150312) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 9150539929242110165056) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 1103500669518282826) (lf 3383707) (lf 3383707))) (node (node (lf 1843393) (lf 1053959967663112203) (lf 1843393) (lf 1843393)) (node (lf 972891882010476680) (lf 8043600165833586163756) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15772442787) (lf 8412724220483030745172) (lf 15772442787) (lf 15772442787)) (node (lf 3227973) (lf 7305604284502109274124) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 909804095509348364) (lf 548875)) (node (lf 29139809902627) (lf 1035951068658057312) (lf 29139809902627) (lf 29139809902627)) (node (lf 128657491845314) (lf 7896125292435443646508) (lf 128657491845314) (lf 128657491845314)) (node (lf 61029808136231) (lf 8265123247394833252438) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95117487743109) (lf 3219847) (lf 972868784883220518) (lf 95117487743109)) (node (lf 95119232770189) (lf 1080949679992504348) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 954868679756480564) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 9372063010803357253738) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801122323) (lf 864785690750451723) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 9371999917527620468764) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 7896071254737473241142) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 1103500666968145956) (lf 7986667575) (lf 7986667575))) (node (node (lf 981871590655615122) (lf 963875879145439243) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412128261) (lf 1117010363385823272) (lf 46734412128261) (lf 46734412128261)) (node (lf 140202833862875) (lf 8855446067257749012544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 6493992579054663139336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3440987) (lf 828747003898052630) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080990361923141643) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 9150539918246993887276) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121016421) (lf 8855473100950141190230) (lf 8121016421) (lf 8121016421))) (node (node (lf 647185) (lf 85770967089180) (lf 909834889216999492) (lf 647185)) (node (lf 7449485359) (lf 8633941003393546321948) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1080976068271767604) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788341934) (lf 1103512759717183496) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10256777031044682629126) (lf 1116987274648551468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675685277846) (lf 1144008871808172072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2040025) (lf 8412697182392592056374) (lf 2040025) (lf 2040025)) (node (lf 1121531563521802424) (lf 134702523875376) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 990878240020267148) (lf 981896874993221643) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 1144039658134208552) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457315920) (lf 9372026958916594040896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 8191147077034557440008) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7453250302382673575962) (lf 11074117765)) (node (lf 26940786647049) (lf 963856087935942684) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 8412724198492798189612) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 9371981937213971415130) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 1053928081825431563) (lf 8191327257303536304202) (lf 1140957193)) (node (lf 35737416605737) (lf 9150539909450900865052) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1053959967663112244) (lf 1761367) (lf 1761367)) (node (lf 132506990543024) (lf 1103512759985618956) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12416376981) (lf 123154362794036) (lf 12416376981) (lf 12416376981)) (node (lf 532525) (lf 954863182198259752) (lf 532525) (lf 532525)) (node (lf 999920078253867210) (lf 8412634137495366893632) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 134706147819630) (lf 3162371) (lf 3162371))) (node (node (lf 15100797085) (lf 1080980467862077524) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575395639430) (lf 981879282806980652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778806307) (lf 9372062994310682837068) (lf 6778806307) (lf 6778806307)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 8191246171619522560036) (lf 9740061023700435124228)) (node (lf 15772016811) (lf 8412490002516081475612) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771728) (lf 9150666019036560490540) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177963) (lf 9150666047623862812768) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 117653515862027) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 8486511165991677591580) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 1144037459110920244) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 1103478675795738646) (lf 1859763) (lf 1859763))) (node (node (lf 1777849) (lf 864791193073483830) (lf 1777849) (lf 1777849)) (node (lf 5033730115) (lf 1116998268757737512) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 8412679173491640680512) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 1103503968992739416) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1117010363385823243) (lf 2617548835) (lf 2617548835)) (node (lf 118761216049288) (lf 8633895976193365557292) (lf 118761216049288) (lf 118761216049288)) (node (lf 6778560549) (lf 9150593983432754987092) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 8191048000041778364428) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 8191264172823892541452) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1117015861950873696) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8486421102795223040044) (lf 42336231399437) (lf 42336231399437)) (node (lf 127008828350631) (lf 9150566962934502342742) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3408255) (lf 8191246172719034187814) (lf 95118293049477)) (node (lf 130304007577765) (lf 7527091322972686172188) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1026926274868150324) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 1103464381204840456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981046450943836164) (lf 954857684640038923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680279) (lf 94561490010152) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272279) (lf 8855301946572114755638) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 134702523793446) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378253) (lf 1008911876090232843) (lf 1946378253) (lf 1946378253)) (node (lf 11953940565910645915652) (lf 1035947767908483112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140202833862815) (lf 8634103152771341254720) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 8781388844198808289288) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 828753600967917590) (lf 4630585349)) (node (lf 127005875364007) (lf 1144040757645852683) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 8412679162496524402732) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121016361) (lf 9150639020528540401750) (lf 8121016361) (lf 8121016361))) (node (node (lf 385055) (lf 864776899422322716) (lf 1071965575314260038) (lf 385055)) (node (lf 4228243495) (lf 7896125283639350624284) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 981901273039798324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7584210993) (lf 1103472078054785036) (lf 7584210993) (lf 7584210993))) (node (node (lf 12282159251) (lf 100064618266676) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 116553870114856) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 8634103147273783115830) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 1103492971191943216) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1080976068271767563) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1144040757645852712) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321437) (lf 8486457149184428113996) (lf 15101321437) (lf 15101321437)) (node (lf 3326247) (lf 1071957875511640072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 9150593961442522431532) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545428901930) (lf 9150666044325327929434) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957257) (lf 1144000076319801372) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 8412679153700431380508) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470535) (lf 1008926169741606964) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 1103475377126588436) (lf 811091) (lf 811091))) (node (node (lf 1777815) (lf 126452897726516) (lf 1777815) (lf 1777815)) (node (lf 368669) (lf 1035927976698888232) (lf 368669) (lf 368669)) (node (lf 999919527894007962) (lf 9371864829330008408128) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260675) (lf 1103500669115629636) (lf 3260675) (lf 3260675))) (node (node (lf 1286289) (lf 1144030862041055243) (lf 1286289) (lf 1286289)) (node (lf 14564335815) (lf 1053936877918650412) (lf 14564335815) (lf 14564335815)) (node (lf 15504023779) (lf 8486466160781729382484) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 7969660049559096819724) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188972292932182022) (lf 3359091) (lf 7305703377987562766374) (lf 1188972292932182022)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 918834384642424884) (lf 14027432081) (lf 14027432081)) (node (lf 16175177957) (lf 9371981942711529554020) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 123151745089547) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880016) (lf 9371954881531346681884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076770979996205891734) (lf 1117018059967332404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 1103472078994309146) (lf 2007269) (lf 2007269))) (node (node (lf 10404098780955983101962) (lf 981884783385329718) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 963886874261880872) (lf 13624713411) (lf 13624713411)) (node (lf 53332690001999) (lf 9150548936441364922432) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 5682227753418909384712) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 1026940568519524363) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 7527136367765052981292) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307497435301) (lf 9150611997831264501844) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 7453223273088327909388) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 7453250294686092181516) (lf 90117)) (node (lf 11476983971) (lf 1117012562409111559) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 8412580083304722071596) (lf 129206375243971) (lf 129206375243971)) (node (lf 1099008066820014244) (lf 9371981933915436531796) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3375481) (lf 891813892429758502) (lf 352267)) (node (lf 3020251149) (lf 954848888547082268) (lf 3020251149) (lf 3020251149)) (node (lf 15101206673) (lf 1026920777309929524) (lf 15101206673) (lf 15101206673)) (node (lf 15906480301) (lf 8855491124144743727206) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 131950455947304) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 9371972895929856196636) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882133) (lf 1144040757645852724) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 1103478676735262756) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 1080963973643681803) (lf 10537361555) (lf 10537361555)) (node (lf 14161633475) (lf 1117009263874179112) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 8634058116775067467840) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 6124985639985762959368) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3408215) (lf 6125057704176870785044) (lf 1204359)) (node (lf 125355869642914) (lf 1053967664244621323) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920055308) (lf 7896161321232462676012) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108016365720846534) (lf 8855446079352376918102) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 918820095555379332) (lf 9060122635) (lf 891813893100847152) (lf 918820095555379332)) (node (lf 1062946280693907596) (lf 7527136358968959959068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1144019866924613684) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485287) (lf 134699301715976) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14295474325) (lf 1026915282100977708) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 963864884028997672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 8412670160794827784246) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 1103503965637296166) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345243) (lf 1053947873035026443) (lf 14832345243) (lf 14832345243)) (node (lf 125907840311491) (lf 1035951066443415592) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621479638) (lf 8855473088855513284672) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195163) (lf 7969741112153366380552) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8781397859094644441110) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1144046255204073483) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 8265123224305089069100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1621357445350457384) (lf 9150593986731289870426) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 1302673) (lf 963856091224653852) (lf 1071975470918910040) (lf 1302673)) (node (lf 16040468655) (lf 9371864809538799108124) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1080980466318344244) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 134699570151436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488019) (lf 116557292929076) (lf 100615985488019) (lf 100615985488019)) (node (lf 12013887643) (lf 126450682724392) (lf 12013887643) (lf 12013887643)) (node (lf 122610379350171) (lf 9371999931821271629878) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563640382) (lf 16443179070) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302679) (lf 1008922873824018516) (lf 1302679) (lf 1302679)) (node (lf 12027736550504384708614) (lf 1144046255204073512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101305041) (lf 9150548943038434689100) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 5682263784414951669772) (lf 3326251) (lf 3326251)))) (node (node (node (lf 319495) (lf 3457387) (lf 8781397866791225835556) (lf 319495)) (node (lf 11745468587) (lf 6715389547731715719196) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 9150611975841031946284) (lf 1712209) (lf 1712209)) (node (lf 131407411962027) (lf 9150612004428334268512) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940557) (lf 100064618266664) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 8265123215508996046876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511405016791359471638) (lf 1117012562409111604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 1103490770289606676) (lf 2007267) (lf 2007267))) (node (node (lf 1515669) (lf 131948911951883) (lf 1515669) (lf 1515669)) (node (lf 96114251527134608588390430) (lf 963875879145439272) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305045) (lf 8486457142587358347328) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 1103503967784779846) (lf 3482023) (lf 3482023))) (node (node (lf 15101075613) (lf 1035945571099918422) (lf 15101075613) (lf 15101075613)) (node (lf 14564237449) (lf 7527091331768779194412) (lf 14564237449) (lf 14564237449)) (node (lf 15504007363) (lf 8265123246295321624660) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7969669056758351577100) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 882806691430170636) (lf 155655)) (node (lf 15235113123) (lf 1144034160575987723) (lf 15235113123) (lf 15235113123)) (node (lf 128656552321218) (lf 9150449846254446313516) (lf 128656552321218) (lf 128656552321218)) (node (lf 7449927719) (lf 9150666041026793046100) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 1026906483658752028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1116992771199516724) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 9372063008604333998182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161240211) (lf 94561490010119) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 9371981903129110954012) (lf 1466531) (lf 1466531)) (node (lf 1549304248486510676) (lf 1117024657037197364) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8523800631) (lf 1103490771363348516) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194820755) (lf 954868683179196480) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412128323) (lf 1026938369496236072) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 8412724209487914467392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 828744803935240200) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1071957876316946452) (lf 1597587)) (node (lf 125355869642884) (lf 1144039658134208523) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 8486457131592242069548) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720617126) (lf 8855464093750886432854) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 139275) (lf 85764591550475) (lf 1071957878195994672) (lf 139275)) (node (lf 3288719403) (lf 8265006121918684200988) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1008918473160097844) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 1103496267042521096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 1053936877918584839) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 8855401025763917086774) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161176) (lf 1103492970789290026) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832345237) (lf 1116998268757737483) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 1035953265466703912) (lf 13758931077) (lf 13758931077)) (node (lf 1144036915530088606) (lf 9150639008433912496192) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3391773) (lf 792708305369038856) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 8191246163922941165590) (lf 11074084997)) (node (lf 26940786663433) (lf 819740897712603164) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 8855419034664868462636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 9371972930014716657754) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 999917870841004094) (lf 1433759)) (node (lf 1071953480082866342) (lf 8412670146501176623132) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9002984002601856041108) (lf 1008923970718318644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990128) (lf 1103496267310956556) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7896026205551422750854) (lf 119852807651335) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11946770586) (lf 139646432870440) (lf 11946770586) (lf 11946770586)) (node (lf 122610245066907) (lf 7896125303430559924288) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114775790) (lf 134704134553680) (lf 17114775790) (lf 17114775790))) (node (node (lf 14966579351) (lf 1035944471588290644) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 918828887084269612) (lf 15503777987) (lf 15503777987)) (node (lf 6913040483) (lf 8855473095452583051340) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3244399) (lf 909828290805055524) (lf 1368199)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 8855491092258906521644) (lf 62128917192781) (lf 62128917192781)) (node (lf 1071986469458690218) (lf 9371981940512506298464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1450129) (lf 116557292929064) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 8855419025868775440412) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 1053965465221333044) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1103512760522489876) (lf 2023635) (lf 2023635))) (node (node (lf 14564139157) (lf 139646432870407) (lf 14564139157) (lf 14564139157)) (node (lf 12953518256) (lf 1035933474257109032) (lf 12953518256) (lf 12953518256)) (node (lf 14832803997) (lf 9371900858127027437632) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 1103503968053215306) (lf 3178761) (lf 3178761))) (node (node (lf 15101075601) (lf 1080981567373705302) (lf 15101075601) (lf 15101075601)) (node (lf 114362498449544) (lf 8264961094718503436332) (lf 114362498449544) (lf 114362498449544)) (node (lf 8634112179769926238370) (lf 8486511196778003169364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260741) (lf 7453178237092054122508) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 972854491232059404) (lf 286739)) (node (lf 29140078370853) (lf 1035951066443415563) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 8412697199984778100822) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95118293082253) (lf 3416479) (lf 999890383050096678) (lf 95118293082253)) (node (lf 130303739125925) (lf 1116978477548339228) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 963875879145439284) (lf 6107619411) (lf 6107619411)) (node (lf 110621361578709332567638062) (lf 9372063014101892137072) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 918828887084204039) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 9150666010240467468316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384981) (lf 8412580088802280210486) (lf 14564384981) (lf 14564384981)) (node (lf 17114800375) (lf 1103503965503078436) (lf 17114800375) (lf 17114800375))) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 1144031961552699432) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195679) (lf 9150593972437638709312) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326229) (lf 828752500516749320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3473755) (lf 6125057705276382412822) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 1117019160485757030) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849485) (lf 9371900847131911159852) (lf 121509793849485) (lf 121509793849485)) (node (lf 6913040425) (lf 9150621006130030886998) (lf 6913040425) (lf 6913040425))) (node (node (lf 253963) (lf 85765396856843) (lf 936856486981271620) (lf 253963)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 1117004865827602484) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1144045712696983726) (lf 1103463281961631756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044239291965446) (lf 1116987273641295883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 100059182432296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 9150566945342316298294) (lf 1794139) (lf 1794139)) (node (lf 136905573990584) (lf 134701986070576) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302559) (lf 1026932871938015243) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1053968763756265512) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818520) (lf 9372062987713613070400) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227943) (lf 891813890416492552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 972878684917268506) (lf 13221601413)) (node (lf 3288670245) (lf 981870486713860124) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 8486511174787770613804) (lf 6376005711) (lf 6376005711)) (node (lf 58830516477995) (lf 8855491117547673960538) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 1080949679992307723) (lf 8191327260602071187536) (lf 3288473613)) (node (lf 26941055115281) (lf 9371900838335818137628) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775721031) (lf 1080981565829988404) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 1103466581033435156) (lf 974947) (lf 974947))) (node (node (lf 14563860629) (lf 123151745187851) (lf 14563860629) (lf 14563860629)) (node (lf 532509) (lf 963870381587218472) (lf 532509) (lf 532509)) (node (lf 999920078253867162) (lf 8486421113790339317824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 134704670638142) (lf 3187075) (lf 3187075))) (node (node (lf 1581215) (lf 1080980466318344203) (lf 1581215) (lf 1581215)) (node (lf 14027382981) (lf 1008900880973856812) (lf 14027382981) (lf 14027382981)) (node (lf 7181492323) (lf 8043744303011894837332) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 7305577262904345001996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 828755801064947750) (lf 1188959098322862084)) (node (lf 15771984035) (lf 8486276978811053899804) (lf 15771984035) (lf 15771984035)) (node (lf 12396716473473078755344) (lf 9372026947921477763116) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 15906726117) (lf 9372063005305799114848) (lf 15906726117) (lf 15906726117))) (node (node (lf 1543675923) (lf 119855827861544) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 8634085118581622439964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571270) (lf 1035953265466703924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 134702523662358) (lf 1728691) (lf 1728691))) (node (node (lf 14564139145) (lf 954863185621057590) (lf 14564139145) (lf 14564139145)) (node (lf 5033746499) (lf 1144019866924613672) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 8486466149786613104704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 1103512765085892696) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 1144031962157006934) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8855256905078282829868) (lf 1663051) (lf 1663051)) (node (lf 1603336999258325028) (lf 9371954912317672259668) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 8781343810401557757964) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 8781559983183671934988) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1117015860944044043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8633995055385167888428) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941383) (lf 9371927891819419615318) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479093893) (lf 3441023) (lf 8191327237512327004198) (lf 112710479093893)) (node (lf 130304007577741) (lf 8043600157037493141532) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1035933474257109044) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090799) (lf 1103472077786349576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312403) (lf 981879285827190828) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 819749693805658152) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777879) (lf 9150449851752004452406) (lf 1777879) (lf 1777879)) (node (lf 17114783975) (lf 1103489671985922086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329101) (lf 1026926277217255488) (lf 1946329101) (lf 1946329101)) (node (lf 13758931139) (lf 1080983764853276712) (lf 13758931139) (lf 13758931139)) (node (lf 140202699612375) (lf 8855464081656258527296) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 6494001586253917896712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 747680005676646422) (lf 1409392645)) (node (lf 819750800901554310) (lf 1080992560946429963) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 8486466138791496826924) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121098341) (lf 9150666042126304673878) (lf 8121098341) (lf 8121098341))) (node (node (lf 647199) (lf 864776894657298443) (lf 936859785516154954) (lf 647199)) (node (lf 7449468967) (lf 8412634117704157593628) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1008922871206674484) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 1103473177566429196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 105562176487476) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 117653515960360) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224209946) (lf 8855464076158700388406) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16376496348) (lf 1103496269726875696) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228112407) (lf 1117004866834595916) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1080992560946429992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 8855392030659290234956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 7969885227341442498568) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1080949679992406044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 9371954890327439704108) (lf 7449731147) (lf 7449731147)) (node (lf 1630361895557480490) (lf 9372026973210245202010) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436219409) (lf 1144000075715018763) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 8486466129995403804700) (lf 62126769446953) (lf 62126769446953)) (node (lf 47834326425623) (lf 1026940568519524404) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 1103478675661520916) (lf 811059) (lf 811059))) (node (node (lf 12416376969) (lf 126450682724363) (lf 12416376969) (lf 12416376969)) (node (lf 69823350956087) (lf 1053942375476805672) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 7896161332227578953792) (lf 15101305051) (lf 15101305051)) (node (lf 3285391) (lf 1103503967650562116) (lf 3285391) (lf 3285391))) (node (node (lf 1581213) (lf 981902375571374166) (lf 1581213) (lf 1581213)) (node (lf 14027382921) (lf 1080958476085526572) (lf 14027382921) (lf 14027382921)) (node (lf 15772459235) (lf 8634040113371674230868) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 8191020978444014092300) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122437) (lf 3391859) (lf 7969786164642314584102) (lf 1122437)) (node (lf 3288703019) (lf 9371720694350722990108) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353741) (lf 954863182198259764) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177933) (lf 9150639028225121796196) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 125353386082344) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 8486529180390187106332) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 1144039658134208564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007253) (lf 134702523695130) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 1008906381149601846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1008922871206674472) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 9371909865326282195008) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 6124949611188743929864) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1035947770123173978) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 7822284272944942678060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099008066820260036) (lf 9371972926716181774420) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 7969732107153134878732) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 7969759128750899150860) (lf 155653)) (node (lf 12013854883) (lf 1117012563415990362) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8486367059599694495788) (lf 129207314784459) (lf 129207314784459)) (node (lf 1892455) (lf 8855491114249139077204) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3408249) (lf 909828290939273254) (lf 614411)) (node (lf 26941055082509) (lf 963856087936040988) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 1035927976698888244) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 9150639029324633423974) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 136348502523944) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 8634112140179386712092) (lf 1499315) (lf 1499315)) (node (lf 66526963769431) (lf 1080992560946430004) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 134702523777060) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 1116992772206690358) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 1144030862041055272) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451407) (lf 8855419045659984740416) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 6493920521460625080328) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3424599) (lf 6493992585651732906004) (lf 1335431)) (node (lf 1026915284114751620) (lf 1080989263955099748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 8043735273822407524396) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108016365720846502) (lf 9150593984532266614870) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891648401540) (lf 126452897726475) (lf 909828291610361904) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 7822284264148849655836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 954875276826345524) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 1103489669972656136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295408773) (lf 1026915279751708683) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 981879282806915112) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885013) (lf 9150539923744552026166) (lf 16711885013) (lf 16711885013)) (node (lf 16577650871) (lf 1103512761730449446) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1080969472745799744) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 1080987063388209192) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708973726) (lf 9150620994035402981440) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244315) (lf 8191102041038283653128) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7674638250666331865110) (lf 4630814725)) (node (lf 26940786663461) (lf 1144050653854679160) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 8412697176895033917484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621361843396968488) (lf 8486529214475047567450) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 1433745) (lf 1008892087498440732) (lf 972886377069330494) (lf 1433745)) (node (lf 11745452199) (lf 7896161312436369653788) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1117009263874179124) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 1103489670241091596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532435) (lf 116553870114827) (lf 118208171532435) (lf 118208171532435)) (node (lf 1458346) (lf 128649974415400) (lf 1458346) (lf 1458346)) (node (lf 121510733439179) (lf 9150666024534118629430) (lf 121510733439179) (lf 121510733439179)) (node (lf 1720444884563509310) (lf 134703329247300) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1826975) (lf 1008922871206674443) (lf 1826975) (lf 1826975)) (node (lf 12027736550504854511622) (lf 1144050653250650152) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15101272273) (lf 9371927886321861476428) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 6051198665889813790732) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3506539) (lf 828755800930730020) (lf 581639)) (node (lf 129204361732267) (lf 7084324429206577840156) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412365) (lf 9371972904725949218860) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411765419) (lf 9371972933313251541088) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187977) (lf 100059182333963) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 8412697168098940895260) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1144034160575987764) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 1103492969312894996) (lf 2007251) (lf 2007251))) (node (node (lf 1777813) (lf 136347495333895) (lf 1777813) (lf 1777813)) (node (lf 11732696719070564040734) (lf 981890277923356712) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305037) (lf 8634031095177303195712) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 1103512763877933126) (lf 3514795) (lf 3514795))) (node (node (lf 1581201) (lf 1035945568885194763) (lf 1581201) (lf 1581201)) (node (lf 14564335753) (lf 7822239236948668891180) (lf 14564335753) (lf 14564335753)) (node (lf 15504007331) (lf 9150566961834990714964) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 6272586616372495335436) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 909828289194442764) (lf 155659)) (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128657491853515) (lf 9371810775139363586092) (lf 128657491853515) (lf 128657491853515)) (node (lf 6912794663) (lf 9372026969911710318676) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 1071957877524906022) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1035913683047710748) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1144014369366392884) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324327) (lf 9150666053121420951658) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 94567060111404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8855491083462813499420) (lf 1466515) (lf 1466515)) (node (lf 1549304248956297302) (lf 1144046255204073524) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 7986798679) (lf 1103492970386636836) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 954868679756480523) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021443) (lf 1035945568885194792) (lf 55531042021443) (lf 55531042021443)) (node (lf 105785658228184424395685918) (lf 8486511185782886891584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3359067) (lf 8191246162823429537812) (lf 1597603)) (node (lf 56628540153895) (lf 1053968765702455398) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 8634031084182186917932) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 9150611998930776129622) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 774704906874748956) (lf 7969885249331675054128) (lf 253969)) (node (lf 3288719399) (lf 8412580074508629049372) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1035940071326974004) (lf 48933972369429) (lf 48933972369429)) (node (lf 1080995317913796782) (lf 1103500665089097736) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832446984211) (lf 1053936877918584843) (lf 47832446984211) (lf 47832446984211)) (node (lf 828762948696850582) (lf 1080958476085461032) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1843417) (lf 9150548930943806783542) (lf 1843417) (lf 1843417)) (node (lf 136905708437720) (lf 1103496269324222506) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14832345229) (lf 1144019867529101376) (lf 14832345229) (lf 14832345229)) (node (lf 15369674949) (lf 1080989262411497512) (lf 15369674949) (lf 15369674949)) (node (lf 1843297) (lf 9371999937318829768768) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 7305703361494888349704) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 8191327228716233981974) (lf 13221568645)) (node (lf 3288670247) (lf 864776894657396764) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 9150566939844758159404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076801099) (lf 8855473103149164445786) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95668115996806) (lf 1035913685262712860) (lf 7969903274725300846660) (lf 95668115996806)) (node (lf 1450033) (lf 8634031075386093895708) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1026938369496236084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 1103500665357533196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237141) (lf 119855827861556) (lf 1237141) (lf 1237141)) (node (lf 11946770586) (lf 864791188308672552) (lf 11946770586) (lf 11946770586)) (node (lf 122610245001371) (lf 8043699256020504772672) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114775774) (lf 134704671424600) (lf 17114775774) (lf 17114775774))) (node (node (lf 1302685) (lf 1035944469373550603) (lf 1302685) (lf 1302685)) (node (lf 15503909063) (lf 954857684640104492) (lf 15503909063) (lf 15503909063)) (node (lf 7181475939) (lf 9150621000632472748108) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3285391) (lf 972878685588357156) (lf 1630343)) (node (lf 11745452195) (lf 8043555121041219354652) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502292496) (lf 9150638997438796218412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071986469458493610) (lf 8855491120846208843872) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1712273) (lf 116553870016523) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 9150566931048665137180) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 1080987063388209204) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 1103472078725873686) (lf 2023603) (lf 2023603))) (node (node (lf 1515657) (lf 139647037456436) (lf 1515657) (lf 1515657)) (node (lf 1597507) (lf 1053947873035026472) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 8043744292016778559552) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 1103512764146368586) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880251736208) (lf 1080981565829988363) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 118760544960648) (lf 8412535047308448284716) (lf 118760544960648) (lf 118760544960648)) (node (lf 1876069) (lf 8634085149367948017748) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7674539165976971395084) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 7969876222341210996748) (lf 548883)) (node (lf 55528357437477) (lf 1053965465221333003) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 8265060173910305767468) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 8486484176279750525014) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3359103) (lf 1071947978161766438) (lf 112710479126669)) (node (lf 130303739125901) (lf 1144000075715215388) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 981890277923356724) (lf 5839151123) (lf 5839151123)) (node (lf 110621361578709332299202606) (lf 1103458883646619656) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801122309) (lf 918828887084204043) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 9372026939125384740892) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 8486367065097252634678) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130791) (lf 1103512761596231716) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 981890277923356683) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 1008926169741606952) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202833862871) (lf 9371954901322555981888) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162391) (lf 7969732104954111623176) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8191093041535610290198) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1117019159478976523) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 8043744281021662281772) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121098343) (lf 9371981935014948159574) (lf 8121098343) (lf 8121098343))) (node (node (lf 385035) (lf 819740903148535836) (lf 972885284000301124) (lf 385035)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 1144026463994478644) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1974385) (lf 1103464381473275916) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 1144008871808172039) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986675685179542) (lf 105557411659816) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 8412724203990356328502) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 1103489672657010736) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 1035940071326973963) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1080990361923141672) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556818512) (lf 7896161338824648720460) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260711) (lf 909828288926007304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 7969876230037792391194) (lf 11074183301)) (node (lf 2751766537) (lf 1008892084880736284) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 8634085127377715462188) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098570) (lf 9150639022727563657306) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 8781650096957661364312) (lf 5435957261)) (node (lf 62125695672361) (lf 8043744272225569259548) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 1117010363385823284) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1103472078591655956) (lf 974931) (lf 974931))) (node (node (lf 1237129) (lf 125353386082356) (lf 1237129) (lf 1237129)) (node (lf 434221) (lf 1008906378532012072) (lf 434221) (lf 434221)) (node (lf 999920078253801626) (lf 8855355995265201438784) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 1103490773510832196) (lf 3195139) (lf 3195139))) (node (node (lf 1843359) (lf 1117009264881107028) (lf 1843359) (lf 1843359)) (node (lf 14564253893) (lf 1026915279751774252) (lf 14564253893) (lf 14564253893)) (node (lf 7181459523) (lf 8265105231896812109908) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 7453151215494289850380) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 828759099599880230) (lf 9740061023700435124228)) (node (lf 1053937981860438178) (lf 8633850931400998748188) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15101206733) (lf 9372062976718496792620) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 8855473108646722584676) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 119852807553035) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 8855446047466539712540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8191327264458147414166) (lf 1053967664244621364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019663920054450) (lf 1103489670912180246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972878684649324680) (lf 963870384875814966) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6644359235) (lf 963882476215304232) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701915) (lf 8634040102376557953088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 1103512765488545886) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 1144031961552699403) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 9150404810258172526636) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307497681093) (lf 8486529211176512684116) (lf 130307497681093) (lf 130307497681093)) (node (lf 3260743) (lf 6125057699778824273932) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 8191327223218675843084) (lf 1204357)) (node (lf 125905692565667) (lf 1144037459715145824) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104516) (lf 8855355984270085161004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 135805726941351) (lf 8412724221582542372950) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552835717) (lf 3473791) (lf 8781623047872106397734) (lf 112711552835717)) (node (lf 130303739076749) (lf 8412535038512355262492) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1053947873035026484) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735783) (lf 1103473177297993736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 981879282806915083) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 864785690750451752) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885015) (lf 8043699250522946633782) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 1103490771497566246) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279038238836817932) (lf 1026926274868150283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14295802051) (lf 1117012562409111592) (lf 14295802051) (lf 14295802051)) (node (lf 122610245099679) (lf 9150611986836148224064) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293463) (lf 828753600028393480) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 7305658333195195957270) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1117021358502264843) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 8634040091381441675308) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584129065) (lf 9372026971011221946454) (lf 7584129065) (lf 7584129065))) (node (node (lf 647215) (lf 918820090991050763) (lf 972888582535184458) (lf 647215)) (node (lf 7449600047) (lf 8486421093999130017820) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 1026937269984591924) (lf 121510330785989) (lf 121510330785989)) (node (lf 7583965233) (lf 1103475376589717516) (lf 7583965233) (lf 7583965233))) (node (node (lf 12282224791) (lf 105557411659787) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 119852807651368) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 9150620988537844842550) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2089087) (lf 1103500667773452336) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 1144026463994478603) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 1117021358502264872) (lf 1630279) (lf 1630279)) (node (lf 15101321433) (lf 9150539935839179931724) (lf 15101321433) (lf 15101321433)) (node (lf 3195179) (lf 8191246156226359771144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3359083) (lf 7305658340891777351716) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8486529189186280128556) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164155175485482) (lf 9372063002007264231514) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 94560953106443) (lf 9731940489) (lf 9731940489)) (node (lf 62125695639569) (lf 8634040082585348653084) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232641372183) (lf 1035947767908483124) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 134702523645972) (lf 679987) (lf 679987))) (node (node (lf 14563860617) (lf 128651921014836) (lf 14563860617) (lf 14563860617)) (node (lf 69823216672815) (lf 1116992771199516712) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 8043735284817523802176) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 1103512763743715396) (lf 3293443) (lf 3293443))) (node (node (lf 1843357) (lf 1008923973335646294) (lf 1843357) (lf 1843357)) (node (lf 14564253833) (lf 1116987273641361452) (lf 14564253833) (lf 14564253833)) (node (lf 15369789635) (lf 8855401042256591503444) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8781316788803793485836) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1187977) (lf 3424627) (lf 8191147093527231856678) (lf 1187977)) (node (lf 26941055131661) (lf 819740897712701468) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 963870381587218484) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177901) (lf 9150666049822886068324) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 125351036780555) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8634103132980131954716) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1053968763756265524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1103489671180615706) (lf 2023543) (lf 2023543))) (node (node (lf 10404368998033136959498) (lf 1008906378532012043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 1026937269984591912) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 8265123235300205346880) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 6493884492663606050824) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1035947767908483083) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 7896071249239915102252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1099008066820260004) (lf 8634112170965712289876) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 6494001588452941152268) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 828759097855049740) (lf 286725)) (node (lf 15235080355) (lf 1117012562409111563) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 8633941012189639344172) (lf 129207314768067) (lf 129207314768067)) (node (lf 6913024071) (lf 9150639019429028773972) (lf 6913024071) (lf 6913024071))) (node (node (lf 1155085) (lf 3424633) (lf 936849888703545382) (lf 1155085)) (node (lf 3288702989) (lf 981870486713958428) (lf 3288702989) (lf 3288702989)) (node (lf 1080987069898653840) (lf 1053942375476805684) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856929895) (lf 9150666050922397696102) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 139647037456424) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8855473069064303984668) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1117021358502264884) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 134701180764196) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698127515) (lf 1144014369970962486) (lf 14698127515) (lf 14698127515)) (node (lf 8338874188302428700867) (lf 981902372551442472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451359) (lf 9150566950839874437184) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 6051207670890045292552) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3178841) (lf 6494001592850987663380) (lf 1597575)) (node (lf 125355399856260) (lf 1080989262411497483) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301387) (lf 8265096202707324796972) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071983720075411622) (lf 9371954913417183887446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828892453732493) (lf 136348502523915) (lf 936849889374634032) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 7896071240443822080028) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 963882476215304244) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485231) (lf 1103490769484300296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 1035922481355735084) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 1008900880973791272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777877) (lf 8412679167994082541622) (lf 1777877) (lf 1777877)) (node (lf 9372063017957162926262) (lf 1103478677137915946) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 121506572230797) (lf 1080969471201902603) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 1117015860944044072) (lf 14295867589) (lf 14295867589)) (node (lf 1144037465621479582) (lf 9371981922920320254016) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7969786155846221561878) (lf 9463472261)) (node (lf 22542605918217) (lf 774704900767809564) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 8486484153190006341676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361844068073512) (lf 8855464095949909688410) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 1302663) (lf 1008892084880637963) (lf 999907975236206654) (lf 1302663)) (node (lf 16040452267) (lf 8043735265026314502172) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1144030862041055284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1103490769752735756) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 117656804573236) (lf 118209782145171) (lf 118209782145171)) (node (lf 1458330) (lf 131948911951912) (lf 1458330) (lf 1458330)) (node (lf 121510733373595) (lf 9372062982216054931510) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388959) (lf 134703463465030) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671579287) (lf 1026937272333533268) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 819749693805723692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976714764496) (lf 9150593979034708475980) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522861) (lf 6124985642184786214924) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3539307) (lf 7453250307880231714852) (lf 1122439)) (node (lf 11611234467) (lf 7527046286976412385308) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434573) (lf 8855473077860397006892) (lf 62127843434573) (lf 62127843434573)) (node (lf 129207851638955) (lf 8855473106447699329120) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 105562176487464) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 8486484144393913319452) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1026943867054456884) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 1103496267847827476) (lf 2007219) (lf 2007219))) (node (node (lf 12416360585) (lf 136348502523956) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 1008911876090232872) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 8855392024062220468288) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 1103496271471706186) (lf 3547567) (lf 3547567))) (node (node (lf 1843345) (lf 1053959969609433174) (lf 1843345) (lf 1843345)) (node (lf 118761216065732) (lf 7896026213243641315372) (lf 118761216065732) (lf 118761216065732)) (node (lf 15772442819) (lf 9371927890719907987540) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 6493947545257412608012) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 936849886958714892) (lf 286731)) (node (lf 1351717) (lf 1026943867054456843) (lf 1351717) (lf 1351717)) (node (lf 1053962173263995074) (lf 7822338316140471222316) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 56631493189671) (lf 9372062998708729348180) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 891803990382592038) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 1053928081825628188) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 918839882200645684) (lf 5704933443) (lf 5704933443)) (node (lf 69826438324303) (lf 9372026982006338224234) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 94561490010123) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9150638988642703196188) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956297300) (lf 1144050653250650164) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 7986798647) (lf 1103496268921569316) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 963875882433953856) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1080981565829988392) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195735) (lf 8634085138372831739968) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 6125057697579801018376) (lf 3227925) (lf 3227925)))) (node (node (node (lf 873787397950718084) (lf 3391835) (lf 8191327227616722354196) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 1053968763756265483) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871749) (lf 8855392013067104190508) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584145509) (lf 9371972927815693402198) (lf 7584145509) (lf 7584145509))) (node (node (lf 385041) (lf 774704900767711243) (lf 118759604551742) (lf 385041)) (node (lf 4228259887) (lf 8486367050803601473564) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 1053954470104891444) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144046262788374702) (lf 1103503963624030216) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10256632915856606773254) (lf 1080958476085461003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986675685277862) (lf 1116987273641295912) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711950553) (lf 9371909859828724056118) (lf 16711950553) (lf 16711950553)) (node (lf 136905708437688) (lf 1103500667370799146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572181645) (lf 1144019866924613643) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 1117018059967332392) (lf 14295801989) (lf 14295801989)) (node (lf 53332690018385) (lf 9150666030031676768320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 7969786148149640167432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 828753601236353050) (lf 10000375941)) (node (lf 2751782921) (lf 954848888546983964) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 9371927868729675431980) (lf 5436465227) (lf 5436465227)) (node (lf 61030076801067) (lf 9150621008329054142554) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187857) (lf 1035913683047514123) (lf 8191327255104513048646) (lf 1187857)) (node (lf 26941189365801) (lf 8855392004271011168284) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834291348) (lf 1035945568885194804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507124760752) (lf 1103503963892465676) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659209) (lf 119852807651339) (lf 10134659209) (lf 10134659209)) (node (lf 532533) (lf 918834384642424872) (lf 532533) (lf 532533)) (node (lf 120410684874907) (lf 8265060184905422045248) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114710238) (lf 134705074077790) (lf 17114710238) (lf 17114710238))) (node (node (lf 12953313437) (lf 1053958868151468043) (lf 12953313437) (lf 12953313437)) (node (lf 127008023044291) (lf 963864884029063212) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778806339) (lf 9150666036628746534988) (lf 6778806339) (lf 6778806339)) (node (lf 3326257) (lf 666609714825691148) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1071957877390688292) (lf 1122313)) (node (lf 129204361715875) (lf 8264916049926136627228) (lf 129204361715875) (lf 129204361715875)) (node (lf 12396716465226540220432) (lf 9371999926323713490988) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1062978719843958954) (lf 9150639026026098540640) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14027202705) (lf 117656804573224) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 8412724189696705167388) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 1117015860944044084) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 1103473178237517846) (lf 1859795) (lf 1859795))) (node (node (lf 1777801) (lf 139646432870411) (lf 1777801) (lf 1777801)) (node (lf 4765294659) (lf 1080969471201902632) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 8265105220901695832128) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227913) (lf 1103512764549021776) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 118761216065672) (lf 8486322023603420708908) (lf 118761216065672) (lf 118761216065672)) (node (lf 6778806341) (lf 8855446078252865290324) (lf 6778806341) (lf 6778806341)) (node (lf 3162439) (lf 7969687071156861091852) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3375445) (lf 7969903243938975268876) (lf 548899)) (node (lf 55528894308389) (lf 1080987064931844192) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 8412634126500250615852) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 8855419057754612645974) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3383707) (lf 7969885243834116915238) (lf 112711552868493)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1008911876090232884) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 1103463281693196296) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 954857688062918700) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307680295) (lf 9372062967922403770396) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 8633941017687197483062) (lf 14564384981) (lf 14564384981)) (node (lf 16712130775) (lf 1103478676869480486) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378261) (lf 1008911878707740736) (lf 1946378261) (lf 1946378261)) (node (lf 11953940561512599404548) (lf 1026940568519524392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025162911) (lf 8486529200181396406336) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 8191093033839028895752) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 6494001593950499291158) (lf 2483101701)) (node (lf 127005875298467) (lf 1144040758250029158) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 8265105209906579554348) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584145449) (lf 8855491115348650704982) (lf 7584145449) (lf 7584145449))) (node (node (lf 647179) (lf 819740897712504843) (lf 999907981276201030) (lf 647179)) (node (lf 7449468971) (lf 9371810766343270563868) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 963886874261880884) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7584211025) (lf 1103466580496564236) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671546515) (lf 1144008871808172043) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 112155286732840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275530) (lf 9150593966940080570422) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 1103490772168654896) (lf 2007261) (lf 2007261))) (node (node (lf 4228112411) (lf 1053954470104891403) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1117019159478976552) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556769360) (lf 8265096220299510841420) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309863) (lf 972878683709308936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 8191327230915257237530) (lf 13221666949)) (node (lf 3288670217) (lf 1026906483658653724) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 8855446056262632734764) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098538) (lf 9371999951612480929882) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473609) (lf 1116978477548142603) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 8265105201110486532124) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1144031961552699444) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1103473178103300116) (lf 974899) (lf 974899))) (node (node (lf 1515671) (lf 125351036878859) (lf 1515671) (lf 1515671)) (node (lf 434205) (lf 1026920777309929512) (lf 434205) (lf 434205)) (node (lf 990912328639266970) (lf 9150503900445091135552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 1103496271069052996) (lf 3227907) (lf 3227907))) (node (node (lf 15101075615) (lf 1144030862645379156) (lf 15101075615) (lf 15101075615)) (node (lf 13356277897) (lf 1035922479140732972) (lf 13356277897) (lf 13356277897)) (node (lf 7181459491) (lf 8412679184486756958292) (lf 7181459491) (lf 7181459491)) (node (lf 3424567) (lf 7674512144379207122956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292462395396) (lf 3482023) (lf 792724798043455526) (lf 1188972292462395396)) (node (lf 1417261) (lf 8855211860285916020764) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 864791188308672564) (lf 16174948557) (lf 16174948557)) (node (lf 15906726061) (lf 9150621013826612281444) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 123154362794024) (lf 3422724115) (lf 3422724115)) (node (lf 1080961229026328720) (lf 9150593952646429409308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571222) (lf 1080989262411497524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040053) (lf 1103500666028621846) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 963870381587218443) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1117004865827602472) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034719) (lf 8855401031261475225664) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 1008926169741606923) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 9371765739143089799212) (lf 58829979639883) (lf 58829979639883)) (node (lf 125909316706469) (lf 8855464092651374805076) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 828752500785184780) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8191029990041315360788) (lf 1335429)) (node (lf 125905692565637) (lf 1144037459110920203) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104460) (lf 9150503889449974857772) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407143297191) (lf 8486511197877514797142) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3506559) (lf 999900283755282474) (lf 112711552966797)) (node (lf 792728653582860428) (lf 8855256896282189807644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 1080969471201902644) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 1103478674856214536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 1008900883591462956) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 918828887084204072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 9150503894947532996662) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 1103496269055787046) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537361557) (lf 1035933476472012864) (lf 10537361557) (lf 10537361557)) (node (lf 15369543875) (lf 1144034160575987752) (lf 15369543875) (lf 15369543875)) (node (lf 140202699612319) (lf 9371972915721065496640) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 747672309095251976) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7969741119849947774998) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1144042956669141003) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8855401020266358947884) (lf 121509793800333) (lf 121509793800333)) (node (lf 8120999977) (lf 9372062999808240975958) (lf 8120999977) (lf 8120999977))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 972891881070067792) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8633995046589074866204) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1035944469373550644) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792661942320) (lf 1103478675124649996) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14429708439) (lf 112159246352436) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 123151745187880) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 9371981917422762115126) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 69826438225983) (lf 1103503966308384816) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 963886877550231636) (lf 6375858207) (lf 6375858207)) (node (lf 12027664488512300269574) (lf 1144042956669141032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15101321425) (lf 8265105227498765598796) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 8191327221019652587528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3391851) (lf 7969741127546529169444) (lf 73735)) (node (lf 10994736874783114616842) (lf 1144000075715117084) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731143) (lf 8634103141776224976940) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245323) (lf 8486529217773582450784) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187981) (lf 9060122664) (lf 1187981) (lf 1187981)) (node (lf 91880723694654925561987088) (lf 8855401011470265925660) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 1053962166686400564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1666396739890462770) (lf 134700107022356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139159) (lf 128649974415371) (lf 14564139159) (lf 14564139159)) (node (lf 11732417495893667069982) (lf 918839882200645672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 8265096213702441074752) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 1103496271203270726) (lf 3318163) (lf 3318163))) (node (node (lf 12953297041) (lf 1008923970718318603) (lf 12953297041) (lf 12953297041)) (node (lf 14564335813) (lf 1144008871808237612) (lf 14564335813) (lf 14564335813)) (node (lf 15369789603) (lf 9150548947436481200212) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 5682272791614206427148) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 3506547) (lf 101166210334758) (lf 106507)) (node (lf 3020251173) (lf 864776894657495068) (lf 3020251173) (lf 3020251173)) (node (lf 132505178579089) (lf 981884780365135924) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 9372026978707803340900) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 126452897726504) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 8855464061865049227292) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1080990361923141684) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 1103500666297057306) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671595675) (lf 1035927978913873974) (lf 10671595675) (lf 10671595675)) (node (lf 13624729795) (lf 1035944469373550632) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701855) (lf 8412697187890150195264) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 7674476113383164837896) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 1053962166686400523) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 8043645201829859950636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1099004218327990436) (lf 8855473099850629562452) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 828753600296828940) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p41445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb2889c5bd222517f637c85fc847701ac11d424380d6090a11fc06b047d08f6035823c848301ac12044c98df613220a5c069029517ee37c85fa8c071be430145ff8df217fa300c6f90c01133e37d84ce89971bec26544c78df6131a266c6fb09991cbe37b872e8e631bdc39852258e2a44e286cc06b21b1488e2f3802ea44310f42e1521f8cfe1cea8eec277232947360db8063063647322c2c5bf220d16062c091a9026a16143ce87df06c916062c1858123ba0d921e8c06d07a1487633b82a2a4371a643a747df907e1f7a400c7e11001486623b84428f43223c3d047b780fe034c142803d01151d7600c875d0f6d485e01583baa42b07243d7521383860332908c02d0775483e0fd8226a41b04e4086520b827e13e28f3c3cd09f11e1616386b2817f1e1405f47af81de03323ccc7af011d1e4643687908f07017c05f805f0f0622043cc91e7025d482635d846ea40f120436852058592480e07680cca403020c8d451ff81d603328fec7ef0ed547ee1b983fea2fb0acc8be47fd91221ff23bfc2bf019901d602f80bf0efe223c3b58075000e08aa8fcc2ef019947de02f91f6a33702fc8cd81308fe702fc3bf8783111e22043b587f323ef01cc00483be978703848fa4bbb976a2eec3468bc2a3eb01ac16080cca3e70c6c8c551f18066023a8f7c76f0f7d47b602f83c0a3d7203423751e9858e18a435947898f1202fa1ffc65107fd479e18a823aa3cb1dbc40851e38efe02fa115c22b046147768ee80be90f7224c43d86dea3c3017c123803700e1477e3b787caa33f017c01c807286c706cc06180cb0e7e1a541b186b506ce0be28c5c05f233e20fc3db822f0026001c8c5519f80be1dcc3ce919ea3bb1e143eec86d0fb91f0641f87c0a3b70b0c35947e991021fa28ecc1fd05451fe63f087f88f5f1ebc05f51d780a20a448eac1fd04411e063c080bea3a70b0c36451d180be03440458073239f1dbc3bd51cd81f204ba8e5c4930ae614e28e4c5731cc921d60358874a38f1234259425b8106096a8e2c8150fc21df28d3c0e1052e469a3aec83f0eb9470e160823aa3830f3427e47658eca207a43ac2c110e9448689085b2a37f2264417c893105d46f68ce87bea37716cc8dcd1210e55221e44488868f0f1e1c05f4819912620628dbc7090af61d128cac0df2329225644b889522c51e363c688910ed91d7e06e875ea36b07ec11051b3818645e23ddc88f0f7546c65ef91af869e30328d6c5bb09f146ae0fa861104691ece44087b28edf22043b751a980c202fc8cd81348ef322443bc51838dbe460c42751a780a202828d0c08300c607d48d0825d0f621ef644887bca333018c8d047af8efe223c3bb475f808e02823a9c7af0f6e1d4c3af876b0fee46628d2c783017d46668cc8074a34722043f951a183ea08c28cfc071000a04ba3adc75b017d46764408798a3371e6444087828eb71d6c3c247cd8ebe1f328ccc0090781465e3468bd6a32b06a48bc4795911e1e528bdc0710f4f02fc8bd876a8f3721b43d3475b8eb61e6c0975187a30e1eba8c9c1b5025d464644787ae8f4722443d147ef911e1fba8c7c0c305e546363cd886d0f69462e097807123131e548c3c88f0ed54616448878ca307225c43c51818ebe1eda8bfc89910bf224c42f422b8f6e02fc3af87868447088c00f822aa2fb07d4117517b911e1dfa8bcc04f014121d60fd823a8ec71d8c43a5177804200b4110517588c6110a8b9c4ff0e5545c634e874aa2df1c9419c8141060e0cc23ecc6fb074e15a426347678ece1f628b6c205040e1bd28b5c22d207d1cb637b85250e5945a625a9167903e1cac3b2c76511151da63b48894a2cb050419951638dfe1d123b4c76911061caa8b0c7190dee0cec398515f8dfe1caa8aec201005d456e2d9848b108e456640d84b4a2af014411251558e161d123e9c8970fa5454e2498538a2a31bec24b85170ad6048c264514f980645361a78bd4a297118c364514986ae29c28a3c48d096945162af873aa2871c5c28e913890fb21f436f481b9112206a8a0c7130e9544fe02a8224a27b205c416c897105944ee07582f2a2731bdc39651378a7244d636f8831111221f2410c897104144ce1a38349061609d2898c5eb0de944be17882e9019917ae014802b0bd544b6105912b858e09d2894c2c504e9449e2b4867f0766110a892c6750abe101422151238b6244864438889108d447e37c85fb0e72131a88ec70b06b60c7a88dc48b096544660ff81fd0695445e27884eb021944561bf8408a2271394883511186fe1042887c1cb09e21692000c009000a000422884d7077e04c4886c7f5221721b43cd5109838a441c38e85a6840307fc10086f4a05f1b24368902d8586033280fd02f203e135c8165107838a169241bc88f106d44162b2844ca207030406381ec8e6714ac39951018d061cea87fc6f70e6543f637b87130e6143ee06581ec89f70b0c35844f589f61bac27a45c38b861cea87bc37921ed43e60e285bf0b4d43de2128408a1eb1a0c879c6e521e315b439d50ef87ea1962428c89310a143b637290eb8d0643a62b2873aa1cf0fd429e50e589060332871c88321c3225c44a50df8216064286ec6ef0dd618a431182c90475388e86e8def0a06388a86ec5050a0e377286dc7050e55127624d849d005d436610182c50485435e2b984930a6d) (q (ReplayFast.packedGroup 6 0x164432f93090aa1197e98389b5260a27349638a130b224c2c98687490cbe4be2986c08500fe1b8437e871d0e26279451a85030e5622144028421071e2884339873aa61702140418a2f0e9e1a1432c8861110e1d3437e871d0e26279451a85030e554c1e9638a130b2228c43a686e10e264c1c51a53098dd61d32982d2c7142628c424c93050e2628d431d8a210a3e0eb426353078e7619fc31d8a20a60b4b1c50985910e994c0632f873aa5fb4b1c50992f10102021495f853b0a7a27342b884890926279438e851109e6171c1e984c6a5e30204042855b0ac627f495f89cca5a709ac33552c7a5a6020404292f1145e4b1c39d86fb0dce1be44ad89cd14420d5c96c88cf10ca0d1c41a8187257e27f2963d2d3258e020404292fd10ca202c41a930113fa14ec981c5710e994c06042807f0ac2157c46789b506a60d64972841f134224a4518846325ff0bb436852fda5e228bc963808501064b8297dc5db0bf94bc697892d325f31cec373895b06aa24a497bc26b06894bd61a989a0a5e34b1c3a5869914624bc4979d2ed119d4bc604080850ad615842b689cd13fa26d495f92e525df202441952ed86ae256a969d2d314624bae33e92d6a5c707f413a52d3a58e4b4c97152e98cea19fc51792e7a5b22882972c08500fe4b42971c08501064b745108673145e4b8632c92df8d0a1d2a96ed2d925b728bc33b92d6a5b3021404192c0a5a7021403f886510164b4c34192d792524b561aa895aa59f221c43052c7a58e1c744f28713146a141437e86ed0102021403f8347259e27f40c388cf0e562214402885f258628c41ac89290d064b4e4da92d188d6107a967c50525954b360c38346a58f1c744f28713146a141437e86e10dda020496389fd2597472c964d2c510614b1e4f283470e76061c2ae88cf139a122c3958885103212d4089895aa58b221c39552c3810a020c33c8671144228bc960c5cd0cb54afe246853ca57b018c3fb91a3230246940078230a577037c06652b9803a088295bc55f0aad4ad602980a2a5671034208837922094ac602a8226a4b703b492d52af8ef21fc2804c0d901a2035c80452ad84ae4aae1b992a987824a9e8fe8070a54b071490152a38df2089a950c03901ae095c038529f8bc219a294ec0d3083200fc047529b80720f0494cd1fd00e54a5e02380a2a52b1a0c22552938a96437a948c5e10d5d4a3e35b86090d214a3638e874aa51706ec18d812ea513035401f841b011d4936339924c866b0acc0fa831b06694a1e01b8070a44717a49115285805603fc08083d10c37185430d86f4a50715a4940c6fb0e7549fe2b5873aa4fb0f441f5522b863647348c6822e85370a6c915527b89aa04c293cc86924ef20c429b51bda37a098219ac33504c149d62468536a3c307c48f09187045d49ce1aa8116a4e31c742ca874ca4df00cc20d926d80e649ae8e7808ca4d319d433752678bb617ea932c6710d3219b2931c2c305e5484e0349212a4c31b1c39d525f856e469292ec53302f9496e2df81eca4af0ad43d087bb24ae004c13052598cf61cea92bc1b702f1495628984970fb1494e1b783bea4a303ec0a5524f8462005c1e0524d8bb619ba925c6710cdd49263d0817aa48b1e3c3bc9244a48f106c0465245822e0d540455243805a089a920c131247f463411a523d826210ee8858758835f038c0d7843b014548ee37b873aa473137409a51eb909a47aa91bc4b1023148d688c8220a46720fc34947918f221d62918c37707a148be268860507a10a7614e873aa343035c8d04335866a1efa916c36f078148ae21e80a4a4131c743a451fb8cee0a828f8c4770da147b633a873aa3c7022c449877aa3a347bc038437d835a1cea1bdc37d06f61bd28d5c1b91099468635d845508dd225e38e85950e91224e3b780709123212c2d843358f6645f2196c32d0dda0cd23c1c06b0f0516060df858086c711841b1479980fe1e62115c0630455223e06d92088ea701943a9488981b211b21ffc08507fd220604291fa90ff01948d5487d80fe474243cc06d0f5d21de22891ec90e301fc8f8486f85664682399c6f70e6501c602f807080ef017c03b407380be01ca03cc05f00f105e60408178845f018c117408f80fe023a12ec08304b905ee040817a82fb02040be43c380ca0f0a1e0c0650781022e03f808a87fb02141fe43bf80ca0efa1e3c065078d0f1603283c4846b018c11a423180c608c2119c063046504d6030813482630184098413380c204ca097c061025d0fee04283fa811b01fc046486d88d61072130c08304c1097e041825e90d3222443e48579112215a412c88910491f5e44487d690a722244294805912620123e2c8930f891eae44987aa8eaf22043ab478f91021e3a426c88f23c51d4644787508ff7223c43447e3911e1fea3e3c7e30f8d212e426884a906b213441a481f909a207a405c84d1015218e43b8862901321dc4044761912e1d8242ec89710b91f863f0887090b71f8442d48418fc22102415c7e1105520563f088148fdb1f843f6483f907e21ba42cc83f10b11eb641f87ac907b21b441e482990da20a23aac8910ea91f9e44887e68dbf21fc36f476190f21b7a00cc76100311d663ac80188eaf1d5c00c47558eaa00623a8c751003148a60db82b506bd45f6031917ca32703e40309192a38701ac8e152278e2a) (ReplayFast.packedGroup 6 0x4d3e2dc81ad03d9466e030919aa69b47bc12d534b80b200ba9a4c1f30502096a9a3c5e3268b1c8c37a534385d61a0c04b82a2a6830aac0f9827904b94cfe22f860907814cf635d82e2a677071c081814aa6730b0417b531d8cae4bce12c8344a5d720d444f883310c61a2432a92e98da61d0217dc0e101490bd617d80c505e94b6e1828344a2b7456c961d2c3169218f467c52c38c8218ec5a0515b9a162d1c31f8cf6a19b028c1514a39882a16c251ad0e10e8128c619f852921fd28be280915a944321142d94a138916140425a49fd8a0215ec8db89e58b66212c44f49cd9036226a4dac5630e7524a62b184c68cbf127c2a9419d833a4bca29fc6890e850676494819d10ca14fc9618a308a7f067443289290a7e28e4042808325b506760ce8a130ace4bac51789fd0102021403f880b106a4afc4e6865f0fb2131c4da8389084124a60ce8a130ace4c720ced2eb145e27f429f8a390102021489288311066206c40488631252273424690cd25d228840ce8a35228644e44f286e90a024cde2fd838909654ba651789fd010a020429f8a39224a20cc4048863219a24a44e6807f263a15b498989b4a19b4b0c9748a3125ca26d2494c085010214fc51c8a2f13fa4494419886325d6067451a86f70ad624a486683ad098e1bbc2fd52eb833a14c451a52d789321f62517c19d146a158437b873b145e288434092d6945f4bac51885610a7e28e4042808325ae19dc3418a2f136a4284432880b033a28d4042807f25ca10845098389071e273429593358932131a975c56125d54b6e85092daa5d7067451a86f725d61cea999c6710e754cc619f8730a65f1bac89c53298d021cea96ac6790da124a651092d9145e4b5449493278cee1cea98ec19d247628d298ac5750b6524062ae8499099106760ce890114414c4e1c78420a5e3122c96ec8190965233e24c84cc833b233c442885f033a433629f8a39010a020c33c8673219a28c20cec8cf110a20bc0ce8a1325e2401637c873a833b233c442885f105e20140ce9327139a4c4c96e89b507124014042807f083e17ec2e49314a5bb4c4c1c48085119e22144178081033a4c9c4e692bf13fa4014283888b1096157c96a892925e6027c96e5313810a233c442882f0102067499389cd257e27f480285071106438442f88190a7e28e404184b309121b6499489b5263a4c4a996c18703614c762af86ff0bb610142a8931d0cd14cae3428740a653233c4428805010a01fc21053278a7e28e404080850cbe44944fe855d075a1332992c2c90d654c8e39284fca2e71c9419848cf8a7e28e437f9173119d401629f8a39010a020c33f86790ce626d45188a2f25ca401485048cf919e284c0ce853f14721bfc39585070a0a27344f283ad25eb125c26548cfa5ea07744675321875a133a98fc0eb0b8e0714817531d8d0a15c43a052f583d24bd298dc81b09654c66431865aa62f125c26449018c7e24024d0c3b30c01256e392814106610676979819d1426256c1a789a0a23f09ac1a550cd945e42863448658a02b176c3345001868e0e06373873a833b0e044e68507021e4c2c087819d070227342839001262e27f4042807f010616c42b89015110a201440c885f096a1b6420f865b136a28bc82ac55f080a154280ac53f14720e044e690138a0e457a802c85d1005400698b89fd0a7e28e4244849f096a27947f1c8190af6260642285b08703048c979419d833a27341c0850513ca454497948a5875a447a1c0c19d139a1bec29f8a39114a01fc041838120aa27f485085710af6279480a855d0932154c2a8805709860de407e802f219a4014104820b04061bd48008725202626040a6831b1fc5433602b81a50862405e06f80a2a02b2294040808500fe020c80b851320294286231853f14721bfc98c872aa0ab14fc51c86ff010202142ba92c90a75405685090cd202a4154263804f034a153c24e90df04ce46ca80bc08100fe13042ae85690ad6405482a804f014603f40618190870306744e68463010a01fc1c4931b07e20f9c0248381098e1f642ae856b222a405c06e80a287030e0424b83d0a637067429389cca6332214441885f21c21d0434286b714624b0c36451258aea14ea32fc081010a122424c865e833b118c08780850106141c98b89fd033a211440c885f096a12e436c838922494c5e0408085257e12348acd1591061449698a89b5224a4c4a98ac389010a020c235838f1462196c510867924ce28ba989c65b145d067628385b30a7e28e42bd89e50aea27f428386ff033a4c46442872aa43f157c3d5c6f9243d067624f8571021e020403f87ab033a233c987c561261b061c2a9530b908a211c40c8887096a1b5439552f98bbe177401752e78a0e12cc1c492dd889a118c2db52c78932154229fc53f1066218c98592c725f21cec51786f925cd4b1e29f883310c64b1c96e8a20a58f4b1c509868112520d641a888cf1343078c4d0530ba58e284c2b392f2a5fb02140418658a3f30b9c8fc52ed8dc21cea32fc53d13f914fe9638a130a7e4c2497688cf0cbe4b1c509853f114a4c2c3a486e125f94c2e35081e0a60f1a8406641e183c2074406652fd8cbe4b1c509853f25e21cec97e867d13fa24a42a98359030e233a982c123099114fe04080850ae216442ca89fd13ca124c29f465fa58e284c97892fd13fa))) (q (ReplayFast.packedGroup 6 0x5356193823ea9a70da40f654d183f608faa67c40924994b3e967872aa99b176c33985fca997035c3a954c98de60ccaa63c36f0785531607180a6a5530b1c33286ac8ea74aa43a947c383ea1f0aa61c055025153061c79360a97f0d5c1ac8bdca97b158c26454bb8e1a1c0c3848e8aa9731c8ca5bc5d90c4552d607382f8a3c700cc8f1529781ba4a5aa59c4990aa552c62f2802ea95f0dc420a83faa253080c89451e381a2478aa56c54d0b4d52aea5594ad14c2085c53854ad8426085454554ab948e295c10c8a48a9530bcc33e82f8a94f159ca3154a583f6090aa51c26b05415286160823ca93f014c050549da936270c28289bea937141c28189dca933068405154978cfe525637c90e8a927123496e47698ed21d02a48c5bb291f14cc2d2548d8a9a0642a45c2210c01522606480c105ed521e47588a90226237aa42c6eb0de60cdaa41c06902e952060de84dd026151fe1a882e085bf0d4c16f547d8abe1122a3dc06d003600949518f0aa8f31c9419b54778aca4962a3ac6ef099951ce036806b0e4218a2a38c72109f951be142808ea8db01b403486ef0dd213f2a35c6ed09f951a6381872aa8cf1d94259546586ae230a8ccc2b32331478612391e093a3262c16b89d0a8c719f439d54618d461d2aa05c18727e9231638f940a83f323141ab895083ef07e40fb8760a8bf08b4482545d8bb217f2a2dc6ef0dd213e2a2cc7fd0f61515e15c91f2a8ab259ca29c35711a918ae262873a8c4f18ac3748626a8a3110439d544f8f2a04baa26c7212801512e37f8740a893101433454478d06027c22654178e36505aa22c0272879510e1b983faa6d706d49b55441a1e20642a1fc55d0e7550f633d867108154aa600b8007255150ee389872ea873104c1dd54378cf217eaa1ac03900e650ce1cb94318fce1db24b9c97311d54abe957808ca85f1c6419d872ea85b4ca41134f87849e3e1aa15c06d00ce0fbaa14c71528014a6e1b7929a91c714c44718fbd2271508e1a78942a83f085c82c4961869e25824b8c34f12e1477e8ef82e0a83b031c03680690b52507c2d3538980da01a424b84f892e7272c11689729f7b031c38b941c91c714c47de806b213601a482694231f1a4e2419e824f11c60c6c8654fbd8a62508c7de806900da412c03590411f1a1834127922511fd509e3f38394a18f25ec508822d11ed3ef6035806d2846135c84c85311f1a4e2419e8fbd11c60c6c86354258e2644e27dec06b00da093c84c4f8d80da01a40338fbf1f1a135c7de5423a7120cfca1152918c524a44315542380d214c403684f52843263c1a78946a1270d6c84953898a624e24034806d09ea01ac86090b72092422c26b87310e2a1c644f18975045a23baa0fc49f09f14e2606387312712507638985a8946b28d4421541b8e825066448889ea82f01b4035869d0c5550564739413869e237aa08c5a50e99503e2b0873aa81b3e141279026a81701ac0349409860a0cdaa03c24b048e41a2a02c6810c05500e4cf834f12b15006036806b27ff176431453fd8036009411353fb80d601a419651458d0645128fbc7710fea47da9fcc6650cce188a3a9c75304614fde37786f304194fd61828346a7e707c415d8230a7e315ac263489388da224c40853ef889e10541fd83950fd21ffa9f6c43127d70de420453e981ea06540bd53e78e3e1d2a9f2d16d04754f8e05090f101494f8629a817ca7bf06d407c8134a7bb037c0d080a0a7370e1437a486f8a9a44523e1c2b3046913b6160828f040609d216ec10709da052a16cc1bb02690b4e042865103ea0b4c115823110de1ee416c87e10d210b4e169825d0f861ef43f0878105ba1a42169c2d505a64e6c34853db869e32229ecc5190b8e1b5c87253d7a5764aca9eac661275f0e14205539d8a224e740a693aea7a7218c41953d18d3a1c6c3a453cf8e4a1bd29e6c3d107d94f2e38f874ca78f15d49e386d90daa4f2632a917f0e814f1e2ba92eb277d12be36c84af0be54f162ec85faa787202c42a53c18bb6099433553bf8aea14da9dec6870ba619529ddc683013e0a8a9dcc39f076200ba90bc01d242d4ede2948730a76b0eb41f653b3904213828b8c71b22e14ec638a872ea75f125c2ca871d09ed4eb61c793ab8dbe207c25953a98ada11229d3c6970d954e9628d84f6a6174c2c2d953a38a3e131a9d0c73905454e7e39091e6a73b158c2889316a73720fc3c3539987ea19529cbc3f50a6d4e5628a93938e2e44e29c8c3f50cb54aae95182a4911b19f4151476788ae4aaa190c70506421cac3b3888ca71f207c44590daa71b15d429c538b806601cc8e78870a7131c5c398538790d2226a9c2c6990d994e0e38b851d0e614e06162820304794dfe8c4812ea6fb0b049b8537b80a602929bcc20904161bd29bbd0d70a0a15cc9bac82f14414dce04182ab0f0d4dc60fd823ca6df03bc243536d81d60da4179536b81f2466a217c42f0e754da60759367838a033244ac89511054d9624685388daf01a436b5363893e4c329b0c5cd0be54a6694c83bea6bf46fc29c46d780da13d2192c0ed01be3f5a18ec31d0dae0c929aec41701194d6e30f8242a6b306d407c8178a6af4794237408ba39e022a91bc043246d4d563288692a6a7444488a86750cd51e36258878d00e54d4607980f91f851e363c68118887b10f4052867d090d) (q (ReplayFast.packedGroup 6 0x21f6019887ca6c7158c9d1535b8aba53a299cc20529a94c3622794aea5f70724a5652d98392523292dc56d288d44b633b93c0a02b0cfc9db4ff981ce4ce24f8c2c926b524ce1ad9154918f15849b148b7838a496a438c67925f50a6e071829a90cf034443847c78ce64052331c33f270514ee0e49292835f013c0d742938cc644b2054c7c7116e02a4338867729c102a645b87c7118e02a429d893329c201fc04180852006219c3408293144e27c47fc4933815214ec03f80850cfa19e43e3893304463fe2499c6790cfa24ca500c40d081612641bc84cc8a771f1c29d886708261ce45009067881a102c1c1930c94031f1c45b853b140226323a9c6110ea52806463886708261ce4042807f0d0219f451392d910ca202c210838f13a60d5c50088d281531f1c45b853b0152037c463906729c2219c20980a5009e029c9bd87390102021433c8355124a538c96c891d10ca20d429e92bf0912133448c54e3830e1552833c8670e721cd4042807f01061a0433e829d052a289c83389f1a5b2219440585f1084102a63e388b70a76219c20989f1081a102c01094e7138a538c05454e78cfa024c1ab88d293e3219c20989f1014a5396010840aa9c71ce4970c1870aa64586379834a926724cc10b8213124927c6463886708261ce4042807f0d0219f451392d910ca202c2108389071e274c4f880a3140353a420648c786aa231a4f8c021009e233c20749c5818a09d4016840a8a7722dc3e385710a75266616380cc926723f410c88dc8a770d5c1aa88c70a76234c33e88ae8a77219c39c8081010a01fc4cc892f0cf2249496c8865101620d4210853b07120e3c48e89331231266643387390102021403f86810cfa289c96c8865101620d4210853b07120e3c50089d312671264474c1230999231e51d867d125922de3e38867116e23a42b88933138a2024424899903c6231c23585b493bf11ac2d849c5916e24cc43392e5118e078c4cc48e98f8e23a4499c9330cee268e1a78355122124ce45b834f134523a63e388b710ce07a446392e5100e200c40d882d138a277c499916113e21d341aa88e8a2c31ce450dc187140f154c4fbc6f3068d24ce39c8081010a19dc49989cf071e4afc4ff818726c6154c4f484890a0212ca4efc8b710ce4b9440489c51092200c416846b0e72020404289df29d227c433b8a3f224a27fa4f8c3550102021449b91251239277e39c874d0dd61bb42db834709fe067c26449c5916e26624d7c6ed068926661ab835511a219dc457498d86ae26324cac35711a126361aa88ae92bf24cc4928673125924ce34086771445231e50a867706aa248245bc8670e720204042807f06aa0d5c1a788c712661a044ef8865101620d49728421083e0e2423188b729d60e3c4c68995138a257c2638489093214f44fb495f92be18ec50d49958e72171c0f1852b29c9263639c8999131a264628f85c6916f219c463835506ae0d3c499868113be219440592e510c6227441a8081010a15c445b89af0a761a243a08999132a1c242c7899093bf021404192d9214228aa45bc57110ce0d541ab834f118e24cc3408081010a01fc4328863101620d444e92e5084214ec45b868913be287a45bc8b7141e18f447c48b78ae2277c3a0944b0e161c244f8895f22c2078c45b49f193e2163c50349df83c6236a499c085010624dc45789112142219440592e503c62482463c86706aa021404188c70d0224cc4ef886511d24b824efc57101020214405883525ca14ec4908591123924ce3a688e98e361c4c0ce86351265231e1a7835710ce0204042807f0106538c32d8865101620d49728421083e118c47494eb29ce231c29e84930e9a1c744ef54eb919626740f18a0e918f1ce41c794e7118e27dc4e294e9830e52caa73c38f0e72171c29594e70a3e2632a73c1e329cb18ec46b48e9810202142b8853b11d218f447c859111e9538e040808501061b642e985cd033a1c6c3a5874d0d0a1964432880b106a4b9429e88e991d2283aa6fc1fb0475257e2958a0f071e14944e2486790ce1a0433f895e90cf219c4d9868306aa2492474c59113f1219e43388e929be19eca70c355125d537e474895f86aa2452474c67d0d0626e2433c35510ce1a0c31e88e890cf18f446e485d860a0cba3e3c86712c61f1c42e89410d06537a42ed4e329c2255c43389630f8e021403f841f1006217496c895f0cee537aa71c7c710ce1af44b154e190ce258c3e3868129bf243c16a88e092a74b2486b48678e720204042807f0ce219ec33c895f1282255c96c8865101620d42108389071e2514a6f895310ce253c29e90d709122524a6cc513098d219e39c867112be19e44ab92d910ca202c042807f0cf62504210838f128a0e2443088870932131c27f85250a2625a4a3489488f8f01fc04194d912c619f43388679121e257c4ab92d910ce1f1c145821511c1537e040808507120e3c4a2851f29c2131aa6cc8e129b2257c33994dea9c3122424c853d129d536647094d9121e1a04a6fc63d12ad536647094d90c8225a2a6ec6d30cb5536e38d874aa9b3238403f808329b2536c43388650f8e202c1458359042a22cc4ab867f12824b940f18952a9b702140418659277a4284342819d12de1c543a554d986a224f227ac51b09e9535e1608240a53300a400e82268fe71fcc00180112531) (ReplayFast.packedGroup 6 0x43b4acb959121da559cad195a72142219441a95a9ab1a4afaad3c63b19f5568e31d8cdaaacf338c687848d21422184432881b106a4afc29b81970b0612d4ab38cd4ab2f33846868a9119ee12342e6865b10c2219440d8835257e14dc0cb8583096a334cab3c4ff09e553b6acb94ed2ace0d5cab7d56f1591559eab3835715ee2bbc31d8af4aacf559c1ab95a12b464f1cad2c63b1605568e31d8ae4ab432bb49e38b16aacf0d5c58a956715fd53b6a8294ed2b3a567e1ab8b0f0c762bf2acece8f1ca62c347469159aaca12342839158ab2f5654acb8cb92ae355c46635597ab2e339c677863b19d9565eacb95990c76336c9e38cfaab374afc0cb84b4ab33338c9e38d0eab2f33846868cf726334c64ab255959a0e33d431d8d04ab27141c86d55919526563e31d8a8aaaeb55d4a8d558d82ee0d1aac5c5d92ad153ee17c94faab1318dc66e5587869e3592ac2c17710d2560e17e834695f30d5c57c5581867e1cbaabfcceb1a0a34246608cdf19fa15d4ab291bf2afb1c1c3458740aaf750bcabd557199864f1c65d55678b9a196c1ab88652ace2baa702c6f70e7610b488895709bfb37f4702557b8476189aabcc0ef05f1539e0fc92ed0dee1cec219842729cd55a638a8622a9cf55a4208802106f20e141338263222217ec11382a705f2039c1f5493ba9ce24ea554c357155155de1ab834f156537f63458dfc961b2c340898e0495530d3c554557586ae0d3c55b55698822009cab482eb03a61dfaab9c22d064555c629883e6aadf2b1c56993c7159d55b6344868d1bfd374e2ba857b1ba555ae344868d19fd55a619f836aaacf20d4ab2c48d277d5586017830d2abb128c37a5377891a4ddc95f5545a1c246daa71ccdf19d6341c684848d0a0e4efc9bbd13d09654bb60fc953b08220e141bc954529c60a3c177828d2a8e1804aae84272ac24ddc976555baab639ba9bbc3f3068e4fd4376874d29ce0d3c9bb52ed88220e0c013911107e651ac976556386ae2ab2ab0c411070a53c4888826704c60d1c9fa86ed047647a4364555f8a6244e2aaec41106f20a3c23b844ca9c707e42088379070a17ec13381f90822008411394e2a8d7098c06681c328d60d1aaadc5751ca954e63768346a9c75514a9c82a6a6ef4ddc17f8357152d4ddea718aa506ae2aa455a8ab7155a123437f85cd226a4efa976d2ed295e0d4c5438a9326ee2a128f5c0db23d552bea578c98aa935524300834f06ae2ad4aa9caad0c7e2932aa4c3f32aa655241a995599526555e54595558c7e2922aa9cb4519ea18fc683555188220e141c186f729e248ec37a84270e2a1e14364554faa961042aa6c82d1085552e0108226aa9354fc648554788f64acaaa2c1f9082200aca9a554386ae0d3ca718aa9156e2ab498c9124aa8320b495f553d84b224ec552953f06a62a1ca9e8a8aaa7f325464c953da57e4c662e69319106554ee1768411005654d480084270da154e62199000aa6f1b9c1a35535838206420fcd0f503f154ce8b384b8aa63141c25c50f58abe061c87a8552aa5f544432e4e038d0e380a44ac8950e5519762e9868d0cb954b62e98760aa5707f430041f983f2549aa94c52b0b8d549e2af95258aa6548e372873aaa432a441a98c9eaa3f18ec64f551da1c6436aa8dca9506a6328aa8cc3b72a2f087c300551588ee0ea41f541f9aa1a07e2a89cb130226382aa86c40103d222e4133818f0abe5432a88c86910c1543e0e080ccaa1b53ac017847d2a13025c22680eb2a11542e226950980b20a9aa71c357069e2aaa976ca8906a6325a3ccd2ed0e9907e63cc94e303f211e4a7554e384ce063c3cc94e30abe100422681f9075600baa83c339065954161ab8accaa074c4440c885f09661b6432d5501858e1b3aa7fcc9929fb0d4c54554fb844e0a9a552d4fb06ae0d3c55254fb95060d4c648493b951e0d4c64e48b9917224eaa7cc703258953de16386caa9eb1d3c3a6871b255153ce1ec8626a9e31c4c3a654ef81fa04a2751c1c103d922460fe82268f33538c2a7855f0802096413b818f0686099c39d86e10e9a1e64a75802f08f20eac22647998df21b8437b83f30826006c034806b00da04a419b84fd29de118c21288910f3222fe1ab88be8f3301b4035806700ba53c43cc81131d451e667748edf1dc23b5c7718e97037e00fc15c845d01a21e62a78c06b00d23b0c7598eb51d76044c18d88b49123250c4aa896d29a625744a385cd0cb615ec4488864a9df01b4035806900ce11341c494ef29e20d5c751c06b00d2019c43e88b51d463a7418d8e98a9e33b0c74a8eb31d8e3b2c7678eb51d7606fc06c845d01e6137415c919aa9df1be437b894312aa534c4ae89470b9a196c245931ba6362182a71c4310856025ca7154ed86ae2bcaa75c263031a0332a74c8bf06ae250a45cc357069e22e2a73c34f06ae2ac2a71c263031a0334033806d07d5535616386aea9a7141c2808cd4a95f3284a56c63f1669528e1a08f4c927722c41a9893a9127036444952ad88ae4ab2955c735255547de06c91f6a7df0dc49f7533d81b64cf2947c45f251d48ae15c922aa91b1154447546f81d6534aa23c677294500f601e946ea78f1a249e353e183724f8221ec0e30879491e06a9246a69f07149a753c18cf647c2937c0d524dd4e8e15a825a87ff116c1ff488188ae220243fc2b710fd)))) (q (q (ReplayFast.packedGroup 6 0x321e6438d089fdf33d431f8b449fdb0dfc2054fe987ce01341f74a3d8ac222860c39524815722840558fe9085a28f2055c0ab11423fa421982a5068a0c2caa749af935e1d327f4c0ab08f93f9e246848b1c253f7e2818ad69ef3140c71048a181562282702c1ff068928fe04e82a29143157c23ec73b03f31b9c1a240ab815652dc23e81f9015654bcad881db2ae256da23ec1f929c602aa0fcd0f5015709641f982630156159491d81f92b5628fc450847b08fa0334a7a81d722d128fea4a80aa9143228405585652001228605581f92b56098c0e093d683f35434a9340ab81561be40fc84270e7507e60fc842d114202ac51ec41111470e142fd41f981562284208838506f25712055c0ab084e11dc91d94ec81572284888826303f2020403f8a3f147a53b437b94f10d5e228c04b8fed1fe61cec35b80aa914728f413188a129da53c435786f7147e228c88881f9010201fc39d843301563fb47f986bb05f23f9a51eca3f114244440fc86b5147a02ae0558011016e020403f841308663fa47f68ff108de20448d1876f077e134c26e8fef1fbe02ac001808100fe05740398f78947f228c450826704c656747028a3f22b210cca7d54ed914209641f994f529d9456612c83f30e7653d437b94ec947f2284ae08a3f0866228c450959d068656ac13381f9010200bc8ac828d2aa20e1421682592a914566133954f054d28fe4508a3d914607e4040825907e648ec3cc953d2a8628544ff8a3f11a2273c51e811322b1381606195c2914722841f982592a7653d470294ec9143549c0fc88a3114203b4a7548a3aa4e063c2af840104ce228c45c802f2a1253aa451d527031e157c200826703f2228401794eb013a0baca8548a191460d5c45055c98e4218b2ae3c5830a6d54fea9f8f74ab8b1804148844cab870644ae0c02b082156ee2bd8e12ab3b0084208533186f214a42634981905e2602566c4ff266107e656681f92a5e5674ad881db2ae256dcac3834f0c6a567c6b155b7ab0e0d3c31d8d60ab0f0d3c6b3557183b656c4ac3952f04c60964a7a94b7013e0fccae09571258256dc85095baab6f0fcc96081dd2b6d5706adc95bf869e18ec6bf55bd869e35faadcc34f1b0956de73092e71cfd56c6ac3952f0ada56c4adb834f247635a2adbc56d07e653d491d81e31c1e382c6f293c71be156c6a5b81db2b0e54bc131825907e656dcadc95712b6242841a792c11b3556ee1a78d9eab730d3c6c28d7f0c7a2d92adbc26304b20fcca7895a32ae2196c2e69599869e3672189c2ff0625561ea9781db2b0e54bcadb81db013e0fccacc94f52b720774add55b9a5ce56e2accd52f03b6566223cc479019956dea97856d03b648ecadb55bb869e363aadcc34f1b5956de1a78daaab6b0d3c6b055b388f6171aad8c34f0cb617346cf55af828213d2ad6c5cd259e196aad5c027082136261a78d88ab470d3c6c3559d83f2538c5665599869e360aac8cd0b2b3233baa97d4b704c609641f994e32b4654bcad3959d2b5655c4ac855ab8cb6173467d90a119ed569e2b6923aaae3123404f856d07e62184432881b106a4afc0bb81b1021e12dc1c4925b0822009cab855a58e160d6c3a1552f8ada33d4682923b2a5d568ea7194f4ab3b336c67195978c763382ab8c0ed2adf0734066552f8c76341aa71c26329c54c6667c8d0f263233baa73c63f1679538e2b68411004e0de492d847f019a1cec0bf9536a96f15b480252e7891a15b4ab28831105e206c42292e6a5db55942ba8e6d906a227c3a04b0d8e4213ca57cc5d30e0e54ba578c81f10a92ba638d862c95ab0e14abb420b841607f42fe4acd83f2444412c83f304c64bb4a738b0d0df253d43578ad521d22b8c1ab956f15992b8e65c957119812b5637c8e6d2b2e538c57490e906ae2be485086890dfe218c44e874115aa4f1cad1959f15e12b56571857b0c6a2b545738b0b8e4252da57cc35715f22bccacf8b0a95e71c0496793bc95d30d5c5888ae92b2a43a457954e38df2565ca7190e92b395686546835319355676ace959f2b424f1cad18ce8ab4318d466e559d99ca2a5467885072ace4ef4acf8d02a9c71be487494e2ab2f565c1ab8b0f2b4243a457b55979a0e56648748cee9cdb1be4ace959706ae39b458a8aeb2b46567c5835597a1d2565aacece531a152be62838af89cdb56748748e6cab4712342e987070cba21844328869106a0bf4ad4559f87524f12acdc3890bf5565e6868ced19c25656283857526ea5592abfc331038f071c0818190990f0d6c64354e3aafe538cac7c389278955de1bc85faaacf12344308865103620d4acd4b0da9ce4bb413181f922220fcca7a86af161945a649d8e8f22d254fc1ab834f0c762ab2a9fc357069e2ad28b4caa52a3642844308f750dfe45a41a9958ea2d3326464a953f0b9a1234ac24f7595260d4c6504e8faaee5482586c25929da1594876873b0dce1b84ab38b0d1d1e3dd41ab91692b4a428437f92cea2d3159427f84750b8d3dd6370835715da2c5c3448f750b062b8428c84f29d1f394c7478357159d3a3e12c8357162a2bfc57586ff0b9a123432d886110ca21a441a82ff257e2a7c0bb93f49ca70d5c5894b0daa0a43b4acf8b0c9c6f0d5c5874b0d9d1e394c5868e8d0dfe12348b484ff0a0613cc71b5567a9da5654ab395919986331431d8cbcaacf) (q (ReplayFast.packedGroup 6 0x2b34a758a3d29f554261aa8c2c947b28f4a82c35514d1540e1a794ff86aa2feaa7dca830ac2419aa75c3570c9e2b34a5bc35917992b363278b0b04b20fcc5668a3d295e28f4a5b9021258221841aa885314ce52aea5594c0a96f2a045308a8b071e4b04144c86110ca214c40594c105121082a57ca8f292b0d5453a5013a0424b041aa886114f629bc4439012a0430d545384acd8c9e2b3458594e504b2064c094949506ae522c1f98359297e2f545e5923b25820e3c2ad854710c221945e9881b1016108420e8199033640842d784b8a92b0d5c9ec548b86b22f629ecc35926372f5431f8b18a3d30d54603515986b22f22585d4e5081600b4561c38506f2522a32ec0510145193e0558a3d0cba53ec327923b0a8e0d2c378830b1586102c01391f9019a52dc1514ac38186102c010837901460a942fd82268c9f193c0558a3d0cba53ac552464f8cba26bc3274ab58c62326a327c64f015628f432e94eb15862c2c55a8aab15321be4aa94b0ba92a2a6437c834f2ab12b0e0558a3d0cba53ac1a98ac315321be41ab94ae95870d4c32780ab147a1974a7593d88c9f02ac51e865d29d624ec32e80ab147a53ac8f4931b1fda45645858ab7156a29fc52686ff0a0e1cac44187d325b62a5c1a082ff0c9e2a9c1a286ed09fa2b0c0959573155d53ee06282e708160a8c84fc0210145193e87086ff091615ec3b0944b0c9e427aa75c2ed05420a8c02880a3296f038c368531b8de6153c1a54b0b96160d3c5494b0b8a0e0d3c54a86ff0e56220c87092db14fa0d6cad291b70d0a1a345428b0b1519456632e91e9015628f41a9931b06ae141c1f98c8f166a4b6c63b90db110a45641c493c50c725682a4acaab28d70d3c54453d986ae325a8f4ca3d23d254fa98dc357194147a651e8b05a3d22c14aab52cf81c6028a8f4c35306ae52b464c4b118d0a452a582c34f2aa52b76a6093c3084119763cc865d01562b7257eccc506ae2b4256ecac31eea0a349d785fc95a74ee42fd8603070a087c0174acd8056102a565c34f155d2b0e2ec85fb157b0de42054ab995020d4c6474a998ab61cea503c4a7031e154a32ec26704c602ac50382ed0f322ae40558a3d153253a432e8a070f322b34a82879905da09647f68a3d07e64b041ab886315a62b4444e86ff240e1b443658ac9090a1a1420594eb0e820e0c2bd946b15892a66503879905da099c13180ab15322ae691d854727ea47a47ba4a998cba281c3cc8acd05da09640558fed147a0fcc54c8ab9071e2af45878b110dfe18c45828ac30e56221440c84b906222afa561c4ff0a0653b456e4abf8e5622144288819095f12bc2594abd8f320d5c5664ab986ae2afa54cd2c106ae218443288531016525444385cd15822b0c37f8631157a2b2c54c82ff10d21cac244848b09fe2c3455c4acb86720daa32ec799159a28f432e835715f919763cc8acd147a19741ab8aca8cbb281c3cc8acd04ce098c12c80ab147a0fcc32e923b0a8e4fd48f4835716062a7457d82ff15f2122c3318ad8a3d33fb48f4465d940e1e6456682ed04b202ac7f68a3d07e60d5c5808b030dfe197457d92cf09fe140ca768ad8a59f1cac442885f296e196232ec6ff0cba2184443872b0a0e481c57747998f321d342a39538959b281c176825901563fb41f992cf159a330466392c110c622749ec8cc52476156c2a2854719764fd498d94b78d0a1b2a98dcc7b0e161d042bd836b068e4c6c65b53d987e6096466092c110c622744a182ed1fda1bfc90386d10d9632ec2428685081653ac3a083830af651ac65b4acd81563fb451e93d9151e3424657838f296e341c91d855b0a8a151c6758acd29f547a638a91e92af52b3656685010e2e3342a7dcceb195e342454782ed1fda0fcc8ac884506d60d1c37685b302ae15ec27e8cd0a96f0e3c37f863119fa52dc27f850319a253b624f8b0ca96f0fcc9889159900a20648ac53d985da09641f992c110c22194429880b27b252561c794c10842083c04382a6a7b30fcc12c92c110c62274176826704c63fb465a93d9196648ec2ad85450a8e32aca5b9495195952de34687070e8215ec1b583472636329a9ecc3f32582219442592070da232ac23185070b6d4b3e1f980ab140e0bb413382631fda32f467d92cf19f248ec2ad85450a8e339c9ec8cf3292b1c54abd942f23d34f5411d91e8a7b333d412c868d0cba1c1c431889d0e8215ec1b58347199a4c6e376815709f94b3e67d8cf505da096437f83f3240e1b2c67386850a0e4b3c32c4f758f0a1b2a503ca3d140e4f44a788f75069e0d5c5568aaf0c622ad27bacf7529fe18c4ad04a07947a2a945038259015628f41f9893b069e0d5c5568aa32582218442994c1042e29328b4ce630a0238b2503c25901563fb451e83f3154a281c91d85450a8e45a438b851d09e545a649d94ff2582218440d916909fe0d1c3769138a2d345a41a98c8f21ea324a8b4ca81150a43d61c7911a940f0fcc0558a3d04b22a941318f7521ea156c503818d27b224ec98d8353191e32648b48c92a6372a045458a8522d30e3c960848b0a064c6a87ac3f3015628f412c8f75154a43d48b453d78a3613ca8b4cc8f1932325c53f8c9d071e4b04283886110ca206c40591598972066c21050f59eea24eca8d83530dfe2a045458a89071e141ca814ff38e42188a7f8c305268d) (ReplayFast.packedGroup 6 0x1cec2b2840c94cb0d3cadb447b961a29943278ad308f64ace20892b30042037c9f193dd2a6d2b4e327840c94cb193c5328ad3115929b61aa8a6ca9d7564c97395650aea565441a8d01113e43ca973d59d192d43ce34687070e812b4e532864f2b5602ac207802d00562b4a532c7990c9e0fcc58694eb25ce299487992e1091a57041aa8abeab831734419883510c64b041aa825925b62fd417f870b0dbd4b861aa8c4ca1e70d546314a65a2220fcc37f95c114ca1234995840d06aa29bc879856d0e761b8497084ff0a0613cc61b52e18b9a4b845f595cd85fe21ec9884a6594ca572e1aa8c4294cb0fcc283840d0b9a1bfc395888510be2992ae0d5a92b2a0d5462855a986aa3112973d4eb07e64b9c67c8ce319de4c642e6848d2aca096441892db19161c2caa3d54710d14b9e1f9840d25ce539c984932b891a173437f9565106220cc434886305fa4bcc96052e78dfe0fcc5458cdb19ce55942ba92e7106a10ac44f932b0d9153aeae08c4f29d60d5463a54eb891a0fcca7595a92b95570e1aa8c5aab5317341aa8a7b0ada1cec37395c32b5153ae1f995cb06aa316c610850729d5572e1aa8c64989f0d5462755c58c7e2e7aae0c3f3152a33ec6728d0f19e21734246850729d632d42b6873b0dce5704ae1c83310c62992ae0cce507e656a2a75c38f29d6207425955b786aa302aad9c34f2b630d545ff55ad86a22f72acec35117a5564e64a835117a15606ab38c0d869e0d54606556797be0d4465154e3a9c64eea5cac63f1729551e17e8344aa4b0d3c6c954ab869e35f29bccce7261318fc59f4799961a1e64a925197805a09d28c1c82d2ac9452623d840c961b193c055840c8f330d5c3cc4add82ee0d22561c02904e92afe626956518b1299e20880212a8e07ac05049c58dc21b8c31147998c9e0fcc20680ab138a17341ac8bdf0f32299632a8a078d0a55423ccc35917a22194ab3883509fe1e642b295b2938b193c20680ab06b22f54456cac308211e665e8956517a5193e456864f0cf64c243cc89c50cfa54124e2c357115b193c33e867b26121e6442acbcd06b22a0a3ccc64f10aa1ce43cc867b288a19f43a789af0d42271406648a184b24b0242ac64f0cf619f49848855295e19f4a92485591420d54450864f0cfa19ec9848add2292299c8cb8a7b0c9e19f41a78a6510aa546c53c48558c9e19f439a94450cf61ce450388ad14c61c2c17f838f0b9a3fb42568abf109e21543b0881f0912122c25c8a6b09fe2c3255fc64f0cfa19e4a5544ad871e17341888abf298212b48c1519786ae2282533c64f0cfa19ec9848a6711414526327867d0cf64c24450867922912b7633c867d07e62b748cb835714e64de453d433b860a4b6c38c833b22520cbaa94c2171661465e33d867d14cf0d5c5334add8cf219f48a448a18c9e19ec984867907e6228451e9197071e0a24960828304fe2b72144c38f05114de6a85886110a652aa8cbc67b06b22a02530c351191d22b639193f525b6153ca7293791fe200ba450c64f0cfa19ec98483f317be2284530870b115a0d4c5e4919717ba546e38a9580a637189c2f291c2a32f193c33e8679263522b633e867917aa17345ef919717ae1954431889d0c622f74456914317a62f3ca5bc57b0e814c2639c9066947b0d6454548ad8e72546a450c67b0cfa1cd45e3830511421c8c45693d508160e0c37a48ad8e4619ec7f693af0c45228633e867917aa2f5c3198b188f33063498485528c9f1e64a5b88ad147a157c32788a12a5152de1ab864f115a52da8e9d1d30da1476e8ed86d09437157c50d55718de20d1a456ca3d0abe401445654958a9e1bd2456c8ad2ae228f4327855f11425252aa9cc0b2a8b0d5465054958abe52541aa923b14f1525691d8a92a0270d54683490d869e2a2a456d571147a193c48688ad0abe2284a4a48ad921a55c451e855f0c9e554c809847b11420d54456954514c9404e4869571147a157c32788a10abe0fcc39d86e725e6404a970d2e125b555ee1aa8c02aaa70d3c48651f186a23272486d571147a24348f855458da2075c89751f18abe22842af88b114fe1cec3728553031a44bc8f852e184b256b2486d571147a193cabd954506a2243453092e103c20afc9e0554586a22f7c5308bc72aa62f4c463835b110655145e7557b86a20c149668a60aae3193c51e83572ae155ce3928141274955c62af8359159a1cec48686e50aa6063489793c0aab3343c3468d00aaa72f1cac98bd2aaa311dc3645197a32e2f7aaa7c49f09e55526678868d19d1550e3898748aa7b0d54532552f94c20d4453f53c388424f0c2f94a3d8f3228f2a75c5cd1012218c20e8b110ca929c62959138947b28f4970864f14e253aca94d50515052c2e6168355198129c651e92e10c9e53aca9494950c9e2c2c53854ed86aa29e2538c64f147a4b84a7595291fda29c4a94835529d9549e34295a4a9db549c53c4a7186aa4b845338a7114f61bfc3188a732a5e221439584ff0a0653b4535552f90a252aaa94cb0b2aae2a4ca93d4fb24754b862b092e0aa4b0d5ca45539b87064e6aa75c35729d5546e2409528aa1b140c2838e1ca9d7193c58594ea958700b40108ac2aa17174c3468654a9d728f4a7594fb8a8e0d22a75d4eb0c9e48eca5f42f381de0bcaa75c64f27b1456624086c8959b0d4c8ac4a3d8c9e))) (q (ReplayFast.packedGroup 6 0x582a9a2c6f90bb24d12b43c3f52b295a16964938d891a4e32b41c5df0bba591ab40c59b118d57ae53295eaacff540cb38567da7ba33121dbc56d0cfe008404d83b72c7159ee1aa8c26acf34754110967786160d12b3ac2ff0e0a0c7aa36c17f030e177c2ee946d2c8d59ce37a941d2c7d48661a3834906164862b38cbcd2cdf0d44648566d84164862b2cd63f06894866b2c9646812b025406640ab8156486269fc6ff0e0a1c0469f566b8a525092b06c5752c1959a6684857519bd58ce389874d2c6616924c0d1cb0ae62602b33c351178d29865308bcaac9705dcb2556658ba61a1c32b56638e0a1c0c63e5661979e0d44649565facbe33942b98cd6acbf15ec2ba8cc8a8db169ca36565d99b2332c6558ceb19e233b4afec3f52bf9596e59a8351163159660648274acaf2f6cb2ac351193d594e86d8c88aca3336465590e719d5329e6578ca92396439c653564f8c8218e467f55919a0e338c65983f52b215936b1f8346ac9715c4b1d5649a20e1d32b21c71f2c861d32b23d63f005e59160c18346ac8758f49fa5641989a472c620563f86160c3401751e185724782688c72b0e0a1c0c688563d82fe1692b1dd5390e9958e6208844aac6f0afc13a5635a5be1952b19c1c92c0558c689983492c5f0b1c3a5562d860a1c7caee833685270d1414986f4ac2f1a242359616ac5719fc2fd56298d12512ab13c35518e158961fa93c6ac470d5462c5621867e43fa833c56b20cd587e2b9898121ad58761d69614a63b174c346931cac371b5432b853904b22b72b0cc57b0a0a585ea0c944aa9b3125ca6c56158ad6048c29384ceac2701440ef80a4ac234b6c39191292c15583e1aa8c4aac1b0fd4aed44bb8dd612ec89c560b86722172b04d5710bf5581e1aa8c570c822c9ab02c5832895401633c9004ac07032c8995601859218a2acfc67f2b3d57fe12c8348abfb124c2c192eb0a6d57ee1008220abf30d541a78c00abef05dc29e55c785921abaaddc4932b8d419e29495ba9437158450d9066abeb1be433f90f0abe7209441854f5a9ea26ba6a1c6ff0e0a350aaf8c67f250547a61a791e8ab77048c26755578cf648ea533c0ab14ce555a623c355188d30d61aa8c34a9c70d5462953318aea56ea533c0ab0932157453394e32662102aa71c0ab0aba538aaf7c35b236d57b616086caabd756b465055e98432085c59755e786ae2c22aefc5830aea3892474c56b11d157768948344aba70d1c376862d22520d22aabd441081952fe39c86c894cf299ca5f840caa770d5460254e38cf64a02a5fc0ab288319ec941535b8b0638728cbc6f10689299e05586fb0aba4d6c39d867d14ce465c9ecd4bf1525465e53380ab0aba1bec39d867d26b640861ab94ec94cf02ac2ae86fb0e7619e49ad8a672aae299c055855d0df61cec33c867d27b12b4e10a8b4a94cf02ac37d855d0e7619e433e935b06ae40841aa863f148d297e31f8a5e940f19e49e248ad8a4e1322327c55d093211ee02c8055099902ae23d80ab198222b4a8440ab915a2b4c33d80ab0c9e44448cb923b084e281c8e98411005a0e14a714a078cf648ec21386c90d6610440159440915b574c56940ab8c9e02ac5038679081a299c456552baa5609d2615ccb9198e32ecaf48cbe940f02ac23d864f15a6281c53393dd0c9e19ec5339197222230ac208802d00560e14a2095dd084e0e04a9d544181960b1c1a283490dce5102aeec67b0d66538e13a92db0da2470ca9d86ed0c5130ae327867b14ce11ec88894e3084e104439d83850dce1b841a29129185554ee13a8344a9c719ec3644c2b8c5a30aa533c67b2a760bb433d94e2940f2b4c33d80ab232e11ec32783f3197233146638cbd0b9a574c5338cbb0aea281caf353dd86aa30c2615c355185218c461540ab88f6193c9ee95dd1ad202ac23d93d11ac618c46b053dd88f6193c1f995df27ba57746ae8d6b1abe15d420695eb2bb6358aaf5c6790bb217ec1d18410abd315d4aed55e58d9252a436755dd869e5772aefc47b2bba577c1a795e51ad1579e32a917f2895579623d95e38c7e2d82af0c3050699577e23d95b52bb9254e2828952a7bb19e49ee55dd8c9e02ac23d8cc5197a11ec31f8b38abb7542c8bf90f2a3e347c45ec55d985fe4eb28cbc64f232d575e246953d89163862055c67915a602ac4564acdaa7a2b32a97c219042e2c72566cacd2a5d465e56995d3232d54f61a783572a7957561ab9020a32f1d3c4d786a1232e104223dc64f08f62b4cae98411005a57543508275135d57563a7847aaba719ec05555d1871e4ddaae7c1a7054956761a78bf888f711ec327867b081952be41f87f6a5670d3c5ff4c5d86aa31728a4cc9b1fe30d445eb44ad8b9a30545f5838f05fe1d842568817096d2c363768799847618b223dc64f08f63fc437b8799161a52bc878840c9fe33fc43278b0d22924aca7f8c47b0c9e2c347f8552b8bbe54aaaa3ccfd0c722d127f8c3f32b3a56ac7f895cf2a8e39baae7d5b72b831bfcab285750a0e20d4417889f108a2c463a08b110b613fc67f895aaab6f0d5462a55ab98920d5466f559d9a120d546375547ab2a54de1aa8c6c9fe3341caca8cea88f711ec327840d1fe2109c91d4ff18dee444436491d30d66104438a802d07060e147f8823b0c514f8e24685d30e0e542caa3886094cf078c53353dd8df2) (q (ReplayFast.packedGroup 6 0x2be650d8af9226a061c8a1963296430ec42ff4af9ab86286c5fb95f9183657d419d961d2b6e0d5460a8c2718ae2fac17f870b15f2310c2b0838b0ae22bcc44d8b210ba6576c43483f318cd2be61fa8af898cf12242ab4c1baae219e4b0485fd00b248d25fbca1b2c3a061cafc833b2bea56dcb3d8355182a316c6218beb07ea0bfc57ccaf91643546c6294ae3857e0d1250dc115030e44d450d4a39abea045451c818727ea44d41c5857115c6588c1aa8c6d183e31d46388bf508d62bcc44f884b0b692bce344870b0e812b8eb0e8115030e44d41c5857127ea57d451c8ae306aa2bcc2838b2118362fdc382872b1106222c870884b2c5216c42358c2097ef2f8cb0b8bf698372c84ab88bf318e61c14395888321c2512c879868518ce0d241a391290dda1892590cd4318d6306c235912295e730bc3208b2095c70454b038a398ac2401250dc1152bea25ae1c58561030e25acb0183470de60c2c18691330aae03240628fed29ca4ee424385a90a365a344f2c16107d125aeab89437068e0e7c37985c98816155a1c5c1870ac2286c2aa4115822a0e2c67185c919c2244e3208b3c8b93253433c85c92cda33722e4c63916790e2e2e4961d022a0e2c662848d1a0e57d465983f517ba33bcb2592191066342c404886308d64ef420f8d0105061c6c96f90ee8b9304541c595f512ce1be4ac886792926068c39d438babea0454b0e93d707161724b44891312d6123428389e507ea592c418882f110e206c42291c707124f8c49f965293cb141c2468c79226a1c140bb872b110a20bc9b2969d194d25ae89a92c51986190459c4913998232bc2468507226a05dc9628d0508d62604668871d0e9a15c42d8954d0a7117269eb961d23e259c42838a6107ea1724489882f108a595c49fc46b0b6d244e1fa85c90a0e123495f90d70a6e05dc2b8965715e645248b096608b93141c33c8913106220cc417881b10c621148e38389286e172437486550d0a1b243a484630ae216c2489c679091a4afc29b81770ae258241a393d107120bf48e39149102e1c04a9643918bb25aaa1c5d5f5022a58749eb94dd14722b8c283838b07220fd4b438d0d08d6587c66b8af31a061b4e1e687210bb218a4ae38ff28723141c65a8cb10aea1a244f2944a8717141c24681930df219e439d86d3127e0fd4ae0896d12d625bc64694930e0a05dcb47937710620e241c8838b1036244c25a830318570c043c8c791022d24fe283893f18f232d4a49857502ee4e3cb4791c7106a0e2444f8a0721e632b2571d61d194a250c1fa8c2b2d3e2b8a51cccc112ba32bc6849669091a141c51c8d0508d616c431a884519fa206441785d9096a471c99b968f021e0e2439c81770bfe584c0d84a398a0e19e4a4995c102ee5a3c418882f1036211451c91c6a9bb57d408a961d27ae47c4b38850729ba1bc4ab39183071250dcb185183a38e298440b83f523055376b0e95f5022a59c4a6e9631acae53aeab3962514c153761a381772d1e20c440d91c72ace29841c483f5140e53aa9ebd61d0df232ac65d8ceb07ea12349eb92e72d1244d4b25817f1066218c9628ced277a33a42ec871b0e9a1d2c34286a90cb2169412c83cd068a18a437993e4a7af587465d848d19d632ac1fa8cf129ba597467693d72ae233ac1a49133068e44a416382fd0dda189457c8ce8a7af33ac0bb965110664bac43185712a16428467482590e420f341a286f327ad537667589510cf2524c0bb96511066218ca858ce9140e51741d89678a43340149f183b1073e068c90c54938cf20d1cb04830b061a4ee29f1c679200a068cb0452c58346401289ad5392c6124d639096a0922758242fd81770b9244d487346d383464fd208ac1150da51d667f98751859208ea369c1db14c917560a0962c822b04541aa834f0ba9175e3a685710b6517560ed8bfe87f307f4b1b4115abea064c2f696a727c6141c1aa85d50eb204541fc883110664b1443186d30dfa1c145f883f52c690fe624683f907ea592a1fcc3550a0e12345f887052c964b143958847110a206425984150b6215c42b9874d0e3a30f208ac355091a2f8c4898c1b122a0bfc38292c50e5620c4442964b103221ec1fc84b3096a175c08881150ea21f941cb4759869e0d5424693f525b65a240bb825923d253745fc45d586aa141c24696b32d2e524c1fa9595126a2fdc17f8705258a1cac442881910f612cc25a85d50bae24dc418839102221d64b4285370f3615dc0bc549386aa141c6a18c6f258a1cac42388852d5e524ab42c355091a5a148738c6ead670d54283848d27ea4b6c0bb82592d0a31bc61094dd87ea439c4188833258a218ca6e56b18bb217fab57c5070aea28e4aca56ad8672256ab55c3cd1fe54f8e0ed95f8a2c3146c8b04af9891a4f8c12c8af8a2c355c41e687210c5213cc8949160ad5319e4a2e56a7ac3a076ca8156a58dda1d2ab51c6790c055a861e68628ad3f19e4b36ca0707620e7cb1f966d06895a762b8969b8e3a1d32b25c5372c9614f2b4cd0db18f55a563829694ad2f1234283835517c6308460d82ff0e0a56542ba92c50e56226c44287410c9a21eab4ad167238d5a4e0bc879b0eb1448e891872aad234bbc20e568fa71a4afc65a83f51a115a360d880df014951e60a09478ad0b141cb42568b891a439ab42c6ff2d095a2696d91290e3e) (ReplayFast.packedGroup 6 0x30969649364851318f45b84283871e0a2432d827f05052fa600c871d23d259fc89a817f0e962fa448b957b0c7630ba5f4c3550c76250cabd8cc2943718fc5a8412b8c6218fc5d140198032405450d9689003204ac5f4850309163094615835517d530ae4a585cd2b6d309600c930917d30cec4b2cc5906aa33ba095c019184e03de1aa8cba8033286cb449135030e04ac4b28507003203dc5f4835518792fa62e68c35091a252c1aa8be692971c14ae640f78a0e44d40c381770e064b2cad5848b0e061734ae6835517d100662839689226a061c0bb96630032334466485cd091a4c44417885f10f614e417e8571068a1d3c12c86850cad006628392cb19be31fc2e6848b0a0e252c4a790db110a206442f887b142612cc17e830101ee0e3c1c68393068a006412c88010cae196c22d83fa92cb04ac50d9689226a061c0bb833b032604b44b28c0d86aa31024b2c48b12ca1734a9b496586aa5904a568bf4825b3354671896912ca341c64594d3091615cc8e585cd0e2253946068831071a0e4c096881b10d230ac509412b94365a2489a818702ee47a409596352a1217341aa8c2517ca124c8e594adac3e20c2095ccb9196e124c2b987030a0a472c60688310256221cb169698a3d30cecb3e4a1b8802286c1a7967f143647a4a569643295a141c1a88bd12a3f2f1c5e790db0ae64482a56c34f0a0e47c40c393f52cc617341a88bc7179e436c24588830ec20bf496651e994360cec53295ac943752b4b3f95530a0e547cb218a1b23d217341aa8bfd17c21c0c24582ff10f657664428d109437141c64e9663192632544a983f307ea323c2b696330cf61b9cac685731302286ca7254ad830e4fd4b3f95530a0e547cb3694ad06aa2ff46038be117f21c0c24585cd2bb1547ea8f83550c763022aa9c33b2aa559b6b1986e7259958d61aa8c22a8cf0e3ca3356338cf643c2aeec71105fe1b7aabdc6a103be0332578caf129813036abd853886770454606833b2b973144aabc35519cd0cee606833b2a5331541aa8ceaa6c302fc41e858a85070a0c9e1433b8676198cb1a527786aa33b21c5c3052bba217219dc38b181a58d4b1995292cda572c19d9015986e0d54665433b86761734249858324ee40549b0527789260d5460a8beb07ea587c93b536197a632ac65d83f5071e14dc14488312582214c13f9360aa530e2cb1a9633067630342b695572cda1734ae5967906aa30dc5f5952918ad59e667696738c7a2cfaae5d5cb19b159b662d835519e157e61fa95baaa531c2424985832a514b9e2d294f0880357e4973409b8ac2061c200809aac6b3034afc9634acd30d3c6af5635981a4b9a80ac56b2029587e17f871110d154a617f9528ab5356a466d560f98ca0d5467d5529a70e2bca80ad0150dd6580a569d52906aa2b4aa94d52917bd303663c8c0caa23140487a54dd8ada555a9ebd60f19c14ba6a8895f2a3634ba432b4c0da9ba31acb0f9635228630349eb91b10aea0d3c1a891f12cc20fd4aed90d717ae20bc912884509fe16ca9ebd3d718194f1e19e872e981b30342ba93c72ca6301c1fa95db180a59762989224aca70d548f896610b9a0fd4384849321ae20c4419886910c60bf4979865aaca305dcac1563587164f8ab14c6d50a71587e08a914d0ada555cb0f95930ada555c1a8834f17b5587eb14834f2c3d58c6894834aac3715d42e686892c361d02b14d6290c7a2c72b14c3552c3f18f4b2d5617869e595ab09c3511895564eac98c9eac130d5464a51b186a246c2606cc0d194528d651a85b2ac0f1c243858c7cac07048c29484c8abe7173432b55c3869e368aae0c14d09f1026e04d963e871715840c38c6b2b820e2a04dc121013606c2ae0cc6b0ac21bdc298923b0ac2061c96686f30dda1bc495b930f080210d4b398121036145d60c39175261d56c61a78d9aab4f0d3cac9c355181156461d39614aaf757cc2705567a7361042aa6d2bf2a874f4c32a552d80da0332a75c02d095153965889364a9bb04548a645158a2a5092a49c3f5083945368a6957b193151b6ad88c9491430fd41c791c726ee20740bb886311420d2a9f1d5b32b2545361a8914ca7af0d3c53053c797f20d54647484f905a213a96fcc4506a235fa962c389286d460e16493e497ef17ec4b5c05904410456afa811522c225aa1c5c38b2c062fda8bad6030b5145860c39134a1e71c0c9654a1b871245d208aca1b18d60452652c6850ae2550a51cc2c7076f4a342d2874e822b0edc08a8c79147247c21dbc3b7022a28e46524af9908a226457c4ca598f2564a1dbc3b7022a28e463c92e6876f045463c8a39194a0ea41db867f022a58242fd946d2d06597c4714ca5994a28e4ab34ca5822a28e4b0e9671194a1bb437894eb2cae44e4a1b84ff0712460a652cca50a02450cb304ca58aea460c6528389113243cca759149140e595a877c4a10de9329e8c287f0994b20bcac6938c962320c440d91c695f31c242bd8b10947328e463c8af8991b0cfca1d4c798a625882639c57b2af92be650d8af918d714c4a124c6780a606c257cca1b15f2061c1a386ed2abd2be657c8a1b2c3a0d541a78c0d2a0647a45ff857518ce2fe41fa9565278e576c4188c09180a206c9128a0709fe0e248e34c678cfe569a60dd3b90bf52fde1a386f30dda155c2d4840b00425a3428e81630e61))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac055830189fe4c12055c65701560444180838d14020c142e78d4306aa312463785752375173e32b811114020e4e376915122fd0e3618080ab067654da180c0ab06760c0468341118156025408885071615044632b8305012a02ac00c8d4303260e344508355189231bc496892b185a2fc4246857512961cac2e785d1110a220c40c882f21c2471c25a938d22c60e4c088862c9143195c055809500321bcc9878571060a350c8dd462d836e5a4a1c6c0ab012a0c0608a8fee84ff1c1413f872a8157076c055427f910a217caff92c0815718b48a886570c5a246c13d8305003202ac13f95b3235e15d418085072a050c061a7838d157d09fe1aa80ab8cae18b448d827b060a064c0558301179902ae32b862d1236006413d82fd04fe22842e695810dfe18ec1a88c9f19221234995886927560fd441883890156298248dd151123518b60ed931104f6173432b83050c5a56cc1aa91370a0a44ca316d31104f6195c182862d17a22f3c282951e8c5b18b4988827b0cae0c144a9827e8c5b18b4988827b0b9a195c18295b306aa30f489b462d80324c4413d85cd0cae0c1417e833b03263134b3895810c76595c180827f2ca629842b6966304fe123443493ab106218b2988c6571236280637981870ac2155c0918a00a3e30c3418586f10dda049c01783cf0c4545fe89a963d0e9945d60c3913522e928062b584cd036210c45004657a3e245fc32b833b2c454b2e39086f52593178ca5851f1a2fe195c31f91e986aa2c9a713c5031c4d02ae2b680aa8a73160c29c4ba98c7e2ea28bfd17f0cae4c228bfc657067633ba899c1db2265195e32b827b03b618fc8a7c34f06aa2c7289bd1330926252c1a78be0a2670d3c5fe50f3891a14e6442882f2b1a14e262ac70318a9195e0ed865698ab31541a350158aea404e37f91ba9e47206457c4c5582ee4b2a32bc27b0cae14142838c55179e45445e64c5584f6195c62a91510a0a598262ac27b0cae2286283966e8caf47c4791915118aa09ec32b86ff0aea22841a88bcd184b0d1c0bb8c24912b1bfc44a48a18aea18ec6488c9f1142323c2b68a211922123440c882f0c5a12ca791cc5504f659841a38c7582ee2fca4a9d66306a2324c4a983f52b22298262ac27b259a539c31f83551649313628294d3196d30f62828507184530d69d9888284f7076c13d4c2bab46338a5f9c50521e52fa6289931696630e24b0a4abf97f62f94a8e89328caf025400c83188c5b0e2405543198c7e0c5e5a58355166102ae33d84770156110c2b883f30a6d04b6b198fed2ba5025604a833b12ca0cec8f4801904f604b463a8bdd18da173418b86f30dce1bb4378830517ea0c64626848d050620c4430889b157e586c1fa8c712c66307a18cc33b18da173463a81870ac24c3c2ab857107e6576c634913306920b1c12c91290baa18b463896331fd90c5e19d8c6d18ea4b34626848d068e05dc9c688311066218c98e8c69050658445fa428385fe1c2c434412da3d2006409683050dce0bf4379833b17d20d5419d8d0719161734385828319c612342ba88691062218444d85372c360fd4685963319650a0e19d8d070b9a061c2b0930f0aae15c41f98317050632ca18bd6331a1657fc2ea412d84f647a419d8019259a404c19d8be90b9a04b496d912906aa4fd40bb92db04b2338c9c6883310c6195caac87232c1504b619d8be906aa173419d81150326322c671870b091a15d41a38177271a04b43b18831106620d44348863113e0d1418b8319263a2bcc3a0825922523404685868526320fd465996330dc63bbc79184f12b912fbe33d955097d30d546874a65879a0f9a13dc33b04f62fca48dc561030e006437986ed22ea155c89980c90136102c7f680212d1a0594ae047638aea4e348df91548bab1a24579917f0cad006608a80192b96175400c8115226a05dc0c3891b0ec6141c5328c4517da1c149658be92d3a30e23b1d6890ec529962838a650e3a1d342b88be90e0a0d546414be98a0e3094ad44a6594ca34c48798d2694cb1c14ad492cb12a30d54666491b822a00643c8cc2906aa32f23b1c019022a453c08a801906a20d5464c45d58032025619d811518c60d5467c401980321c74b408763012a2fa43c891350e9a4a340bb817f0ae2175448d8c5517a6310c5f585cd091a1c1417f9136923718ec93b957b06aa25423c8c4010ec70064b40871d17d2025428387630f2244d43a685d5251a05dc0bf857112364d9441888870c621cac382863b17dd246e48d957b121718ec62547918f220d3c28385d507191e463188bd70c7645c45ed438d980e2ffc5f085cd060712344a543018a0e2f445ec890f12162f1c24685cd0e0a436c442881910f6471c25a830106060e341c987908ec7025453283510ec529965f4809500325a0438e874d251a15c41aa913502fe05dc2838a65156b4dd49b24a65929a55ecacb476386aa18ecb2b9171156909fe1a89608812b006419d809517ba29944989135251a05fcabd8c710c7a2cba04ac09504f70d4461a409597d20064615848d06761c7489a874d251a05dc0bf85710a7220c4419885310c61d8c34283551a0e259c2e6954d2be655ec1f983f504fe09ec6858cb30be61afc317856d0712118c68084450d52025261ac33b2a8930ae19d968106aa338a5f9ca6517b92fbe5f9917117dd) (q (ReplayFast.packedGroup 6 0x284650b86371421574e1c495cd88c60faaae5c6410c7e285c50695c98cf257061d693c4ab6f1344a4e89d50a022862ad9c61f1c3147de22891f6a67b0ac499e54e78ce2539a837c09f20dd24ae2b0892aaa5315acb0155198d0654624d0c67f134100f6069803ca69f037c9a755098ab65422637c56118dd4cd634095288eb7157499a458180c216021b1c2bd06c5111e030875a888b111c39c8444a6d702049b555ad80964572ad5cc2d0031568e1e6851b07dd565e17582e50199564e38d86a90e9555ee131834881571d2c16380ab069204240c854bd8a4652f2abbc74b0e9a0dacab7c2c326d1476e8ed86c8a2ab15d48aa555da9620bda0e8c1d1205d55660a3945aa62f41f498b555382720ccaaa8c6eb0dda0432aa4c0dd014955162ee83a50bf5187630e86f4aa7b123425b55378e4618a208fd63f093a047c01755298bbe08742fe4de3abbe378c721551f869e3312a8ec56d200952ee2ef9246a41b199436450ef8e4a43ba08dc1830236483262fd4bb18bd2c465889564aa1708840fd9164aa13163c32f5503874a126c26654e78d2e19aaa72c7212ab91ace35986cea79f41f49e74c6f830a31ba9e7c49f279d52c615f82c30cd552b61a79666a613176c2fe940726114e9e33c93a6a31f032c8c752638d66498a923c6790bf92fde01f924683ff1bc40ff8bf6a57300a495c540780b217ea9e3c379005d46e637f91b8a7672dec1168deaa75b03cc09853ab85da0a9a1c1c3830811246e37986f112354ea606185aaa6eb0cbc0af8336a6bf507436b532b866e0d026f2c5611bc947c6251810ca15f42bc860873f2185379625381850b910446088953d1bc906060c08552823f47c408f818302b20432991c72320fa1bd298ec2c10c494c6601a80729f533ea47c9940720b54c5e392955ca613176c33791d50bf941f6183907c8d6703143594fa9a6123ea283ec309005d3ec67d8907d04ae3e927d8c24d049e3ec270cc2c904790b4e15d82d28ed31bfc3b44de38af638626e9cdd31bc5345e68b868d1a294c4625991c709163842984c251048a3e72504ca1d141215cc4f9529593ae14044f952778e4a128c18486f4a3e315ac24e802f023e13228d8cb49235f0d3c5b851658e4a459265ac34f196945fe04f93a8a2eb050419651638de60cba6f1cdd50b06378a7d4d075280e3ea23f9c0650fe505260a49322a2c3159c91d40ff81fe040437a51378cee48ea1c6c6ff071944ce0e285a883b30764ab74c5798ae41d41278fa8a0df15b494a506b8e324f1a832c8f70c7228427f7c9a911cf239c31c899e9cd30d3c4d64e3da9ba48ec2b084089c6b08b488e4e17974e08b47344d438df230b2637c4a70aa5317e3808e3498b70d3c5b74c57849a095c7ce4c5586b61d8a629cca11a160b6c5a44c498cee313462486f90cee43c2626c6f9281d312613585db0cee19bcabb8408988705fc1a44c398cee30b62b3873a984b024c17582a2982b006c013806700da0eec1f44bf18036009c033806d07760fb2596c2bf05ed280631d8a00961718ec61f4abf8c7e2e02500c63f165910a6214873a861f0c3c25b49658e4218924a9c6ff0e0638f24a8c6310c7633fa495c1870aad247e14291e292370e1cb1f48a1a0ca41bc328906a8f23173432a4657891a122c70b4653ac2e564a326c63f16dd18b6246848b1ad9174644d95a48b9f077400c44ad8e3229c21c9c52d07e10e36384870b1a590cee3fe880e86071c5453843018e12160c249935f0e8109fe0bf834684f71a843a5412d89164eb208acd010c5e342a088c48d0926377a055d62f068902569e990e68033025400c81152b95006608a80950032317c1aa8cf4803302ac8a88115025a0bf413d80950032583c13f81112b521e442ba848d067509fe08a827b012a044408a809504f60064b0780ab118e15c480940ab822a04b437682fd0de609ec04a9175015645fc2b583012b52583c13f86ff26621cac2498885110620bc42f887b21c20c0c86b40ab812a045409686f322ea09ec376917f2c1e4cc405595a905fa1e4413f848b06771bfc3959595110a220c42f887b21c20c0e329864d236104b60969151022a4b3413d80950606141413f4303ab52315413fc951187104b6966801904f6025408a960f022256a42ba86ff184a1e42088c5070f2102aea86809b8a0a375a04ac0ab2a52195c37980950ad60c0413f8111013602542b585cd0156195c18286f3025a0d5448f8beb1886316c382894b0e56124c4428c3710be18ec62b9441182a0fd4a85865518a61a1428991f1099104b613f812d013509fe13f809a8223458404a83930cad026e19d80ab12c9025618180950156195c18286e701360d546138beb18861c1424684ad2c6618ec62b409b86060d542b086570de6061c2ab83f300321bb408884ff261e50742b880950b9a02ac18286f117d6316c38293c92bb6026c3428c531fda188a181c09504ff02ac9844111812a02ac32b8305022209fc2e68355184e2fac1818c4284ff044404a812d8156195c18286f3030e15842ab83f306aa09fc5f54111812a17340558657060a1b9c17e8bd3190232ec382811119b2123431d93ab24ee0e3cb198caa822302540558657060a3204382801919e2173437886e70de6061c2b0930f0aae15c41f9863b279233b4342812d2a9102ae32b86f30222) (ReplayFast.packedGroup 6 0x238c4ed86eb1f7a4c3c01391028e4f009c45c897b0e4e22fc28380270dd625e44aa9151131525e627f88f3293925564bd8727117e141c390834f12b2250c4aa9614917f009c3ee88bf06a6235245fc7270dda1bac06389c1117e25e496685a6917f13fc45f49c18e4e13fc375871d13de22fe47995b68e4f009c39387dd117e238c4c9c34f12cd261637692cc920f29140359093130922fe01387270fba25ec036806b0ae2241c4bc87130e321c5438b88bf13c627cc1ad8531218a1834848497993de146c36b4907920e1c9c01386eb12f615cc5028571261e440a483c97b0af61c4c38c8715130e14c42bd8a3700d601a450e89068fbb25ec4d488e30e261c5c4d6857b131d1c9e01387dd0e4e15c437589790ae225ec0368069132615cc27a898e8fbb0d3c3ee4997a23627ac2db47dd8e4e15c44bd80270dd61f744b6871d128e15cc4a68979a61e22e23eec57112f601b4034857b09ea251a24ac0f3092a1382393c7dd12f5181e1a7898e86430fcc334402786421c9c013860712f6141437584ff293a5194479c56b260915e6091857891b301ac034909b06364132466c66508150c86190897b0c0e1f7637e91ba89c701ac034950686c3518c00c43218e4e25ec30380270642138c1b0871b0ae615c43ee89fb0e361bac987835711991f7637e871f0a0a1cac44284dd0ae615c43ee86eb018e008cb1d88d903222704456c56b024622b246cc8d90aba431a46cc6e10dd630d23eec8190a0a284c08987dd0dd625e498788b48fbb12ac375806d00d61f7446c822d02e2425a46cc4ab290e4c3c47947dd932e08b40ed948686c31c6c1b044e3804e1f744ed857109c61c9a3eec97b004e15ec4ed85710e4e1bac3ee457986ae2362190c5710e4e25ec01386eb0642276c2bc857b0fbb0d5c98788d88afb25ec4eb8a130226076c46c4579804e1c9c19089db0ae2138e37584d9a61e51921bac12328c90c8630380270e360c841b0c9e30c7223ba190c71f0e361cf42b8872712f6181c37e85050afa15cc2bc84d912fe27ec17f94690642220c3e9832306c2122c7d889ca86c30d9c15c882109c61d841ba83c10fea1f741b0460f8c961ab226cc97b0ae6181c28285710e4e1bf426c872b11061f4c41084e320660bfc191860f129540ce38f89790e3e1bac9878357116913664bd85730e3e1c6c2b8806d00d601a424584d9207a40cc7d88972a06701b4034806b207a1c7c4bc822d11e53ec637086eb0aba30d62a8873b288a53d2393c7270c0e1c6c4ac863911bd288624584de8e4f181c4bd8027128e141406385a912da15ec393806b00da4264034904b112a42dc18d833912711c9e4bd8027128e25b42bd80c70b52181c282806b00d2288484d9041128e136c2828729128e25b42bd85270e4e250a510c6fd0c1a256439189391412122c26d894300d2149c8264a09912a0c6c61a9468924f01a418d90488c0f009c4bd860712ce251c47187130af625b2303c607004e249c63c8a090e3e261438d8a3313de56dc036806b28be425c0b890828c0f249c63c802713de2884504871f130a1c6c51989d50dfa13747d8860705fe122c43d87d506453ec638d8a330e3e517c4c24a21804e249c63c89ef2b6e25ec4ea8a211032284c7c3c11303b62352504c027124e31e44f789d5091625ecadb8a4511921c9a4f5c38908c60fa2393c06d00ce1c9c44c889f1032212c25995d30b611c9e37e806d00d601a43a086850c4e541c39349db92f628242bd857513b5241e8b58906924f009c4bd806d00d601a449388e30e261c6438a8fbd117e14944f5857b143a28dc483822d20ca40fa4f5c6e10dd627cc4f1857513b615742a8875b0e760eb4a2289e10c5e27aa50ec06d00d615ec26e84d5146e241c1169096924f249c03480670a4e05d4498c12328a5249e0138905124e27bc498852700da01ac033801b004a0fb41d68a29044e085c82e84d720bd24c64988905004e25ec063806d00d6019c293833907de26141168a330e36189c2d488c90d8a3ec2498c6eb0a4e030403680670fb2121c1f749278a4e01b4035806900ce006c01283ed075a28a411382171f0e40ca491c3ad286d2326522857b13dd22fe4ba857b130d009e38b88bf1192259c38b871d0dda1bac06380270a26495436b85a706aa24c41ab938911a9232645f871d0e421bb437580c7004e2874464851324aa1b5c2d38355124e0d5c9c488cc919322fc390871d143a1c74063851324aa1b5c2d3875b075a18c437686eb004e0d541ab892311924e260c3892b069609ac2054a1d818e256428b86d70b4e1d6c4aac3ad0c62255245fc71712f6146c36b8571117e259c4a186fd207522fe28d897b117e2872863c63911d522fe36b85710dfa40ec0ed88bea077141c8dd4a1d8e2e28660ed945293871c740368069093e270a4eec5132711270e2cd84fc932f01b4035908309ba422a4bdc8f71386286483589c31432557ca26899712f6270c50c914313ba238c036806b00d21c4c38a8a1d218e0d6c84784dd207551364e18c7914314196269903c94230c1497b49c393864192506c67d05da1b2a4e1ca110c7e572ca0b8a0d13862874a2685d9286e526c4ee83892c23457ca14d2f11109285e39195370de20cda508ca171422190450c4a119422285ca14863d14195826969960384d6465a969c67725a5))) (q (ReplayFast.packedGroup 6 0x4ebe2f086a30cd54e2604982a6a4ff1bec93f5387ac02188a98bc6810bf94c162b483b3098d4a7e98b802ea52b1c742d0874ca50307241a3526d8e361a8c312523f893e0e0a220c6f906fa1104340937aa473009400f9658a42307ec95851cd8c762bea8ddc1d327ce46d60f29306a2d7125c8b1c725028213e2881c6fb287d433e2ba944aa18f156c2b38190a18b011caa450998a0e5a52849c493272d41c6a4a834aa0cb19dc1358349068a1bc408492d90cdd41762f094e6a0af19fc301504d8ad61332825c697253d4126163920284670ae411950418dd6458a3a9c45f0ea540fe01c8371083250cc81ac0d100e140ce8198253049241d2819d069049a416a80fc57521c220b4b1487409f7b15a42674e77975a39dc5d78bc10c5e2eda5f6cbaf169208645974bb58426085467c4bad9f7a2ed45d6863517552f1e5e38c8304262fb25e3c217042a2f1a5dac6310c762ed27dec6390c7e190473a4fb1809657ea73bcfb11cfa18dc73b4fb18c6618f47434f8d84ae01e27c3c03700e539a6120823d065645b261ac0f9026130662ed8673183130762b19280983352c43d74c178a660642608c4d70a112f2e1b9845707812c7e0198072948b041c0a549d780b200bc1d289d6866b3f3c7e08fc7066a3f2251bc7ed0ef928a602582270442287634085fa9237246c1a24a1384060b1411d4a099cbe37d42838e76940b0dfc1e849fb8022005c11549f3a95e1a422bec6730af9018e0308063064527ae33e82a093cf0b2412049e381ae477c03849cb8ae616ca3b2d11b0eca51a234ec69d0c4508a602c9211045127064e58c111382307c58f86390c7e190460c8c17183a281c1c483ad22e2303c4b68c209397272c58f49db889e11ba4ebc0590451272e4e08c1f0c7218fc3208c19182e30741e687210bb2281cb5483b1236a18a24e0cbcb13820cfcace49c18a6243fa1c9c481072526fe37793af0aad1d169c387449377158491d48398b1605ec3d18838932f1784312498b880e15424c3c4a309f125fe49c834892f3187c1f6497180b24f1a4b6c5032c212556034964d020600ba4a6c2ad299512de18884b6929709c4131801892730704901493180be45ea493c1bd09aa4eb2483c45d24a5241622884d724a523661bf911126a617841e848c988ae0dcc1df48bf883249b245ac10325b11e3601a878c914f06f491c484386de12c41ca47278cca5352303c0e30856028c01084088afb176c33545798d321b2a26dc6990cd5108e2ae94b286eb035c03841f792e224e202ec97b03ee01741ba842312da15ec38185272076250a26cc3ad0d024f12211c02703ee01741ba817109fe25eca34888321c2221440c80c70b52108c26d84d90a4e15f226dc4ff084625ec06385a900d6136cb05898689b701b403580690af61da485b908b0d0a1834196862712fd108e06385a9084625c44bd94691106438473484d980d615ec39391b6884701ac0348422887717849694375928e181c01381f700ba251c4f9897b09fe404c4f980c70b52276c37f84ff0a4e26fc26c806d00d601a424486ef0de618a41ba833906650dd64f189750e56252c44285cb0ba620644f089e7096619ccacd405d80ba0dd44f7405d83ee05c40fb84ff018e16a44bd83751192259c02e852713a9108e182833280bb291438488a700d601a402e848b0b6621144238819104a446c50984e109be010c7c38495135222d4196890686eb14c40fbc375018e16a44bd806d00d601a42bc84230dfe210c8af888321c210ec2bd91b7219e426c826901f11b20ae426d860d01e606ec09781f7247d210e21185b592f6141421dc947069e0d5c4c781db1185108e4bd857906ea031c2d4843b108615ec28088e31f1a27544b38901140a22fc2da8845105e472c0bb842313ee132a211c5b5108a20141c483a71376108c1aa88d586ae21f245fc9670a022754036806900ce006c012846307d20eb45148905044e085c83884d72069210e0138842887715e41ba80c70b52009c21d8843a27227ba21dc97b00da01ac034805d0af61c244718f8d219e426c826901f114e00d426d80f3116a27544808a050b662114421882f21c207dc86b91cb236e0dcc21d91cc916b136c384857b0b662114421881921c207dc88d91b706de10ec945457986ea009c2bc9139148922c682384dd215915e64f9897b00da019c2829469110a222c40c884b0b66276c480899713ad0dd61ba896d0af20dd44f9810f12f6008c00d929513ae04a4509881f111627cc06385a928d2291447189db261e138e0c389f686eb031c2d4897b06ea138c2bd88e32b6e058c86044e38046006c1ba8129128e0d3c0ed898e86eb138c1ba89468e4f249c84544e389c6276c06385a90e4e22c4471893091631c9c1ab870912f61414035909b00d2413403690cf09b6282406380230246064482b81b501f2464c3cb87a302f11c9e38488e312f601ac4b3894d0a0a124c84d8a0912721c9c09188b08e4f031c011819303224fd2271c97b018e16a4036806b00d2126445f88e30e4e1c2445a89670a0a433c84d904d09b6282449c88f309c6440a45ac8e30932009c4bd88b506ae23cc46a48b58e1201b403580690a0a433c84d904d09b628241ab806b093201a4479940911691c9e24c8726917f126406385a912f615ec393c4d9128d009e39387170e26) (q (ReplayFast.packedGroup 6 0xb9c014823d174619f4177968911ee2edc6e086e10dce3bbe0aa83369b831bdc1a08f470c1a3c625dbc029047a00ac01186e10dca0f44066813f274a5a340e481671de63c647a18efb03e209249154ba385ce00a411e867d05de5a2447b86f9253200ac01186e10dca2e8c1eb83dd07a20334241813f274a5a340b38f051e8a17c4b4b4ba3ad121be494c8ba3176e05cc7824bb78df24a645d18f0b2d12008c37086f70df61b942418f111412055427c8eed09ae2e325d1c2e705de5a2447b80230cfa2edc2418ba2976f1be41f1817302ba146c0b4968d1e8a3d3c7798f470be213747144ba385ce00a411e82ef2d1223dc37b86fb0cfa05545db8f6117463c725dbd6970dc21bdc37d86e509f22e346e08eef1dee2e8e1248b7f1746141c5db4dc18046137426b8f711e4240bc0e481f104923d4c9158efe971b38cc31f8b8c91ef1be494c802300521b8c37086e50d8a0f6c1f0848108ee0f9431180cd047a04dc27c88f71dea3d547848f591e363c9426b8249171923de37086e509f21b8c31186f925321bdc37d8f651dda3c447858f2509ae282447b838f1b813d9637186e10c4617c4b4b8f259e4a182c3068f649e4b3c943048f1cad2f1be437b86fb175628241248f20ad130bb417782e72d2a04e401186e10dce076419881632d115a5637b83411d415a4e0b58ea0ad1f140c677568d80461b9c372902f03960724086568980461b9c372962f2d0b070cb41c1c1021958f68e2846eac5f07b42968482a81b4e049be82a4a6ab10ac7f652ab805a00849554ffd856e4d524cbc697132d3e6e00a83be9f273e6c12782491f253e6e82d82551f393df6a6b8a1320b93dee7cd8f7d049a3dea7cdc24f04ae3ff27ccc249049e3e627c8d40d2c7a09347c14f8f9f3658bc7c78f9b2c5e3e42b3dcb352a5e2da27cdc25304aa09247cd4f8f849a3e3ab38c67129621a6c365566fa50216a2b36c52f0a3a168ab33c42d0a824faab31c3d30bf553e62db94f9108d1a7637786eb0d39595e24585030969594e1d694d8ac87158c28f9320ac830e9c222554387ea550c29b563d849e095c813485b8dda1bc431146498066192481a885b0ee958d6240852d07dd58be127825704aa4162a54d4a90d9158b624f8558ac3f19f491d547589260fd4b0f88610ca926862b483b328ea2682b14c68321e1588eb1182672cb1588e017818f2c99586e015826b061a49341a5818f0811545e34083b92a2d585e13594472c230a94b05c0e1014558062ef821d13414ca637c9328a413166c90454bfa97e171aae9d1cf10cd5526aa48cc4ab972544679863519ed567607981bd0261566e9098174aa930e3c65955078a9a441aa73c0d901ae3cea995c0eb0dc21b9c37b836923ea4caaa59cdf9042e2e0aa4ec4312569526e3f78826a92b1be437d8de916f6085c65d49f393e60f128fed1fd119151960f8945f855a08c29c3d1fd00ed4c7e2d68486a63b1fbc3f252af88620eea715c3ed07de5194700c43925692e060898cb2948303544648417255d28ce37c86f719f2044c58049ef83764eb24f0c0d9233d23bea4e89ee89071cdc39a8a3283a31be437b8735090623dc4f088ef16762e445c581130a0e18ec5288b8903a22e3a4f0c6f90dee278466a8e2d13de044c319863d15c238cc71d94b30dee27bc39a86e30dc2073490181d9263a1b2a0e8c1e7090207424f0c4ff0e6e1be439a85070c8218fc70e8e2b13c228ce240931f240d23de37b86fb28be377a241c4ff1702120c700850711ee2e0437c86f71466044c8ad8b41148218c45a14a338df2295c31d863114b6290452c48f783ba1be447b8ba1146604aa700c48309fe2e0437b8b49022629740ed91ae97e312143684a338dc61b841e6949a890713fc519848294831b8437183cd0c461b9427984f903961cd434f94951c0128ce5c086330c7e18f437b873517e229048e986d1270e34045198113161207348ff53878dc651ccad1807d270d290637c86e30dc21bdc3728a411cee0f34ad184f90c4618a403e813f059203325f8cb810c6618fc31e86f90dc61b8437b86e517e2290473b83cd09f2188c314813f24092fc637c86e70dee1bec39a848508ee2fc49c38d0102262c240e694e70d961dfc1a254e78dce03341638344a70f1b8c37086e5079a13e4311813f270d532e8fa8624a4071a7c90154b38e6a474c0ec54af8d3e1b2a9c3c69f0199120e27f8b810df21bdc2418cf902264e1c580549b8c4618a416481d8a8cb038c06e83eea70f1bdc37c8df599f2076cacc448389fe2e0428386390c82120c6fa806d0c721be437b86fb0e6a0f345048e7728ca079c2cb902e9beb13fc39b86f90dee1bec1e68a0928ca171a241c6e50dc213fc27984f903961be43718df5090638049c394658df21bdc37d8a09090239da241c48509063982700c069019937d60aa83ee97031be437186e10dee1bec39a86e5170238046fc89c70c7219046fa9465293637da700c6e30dc21bdc37d87350dca18cc31f863d1c022754a578e0a97031be437186e10dee1bec39a86e511d62df45c1863b0c622e045bf94af879a526e27c862309e6072c34f80cd292b121436880e707dd519637c86fb079a37d2a2fc6f90df6375c31f8b789087010c42154538e460cdaa26c5e10cd551164f394d70d9550ce0e281c12c7550261a1853b0525) (ReplayFast.packedGroup 6 0x3c4e06c80709dff036c35e84709dfb0b1c33292a908161034016854728c609d277cd1931f851ee60b98fcc8ea7036c15d824b0ea510be2128abc85bb19ec36542338a9a4442115cfd125420f6c7bb40758c0a0714036861f1f8e0ab4126822b254a03347eb80e51eee01d41198fd480eb02142278074846703947bb861f1f8e093430281c51d663f3c16e8fc1085e0c6c7e88233230e4a8216ec3cd049a181416e831504664644239c76b1f1908ae30f8fc7049a0ab430282c70d521a947e4808303ea466411587b9102a07141e685a90b5a16fc7eb86bd089e11cc7ea84131fd910be1bb8eb32cce10bc980840a885f599c759842e85bb052c16e81050c353bb68f98fc09dd3055c7e64ee7a7023f223e5c2511f891f263e487cb1dce4cf23e5c7cb1dcf095c447cf770f9f05b47e647cb8f920ac435d80db28fd1f2615884510f961f243e791a30ff6205499f928f111e0db41b9864b0826102c7ea4edf89d613bc8b64ed3840a0d12767d07d22e506062b081809d6b124caa14dc18ada110a09bc1371b823ad40b1817102ae3a5c7568e9903a2135c26a8ea71d5e01b47674eb5826e3a846e0c2ed1d6a3b4c0b78dc09da70bb437b8eb50682055477981611dba019c0e884d51e9e3b3e0e291f89d6b05b40aa8eb49d8b0dbc99f4eb78a360f4275ac6e10dce0cc260ac6f9241d28b6ad9861f005a0f421c9c167066504de8c48136856706a49574137826e00dc17782ed07260364039876b0f2a28b476086f706820c540ab82b31d6a464c75b4a2d8726036409b803700e61db43bc84630cfa083c152827727164a2420984171d8a0bb4177827710fa0e4c06c8137271630540b18277072603649c58417082604dc01b80730eda1de494484630cfa083c1528ee1145a3b9260ac41308c6065437c86fb02e20acc77f81d111ee305424142b383820aca762c67d1e8a3d24516c379241a102a1c9c67d026e083c1528a2d07253b0e5b48ebd869e2d0272bc35314ad28b60b1814d0dc21b9c1988a131de63b047a18f1901a20c6c8f0439380be0bbc176827707263b9c75986c500fe034443e8b1f1dd6064c3b588b71dd211845168ed30372213415e8ede945b12047514393826e0bbc17682770726055c99586e703820d1a1c9c6fb1d8221f412a8193032a521c77d81c12c5d0ace37086e70dee0d040ab91f5066d04de15980d923123bb414692ab05ce1ad409b8393145a3b148cf8775102a11bc22984511d9e51ec9b44a2d826e462477686f900b2089c0fd8ebb0566009406c82ef05ce484c8fc824f1d6a06cca2b8ec287271be437d84130726161e02c83ba8727104c231806f1d8a105476483eb07e2102c28d905d07a104de15991891dda0a34955806f026e1bec17782ed04ee161c516841b10fa064ca618ee1032a3bf41c98ea2945b03649c5458781b21be437d8059205d0ace8c48eed051a4aac37c86fb04ee0acc02c83bb082611dc76582b781a24e2a159d18905ce0adc1598ecb0d8a3b44230845f1d9e51ec95242b3856e02c41768eed23120a34955827705664e2c43e84130326102c2c386c5116e28b47b684611ed528b622d84191eb9161e7ab84191ecd0ade8c48eed051a4aac371867d056e3b2c362866b0b0e3b2423b840a8b0f1b14768828d0cfa1b8c3358ebd0dc20b9c328858710f23b1c3118609145a47e22c3ced10e6e1b8437281c1038a3adc2a9874b1d863b3c39f85351cad0ade13b80d127164624776828d2556017c37182e70cfa104c2c38ecb1d7a3b143628083007219ac768840b056e3b241b880730ed61fbc426933f036621e4763458788264624776828d25560bbc17682770d6a0acc2058ef908323d5c79486c51eba194415b803300fe017c039887d0ed6064c3dd87e30ff6213445b825d1ffa3d6c00b858707fd3be6019807f00be3d9c79586c51eda0adc039887d0ed6064c42681b3090207b2159c033051a1b8c33e82770c964174335937d0d8a3c7c79681f50566093c12e91ef20693bb68c4805f05de0b9c17682771d7201fc068803300e621f43b581931df23c3c36288b71e2a3c4c23092131dda06f442682bd1e0d3be68c48eb90066034417680730eea205413b887d03264e2c20986f90df60bbc35a841708363c34784837928720eec785805708a23b5423881950b5a3a8c77c543980da118c8c48eb9006619f435a83d50d923c44ab78f1308a616bc5d152af809e04a27aac0530df21bec7aa47fd882a276c328880f0ffa0ff28c4c28f03f140bea1c938a9ecb015c0944f5586f24aba792c60d1e01276e20a89da9e3b1cdc37d86e50aa2374c7a74ef7a312467a09bcef702c63bdc07d80fd1df61be494c8f05026e00a41738ef30dc21b9c1988f4304763c6412381f124553bde37386e52d0a008c8fc4dc18dee528a5d1c0d908e2479403948f78dee1bec47b8ba30a0214146624ba391ee1bdcb47949491ef1be437b88f7292a140c7318217174d23de37c86f70df6140428294b2826f0bbcb4482ed0df24a6401186e30dc21bdc37d82e711ee033409b8dc10c522e8c1eb83dd079a0d047828f451e9a3c642f8824916fa2ebc77ac5031715370609b80290dc21b9c8e1816d06612e8e373945291ef0b9c014823d05de1be494c802b00461b8437386e5174623dc780860d1e160f440668bb7827e4a049d248f785da)))) (q (q (ReplayFast.packedGroup 6 0x6d41b2c0f10786111a05fcfcf02ee001c7e98105004603e42c082c9017e08ae2288325019902fe082800702ee160416494870c2e3f040da80811fa601841e180f100560074011802901f23acc3c380bf0fbe442c11588a727be3f6c26883650e7a16ac253932304751606aa8885b0c461bbc08640758212042c310400780ea04147e0800723263f1a003c075062a00a48e18a131f963f243dc80071f9d0fde8fa8fc686bf04147e080f901de3f3c8fa831b1f8d0b4e0dd8fce80eb0b4c88587710f9e3ddc03a8fcb066b1ee47c642d39f9e04147e080f1037604ba03ac1051f8203c403a82c305820afc7ee8fc71f9e3f2430587c323021e74945425fa31a1f0a03ac02301f247fa003c083020a3f041e180f1005203e40dd80071f9601d47e382c104b6111c9f08fdd0c3e08f212dc2c1045700a49554075820a3f0418d81f5000e3f2c0dd808300c20f0c078802b04561efc3ed91a504c20d943478fdd05864db47bb94a32315001e0828fc10376020c03083c301e200ac03a8fc304b63f540038fc7063608ac3ed91a506be0d94227845906ce1cf47eb8fdb116e061487c40079d6601d47e181090216188412d8fd5010600ac01483d11eda134422d80071fba0c544f8425b80ea3f0c0858109010600ac0148eb304b63f1c31083d11eda13443e08007820a3f040dd83c301e20b643cb879d22161ef43ef877106be0d943e78f7705a6098412f800705a201c2169c73d0c961a3c9928fdc84b701d47e181051f8206ec0418061078603c401581f5063608ac3df87db234a098412d835f06ca192c168823322fa3f6c3da858922160b62115d19d0f6604d491787c280eb04147e081bb04b203c4115817d0a661e6c7e380751faa4444325824d066901d607881051f8206ec115817d0786020c299879b1f8e0c6c2c08fdb03ea0184015807507a213448d493df07ee46f203ac60505a601d47ee479b81060f0c0828fc10376018412c81770f3602fc8859373107e00ac01487a51fba3db4302861926a63f5435c86510d213db60828fc103760f0c078802b00520f4426888d9a3521f0618a823e8f4b0b2430f87c08f37041401580290f3627c430f830923e20f423cdcfdd08c2116c7ed8fd511b24d4c3789116845704147e081bb010601841e187a50f361dbc8ce80bf0f523f1c7b682c91fba11547eb83d304553db60828fc10056008c01480f9019a1f0430f8fdd08aa3db23e0c24307a20c5426893de8f531ea43ef87c10f4a1ecc0fa831b274608bc1689228a9673f1ca51c0f9049a093c7e58f571eed5256208840b0abe154aa43c02301f251fe06780cc820b040c08283468c43186431086f4a60300a411e43c387864c047ee43c38552008c1e1802b003a00a4759963f28fe08f430ec6170c3951fe0158023003a58fca3dc10b068d50e63748668a30f479477f42bb857613743089186a7c3115422f8fd710f23f4a43bc1bb0ede01849158f491f921dac3f7800d002a213415c8fc70f9e3ddc9c086050c3e21dc7e94ee783760184915800928721dac3b787ef0f2a04cc09784d1001a00549f08fdd145a3f4c22888771e9218147735439a45601ca004c1bb00c248ac0018009000a00dc0978fc50f3e46749be87f90c0a21dc7e9861f1fba4f8622a82bd23494e2e1258374a6db03e49a8c2c31ead4d2e8c087c2a457036444743c3a6963f1a07cc88f01f23f1c12781c303823f047e18fcf06360f0c915910b000e1dc403b534b85723f3a92ec76b00f1464e18d8fce9df3199492e84108f73035c44743c38386070477c8fc081f3070c3e78fc101f23dda1b1c0d90407114c49840f99f9e07147ed81c11f861ee40658203047a08ec1e18605062a3f748c98461057a1e7407c87df107e035c1b1420383820814101834c907b07249fa47b98f9e3ddc0d980c301963acc0e2825504ae3f6c7e28fcd1f96537c9b88329064e0c541958fc103820da49b68fc326a20be4146919320ba1e5c3d193e102fa3f542999566878756cc7e9883d019608ec09e8fc1078613740e28fda8787032c11d813d1f820c5411e8605036604cc3cf910b0ff21dc43dc8f7700ee00241e1483d819608f4ad98fd304760c5430281b31fb204f47e084d702661e7c88587f90ee20f0ca6383c500123f4422880771fae0f847bb458d89a6241c2c6883d0fe94cf622f84551fa60f647eb436386c63f2a008c0111f920f1c3029380a657284c0418fc881f303e404081b301961e0a980c2bd1f9d4aae18a823aa51f0aac920c0eb1f9548361578fcb23e703bc8fa51ef94263f228f5c1bb1e91478607592128fc3113c1b883fc8f030b2435646958c0a08d47eb82c51f920b047e582c91fba01841549373107e1e0435c86948f03032c39e873f1fb616fc2d44235858a3f2404182c11f960b247ee80610552032c06d84550d761e243c087e10f461a4434a86510e7a1cfc7ea8fdb0b5614cc2a68fc326a205f2009c1bb00c20c6c8cf91a523521ecc0098234a33f00340079240a3130aa41608fc71f9e07d418d9187846a46349ef51738d7647aa817cfdd08be0f347e942d388b60b4a7fed18700e111ce06b84729edb033c7eb80e91f1a3dda7adc015002e04c48c682308fef1fd43fb910b230204c400982309eaf019c07380cc9e93020c15a91a49e5b461c03c4f2b86f64d2a794c6bd13b5) (q (ReplayFast.packedGroup 6 0x1cf47ed8fc30b7e169c13092fb0a66005c1ff8fd486cb0aa41648fdd058a3f247e7835f0f9e3ddc3dc845f08b6118499e8fd31faa3f6c1e98fd125421dac3b987cd05c60d9c2df88b70326495c7e1823310de4beca83857d08ee50948178e7686bf1f3c7bb87b90106017c32586511faa10bc7e8803900e21dac3b987cd0d720b8417182771f9a0d9c0ab8fc1037621342308fdb0b7e006445b4279806e094413c81f3269a01c219ad2a11fa108ae03580f90199086e155822a800b00147e5417d848e07c401b8f1304361eb43b940058f9e3ddc002860502fa001407c860b0c1a3f747e98013858654b2002c01300090b6601b8ffc80271f3c7bb806b1f8e093c03480131f9e0ae405f40058f9e3ddc07c8005049e0fda002c7cf1eee03e416c8fc70efe03347e4800506533cb48cc42d981f247d20bec17d1f8d0b4e8b6823c85770abc7e7425f805e0ddc1bf8fd113b63f5212dc04b23a908ae13c82e083eb0ab4228860d1dfe20448d187b3249d04d6228922c826703e409a8eb31f9607d41e884d109e23b7c7e083350ed61e5411f831505a604ca0fad22b005a0db41bb837f1fa23f5422793811c323f247ee86bb0ff905f607c8135a3ea535c0778fd7020b3f3418a83291f823b9c7e740bf9f8206ec77640af8bb61802009c7b91f9648ac7eb80f900de001443c8fd31f82004c26b8fd902e23f32009cfc10f723f2c9158fd701f201bc00288791fa602c405680af0f5e01ac7e394a30c1a3d6c3fb83c0800b3ddc7748fc10f723f2c1608fc71f9e0c6c12782c31fba182c15f8fc9233246443b587b5221602b4097800500ed004616187ae800f3acc01580071fa602fc7e181090216004422f845d08ae11447ee8fdb1faa3f5c2a684110812198437a874708ea4bea008c0071fa605f47e3802300263f740088fdb2ade3f2c08287cf1eee18344a6410580263f740be8fc700223f6c01187cf2ade3ddc1258fca8027004c0088fdb004604149b48fca820b001c7e9817d1f8e00447ed801300461f3c9528f770ea63f5a009c1f502fa3f1c0038fd3020a3f041e181350456004c7ee413583ea05f47e380071fa604147e080f1015a48ac3dc8fd71f960d7c16182bf026a3f747e4879d0c224d2a115c1f502fa3f1c0828fc1078603c41638fcf1f9206ec18d9200802718440098fce83eb05f47e380111fb6001c7e981051f8203e426884d71fb207d491587b9290e3f5c7e585bb06be0b0c15f85a51fba3f2430887c328b2096a0fac1051f820b4c7e781051f8213440be8fc7078603c418d822b1fba07d4223422b845604147e083c301e2111c0038fd302fa3f1c308868500223f6c05f8fc30056008c07c8083010a06747e48fd50a9a104406693a90cce2ba2115c17d1f8e00447ed80bf1f86001c7e9802b01f208ac04180851f923f54163854d08223f742d586670c222ba40ce422b820a0d947e0417d80223f6c0038fd3020a3f0403083c301f205f416282c105923f247e78fcb1fba020c0dd87b90f12200412d822b09a2135c2d285bd1fb108ae1158605020a3f04030817d05823f2c3dc83c3058a3f240418fcf037646948d18007078a3f4a12dc0bf1f86001c7e985330a9a22047ea422b82fa0b147e4808307860b047e587b9020a3f040308fcf03761e2440082c91fba00447ed80bf1f86001c7e9822b09a2135c7ec85bd2a0e441c7ea8533110108ae0be82c11f961ee40828fc11f9e06ec1628fc901060f0c078802911b105f60be80071fa604147e080f100524c0430283c50fea442c11d831505b23f3a0bec88f020a3f04268817d290e0f0c078802904560b4c3c1422b80223f6c05f8fc3005603e404280031faa01cc2a684090eea169420988150b5a11b20bec0111fb6008c9528fd680233f3c0038fd301e204147e0822b114e1e7c3fc919d02fa3f1c0de84dd00c20f0c12d91a91e92004212dc7b91f960b04a43422b82fa3f1c12d8fcb0f720c540828fc1037a001c2b880bf1f86042c014823f047651c434a417d820a3f048c9817d1f96001c7e9822b1fba184412f81051f8206f426e83c301e2521c8cf91a884bf001c7e981051f8203c415f8fc91f9e0c6c12f88a6845705f47e581051f8206f40038fd309ba0f0c07882c3290e466c0fac0bf1f8600ac115417d911e1ee40828fc1037a001c7e984dd017e3f0c1e1802b049605f43088fdd03ea08ae04180851f923f54332818f082107d60828fc1078606f40038fd309ba03c48cd417da57a27ec1e340bf9f9e07d47e580bf1f8e04147e0831b02f907d60fa8fdd017e3f1c0828fc1036a02040038fd3078603c401180f90586521c06680ef1fae11448c9844682fb05f43dc8581000e3f4c01180f9045505f63dc81f51fba02fc7e3810502ee55447e081b5000e3f4c1e180f1005603e41638fcf1f920c6c3d4858102fa117422b84510a663f6c7ea8fd708221a9c2d585a7094646b20fac0bf1f8e04147e081f51f961ee434741f58f0e001c7e980bf1f8e18440828fc1036a03c407c82bf1f923f3c0fa918906360aec26884d710fe16247ed8fd90f6248ac3d18fd7292205f23c3c02301f251fc0828fc1017e3f1c347d1930b13001c2c48fd2817f00a405f868f0f7252847e5468f817e1a3c01487c10b011a3e0038fd3004603e422f84511fba48147eb458988be16060828fc10102) (ReplayFast.packedGroup 6 0x51747e3c2c929bd3db6381903a990f15c468486ff078531ce1f8923107dd2a3e7ad8ceb0a0a31e468343c39eb60f0c26885a319d62a3c6828c731a0e321c2938fcc990f3d6c675850528d2222c42585b11eb633ac2358caf25ae3f32639cc7318f23272639ca8f1a0a3d6c1e184d10b4631cc44f884b1ed931ce6848f5b19d631cc8db8cfd190e0cf49d84f6d86ce3d6c6758f6d198214042d94f6d9f9624ea547cf5b078613442d18ceb1a123f1caaf8d070a0a3db45478fcb1f9b40ec6604fcb893222b27e3cf5b078613442d186eb0dda3f1c6608fcd1a0e13447ad8c79193a0d4c7e54fcd9eb640ec6754fcb83762a3a7b6cf5b19d651a43b4888b0d0a212c7b6914b0b613f1e7ad84d10b46157437585270eb61f641ce840b168b155c0e485a8878733441e191431a0e3f1c7ad8ceb0a0e33048a18d07168a3f2c31c8cfc9f97450c68395c90c7e33d27e4c125075e132a7e3cf5b19d6404c6844fc5941a1944342846328353f069c083448da70c141a2938128f10f0e6688fc119ea450c68386d307853f0e2ec93ff2b8e188a7e0cd050c7a2d127adcfc11a0e3d6c1818cfc9eb73d6c682863716893f067ad8f989eef3ddc6834fa78eb610bc9634f999a0a3dde3208b449eb73d6c7bb4f97aa4615427bbc481240e474c075895d03aa03327adc67d1eb62f627b6c67d29153d6e0f481dd12753d2624091da9e570d4c5474bd997b20d6400c8a8e9d0f044c25c4e859d0a3a1c3468e8c9d0b1a243458e849d233a2c74986871d2106062ce81809ddb176c774c3a9286d3b9e2b484c69dbf4ae4a614eb38dda31665098344812b0fd404a865497d719d487840af8ce602ba2c4c14122ee162483e950a9753166c3a64b21a2ea45bc70c430f90320c3c43d4a37807e0e5451b808c946b04e419b49fb801218924f8c50528d1253611182270cfa476246cd2232495229e8a18340911f1b0c39d43078de20c2418393b9286d220694a930690ff0ea482b4877889a157c2088444907f1a24af9425b851a096a400c71b0e991ff63f8876d077e02c403947f784aa17c403b943107311f7e07a878c8fb7015402881b08f9f4a9c46447cb81fa06423e4c04f259d1f0e07e95348f83037c3dec04f01451ee628d91e68f6b1a6494647b18aea28d23d7c66f27da0a923d6cde31ce51ea633a94488f4b4be42ff479d8cee09ac152479ba18e1cea3c3c67110e2016493347839f323e9c12a90628ea741841278f968d2b1a643a546938ce2412c82e911527f11a3e09e8667860a0cc2330c6970875194633e92fe8c231a6c06645bb8bb22c822c4c055009605d22c0c3cd27fd14e6894945288b719f4368444798e231642358c1e87ff1bac379833087ef0bb41b543c787ea5a4484943c399fa18d4682427980d609e21e0c3a71f790db6340860086cb1ba437588a486bf124c29c43358f1e0462192c67304e64ee4933431b8dd606ea15dc63f171108d628190f4845f2fac1aa8c80837759bc987413397523992082c67704d619ba07cc40524d102fe07180a081731a0c8bf40098de21ba41974007804e4d7a002c453037e2132001c007062a08d47e38003000a4a3c8f74007800602fc7e7800501de3f5c11a8fc7000e3ba47e087cf1eee000c05e80b9019e0af40048fdd00e21dac43b944e800f001406294b300061f3c7bb80f91f9e0abc9068fcb1fae041400340bf85763f2a001cee9000a033c3e78f77000606ec1928133017e3f1a0ddc22f1f961f3c7bb824b1f8e08bc7e580030f9e3ddc0dd87ca845f000c05d8ee91f82001406780c50f9e3ddc0778fd702663f1c7e794a328ad04ce1178fd30f9e3ddc22984551fb63f7430f8132845f00142288324837707ec00280c50f9e3ddc11e81bb04ae3f2a0ddc005018a03e407793e11fae3f74228861f1fa5000e00280032481001e3e78f7710ea09547e24003800e1f3c7bb800304a2092c1b28fc503f63f1a001c005019e1f3c7bb8ee91f823f3c0dd800328ae3f1a001c0070f9e3ddc00180371f8a07ec00280c50475000e7748fc11f9e06ec3e78f7700be0014067917b000e3f3c7748fc1000a03140418003001e3f2419a8fc503fa0d941af876b232208bca6f8fc6845f0c6c1174365800a03143e78f77049608ec7e3435f800a033c3e780711eed0cd60038ee91f823f3c3e78f7704a20cd47e3831b11c90cd699580079f9e08d40038fc684bf16f4a834007800e003400183151dd23f040dd8005019e1f3c7bb937f00e5001e7748fc10376001406787cf1eee017c426876b06be097c00383351f950d7e1928004800f3ba47e081bb0f9e3ddc00280cf0182001c759825f1f963f34193832b04f23f1401b8251126109e60fd8f2a84bf1f3c0828f76846b3ba47e08fcf0376001406787cf1eee093ca2b422b8a0a141c6ad420380723c4a002c00504063f1c15687cf1eee092c3dc8ee9017f02fc7e7420384560b247ee800506be3f5c35d8455058a3f240418fcf055201ac3dc87cf1eee001c07c82791f8a07ec1b287c91fa6080c7ed81330c0a0f3411c814b1f8206ec11a42038f9e3ddc02f8007037e080c4268031101a097a1b2c7cf1eee095c002435f845600143e78f7704ae0b247ee86b905520b247ee82c51f923f3c1af87b90f9e3ddc1b2925d01061ee43e78f7700be03e43dd87e30ff6213434981bf036e))) (q (ReplayFast.packedGroup 6 0x14ac7f747dd91ce26a43ee955e91cf263c4d28007135a505c473498f931e26a40038c6b1359263e31a899f000e26b438d806d00d618ec9ff899a8daf140c88d4007800e4aac36b92ad0a36263a36bc73d00ba1cf403680690dae516ca0e90d50fb94aae0ee88b8a1ab51cc31a899e800f269439e92ab131e435428d8006a1ab019c240851921a94aae95589a48a571204033852b21a94ab639e84d100b94aae39e84d100ba1204296942aa54f09cc1a54c6780ae319a94fc6770702447a51ed5d5147a2f5253bca7706ae2f6a4bac7030e0a25d28c1c6f10dda1bcc314918310b54a3e0339482a5170fcc86b526d875258aa933c6e90dd614944524c3d8bbe07ec2fe488191024a3261bcc3d186e140c613525d882e219a900c7350d91464eb2f919319b129a61ab8a689fd701fc0428fea8a9315241c150478e4a13e4a2d86f3208d28a65149200a38b0fd4ae84dc996ee373c31e8dc885a30b4416d8c709a5f1c0c697408f889e105c23691c5011d495e33e9206a49f158c26744cd893a1332823d0ef253d2efe3438bbea08b41142d79046a4973ff42655241892635721ccc4b100860e62916c6f51783129c252802e94532f040fd804b044e17645144075879601d401750638dde418a5e0cbc1240307ec9c0804b24020882906ccd312da3432902cd67069e330a5e0c04b03f6019c5e083d7245a481430b8c15241a019c9028bc100960e7c83e8346a45f140c2838b88a45b07eca5c8226978307ec11d82c914260f5c42d834485af2f0459782d716e119366cd864d1b5d48ae01d819526b948a61bc83a90afa102a907c4550d7611c2906c39f2772042c991520982024d1411352058096483a900c1fb0096019cb2c8227005617743408c1aa3df07142e351e7867a1c649db443f887e4ad255ccacd04d6465c55c8acd04d64b4c26d86a323dd2ae65668a7f04d655d49008a7d06b61c2c90292d30d0a1d0c44d87d7068a0bf455c8661151a38d45244ab9959a09ac1a2830b061a48140828677117254848f38a8b157225c42fd51efa3de5482902d603159948065088acca3eb190452451f180a2089a8f7ca8d0c6e29228f3c63d14912ae6a23879d015e0384a4e42b995720d3c15c51df9c4639c471d85011c1546f686c866aa37301c47958035000546d6135921ca35b063c253810c9e53036c79451ab810246aa8d4c4d51869467e06b825723be4a828c9ccf10b06332a732d35b1cc9438e86d90e32b492c265848a5d0c622962584c6330c7e2c228c6c04d0775462e24f84f6a2e711548b94e819d163a4c3178e8098d331a4638862f18c546263a5956f0e99460626b88c8a2ff443461a517d88ba45f2748c08305564692742ce851d2145f69298039270d43e634090f9266a4ee28bdc26b0af945d637686f10c4945be224949f088545ae29383c0a2bb149c96b4bef8d2e2fba8a5c3a91c01297e52f8b0286db17641b650f9a1f217ea890cb39198618dc65f51178056008409450d18036008c03390d0a1f34be410f860298374cd460d50f18e520d0286ac06d07dd434e5268641156543460948174a18f125c4945063821a4b22830c6f10612306a647cc8f05730d5c55142b585720ad4839505787be0f4ca2d504b9b360d3c67b501d8d3248227dfd0d121a640747df8417056d34be38286ff1a5d40d61c687111a8d40be1a783c2a027378c72e4ffd823a04940174fa78aba3e9a7e9cbeb1fa51ee639087b883eb09340fa4fdd8e1252da7c6c0d71f1928e60658a389fb7115ca2147e1882a1f827e7c5271f913e6622892529eef187c3c04f5b8bc249b258fc0d1163d27ae17689ea9e5700cc81a4f138a2e45aa483c4d3120d136e33884da98bf1ca462f4e3d8cfa4eaa3e0c1a90f811f0e0cf87c29c0319cc9334dc18ce2412a684c0e31c01341e03395ac9a0b50f471e4cfd81ae4ab262fc6ff18bd33d633489990cdd33ae06f92b499a3037ca4c4cc180aa457261ac1b51869327601b82551e25321e2a6841091e70b1c33292e2908f1baca6443c391e6341442383c31a0e45c4aa348478786341c7ad8ceb108e32746848c871f9e0f0c6838847193a3d6c6758cf50a0a141c6688cc122a23caa67acd091eb633ac2d983c32372341a66fc94d054d32be29393208b6316c429b846307e637025ecc4890dde4b1425948f39eee0f0e6358f992cba33f4684870711e63d6c675857b07862f6468286ab0d1614c486a4bd99eb633ac423893b17b223cca6e867d13762be4657927f19be20644178cc1223654448e5838919ea05dcab894369fb315841b04fd78a524cbca944fd58cfa49fa7e9d62900313f463eb831e91e723cc7ccd14319a123ce27f8f5b19d614046608847193a1cb437588f31e55211e63c8d07108e3e6251fc683068628fcb1f4bf1847a4df42ef85fc951f0bc44aec67917e1221e8909468908f3d6c7e98cd119d6257442385710af63424b1d874f038246d2423cf5b17b20fdc7e98cd1151e33ac2d98847110e51a47e84fd39eb62f64675895d2286341c7e984ff0a0e330492a84971f92454433e82ed141a194424280a30546074c8244fd3a286341c7ad8bd919d625745068651090a22046848c870dfe3f142ba8cdf093e299c1fb962d038241240ab83450dda4e927e8c33f1a0d3f3e2bd857519a2337c1b388c712753f3638a958b27fe) (q (ReplayFast.packedGroup 6 0x79c06650b18e720a9a807c0c521f540360bf89d4a017403c8068417082a402a806d0b108364032807d00f2176106485950c981c20be284ac1df212a073c4c290ad93a21d2a84ac1df039e27441db507d8a7606441868292a0f707ac06640278b22009a837c0e1014d133600c8acc800f001c2664999800e2662831c0072a1d411e0039046a0c3001c9164075800e01d25e0c007178141660039062a093001c9254cc1800e3302822c00723113ff60038ffca063001c87c4cf5800e33d260dc007183540b600390608b13001c2c45027800e55da51fc007147d236600388d8864b001c19247a5800e1e92183c007060d409600393669fdf001c9644fe1800e4b2a308c0070c212206003888092e3001c4b84011800e00427d7c00720593b3e0038ece9f2b001cb114f85800e4c8a77ec00725f1329600395609833001c8ff4ab5800e46ea517c0071831275e00389d6944b001c9014a19800e41224eec0072cb1246e003891a8907001c24149d5800e565a49cc007127127460039306938f001cab7497f800e25fa4e1c0072c8d076600381d8823f001c08f49ad800e4f1a4d4c007279d266e003907c88f3001c23c4993800e58fa4c7c0072c99262e00393b88eff001c3bf497b800e4da24bac00723f125ce00392ba92cf001c9524961800e48524a3c007225d033600380cc922f001c872402f800e00ba24ec007093923be00390dc8f3709ac3cd47498d324b4c13586f10dd249941a595070e9123ae20a912291cf14bca1248878ae6221a0f0c00703c1238e8808beb0b9d06c6003809f24b624e40d848df8dc21a52461c09f20de06c41f995f6915315cc517819715691e6e932806909b5198e33886990cd21ba434a453787ea0e3c246942509fe471c40e881710c620b43c88ca50a6d175e01494ea8b6b1c6ca30457984d6465c08244e389c624aa14cc6f3125503260038bc1131600ba063c00724450306351843a80db541c334406b8d4e1d2a034c5e70811019e2af91ec80bb19c42bc40278e9a1b8437588010e9e26bcb1d818f031a156c2a8879b29ea19ec77e4025800e4abc017849d00370e847734007800e006c473866311c615c4a78805c8037006c01288df06ae22a2011c4632245006e473801b004615744d689c311de01a400383390ac251544ba872b110a2064461897b004e0e2447594e8804f25d4395888b109601b403395cd0b6d008e47389ad004e001c063874d0b4a076c011406991ce009c03589dd000e01a428d81db21a101ae473806b12ce2864003406b80ba4fec013897b12ea16d4395888b1096175a00dc0c911ce149c37d80c100da01ac03383ed07de0e9c243801b24c23e3a064c8e7018e01ac012891711de0a6412b824f019251bc0b8907a819301ac0338f9318ae3c6406442cd848a3a7214cc2cd02e2251a064c0c901821cec14c82f7200a088a4a3c06b00ce006c7c942cd91ce245c4778025018e01a4033801b21a23e54a3782cc9187230c1ab894691df56dc477491791ce26b40128023818e008c4e181910e3a01b403483470de6146c27c402583b6001a00dc01b004a245c11042cd859a3eba4acd3330031250e33b866a922f006c01292a32859240e8138f85048e409247fc543135d23ee2b7873a91d756dc88d48e783d2001a467c55d119d2316299840891731a0493f47338df21a042e142dba12a183486442cd80d6019c12882451f4507de34383c2800f001ca0981f7059a001c399833d13250b3616688e70c722562166c1f70e46500403580670192030416682f9004a006c1138f8f28290b360368067282e58d44d641f783ee001ca1182db27fa0b323eec505110d0b6e03680670a4e4ed2166c8b913360b340fb806b05b652244c789a90fba50844628943122e23ac4b9821320b1231629880c100da01a4ac881dd12f6121c471904509ba135485642db918a0b340fb80c9018201ac16d894313aa23ec3ee82f911d6271c4b9941e85b7031c7e5915103ba16944d68007069e53c44b342cd8e660d040fb88ff1336240c2b58123195e1f7416682da9207274448b48ff93361ccc4b082db059a0d043eec531284a1f72166c2cd00d6019c7c789030c5e23fa4b0c733068223ee63589fd13590b6e0038a2505b623ea0fbc1f71336001c4b082db282527f63409160935b009c036806900ba146ca0e84f483ef266c0fb48b186b627f20fbd415135a07dc39980c9018201b4035806905f20d0429888b106063f84a01822d206e135c83c4fe180d6019c7d78f8b849e41ea458c06d00d225ec4718501116126b6a10898f135301b403484f50ae21c5c53888e2934b02b4039499f8a0e4e3ca98499b8e6601b403383410a62557c1f78481004d26462818764931f0d0439948c5a1e21cce95588c5000e1ccca1148c5818e0304293928f024607b2399c73311ce259c462897b095614b44c748c5932216b44cd88c500b926464738991128e266e283806d00d2146c27a928f0ae2043c98549918916141ca348885103212d488d80431116212c26885ad11ce031c0608069133616dc4c889e10eda46140f6819324de045c07980f51fc20684818499b92ea40ea4c8c06d00d2019c7c584dd1f65263e03481dd21a1239e1a780068fbb0324036806b0e2a4a42399c733270650ec02e452b8ac62642003c7dd131e269400389ad282e) (ReplayFast.packedGroup 6 0x1d41ff93811bab0ce41b5832d05d20bc49094bc38c722df256bcad7178520864108ba0973318c431f812b15ae49945cc4dc58e5218c431f8b0906ae2d0a647cb8b0c7238a2590c339164131767328e4097872ec431c8e78972718fc31c8c5d19e52e360a6832c95af18c431f8bb8958f1ca43188b8c904318e472f4181893e060203ac3ff00ea0ce4391868f07ee20841c54a1785e21b424fdc947295e0332410c6710d2e251c36546198d9e185e0eb89468a730c1400c85388c2b030c2d443198632583a29cd3f525b6071c29c4495a19e12520a8cb890c7e387203ac0750a4e0ffc8dd917102a2208434f8ac70396186450b89fb046e185c24e86151ba920868b88821047208dc30a86cf15ae08e456346158a4e12042a785a3039212642ae85570eb624047e7811d1359054603a852707fe46ec0a88bc30c2a04f430c8fe907ce285c1ce82370c2e2e4a30ac3ff00ea46ec0a88bc30d3e149c066807d07de0fc41e58615075e2e4c4cd834503b2099c5664b95972a39025e1c6970d3e149c23b854f1f4e103409e8619142e08dc30b89fb093a37145c949fb8a4e01ec1d783ec8c330f2c51694530de63f3c4cd415180ea0ffc4fd823902a2030caf283ff00ea054409e89fb046e1c8c30c885b0c461bbc2f18fcf1ffa3fbc0c490588c330ffc03a81512096030c4fd82370a4e0f2c1e9961520923a8c4fb415193f608e429381510d9e18647ab83ee8c3308dc11c83cb0c323ff44ba8bc31eae2e4c11183af00b527ee391862522ea1bbc19b8fcf02723fba0a8c7230a9e08e4312862722ea27ec377833702a2323a708d5c51c95375637d83e71fd20e747c24dc5873a0e1a5c3c3af170e0fc2647d4f307a6132a5c9c6fb093a3e125c3c049099527ee39189fa95af030ca54407587fe45c434e8075170e08e456b4b8787fe01d434e917110421a7c56bc83d158f42cc2d448218e4618948ba92f90011188651483ea8a9f121406644ed8d2e17849698acc875719c434b86c8825f4bc444c4075825e4bfc11c83ff0d3a1c8c182807528160eac2f086971b82188c8f986210a9e0d1a1d5d3d125564c3c39588851032299c1a3818d019a01f41d58617145a0fac1c484e1091212cc55244e18aa21cdc37a43aba5921b3a03ac305025e4bfc11b823907fe1a7439180750756178434b862323e64c84a3d862087574f44955930f20961cac442881914ce0d1c27084ed07120e6c1d5802f031220849838b9290432b1c41044ed888a0d1427693c0958f19ec06690df00fa2b1c1c4896d15492b1e22183eb0e6e1882410c88b1096208498a8495892a384a410cad706ae332a03ac3ff025e0c1434e93d125564c3c825872b110a20bc40c834702ee01d45c993010266472c6e282351c9501d61ff87230d2605dc9e883050d3a4aac987904b0e56221441792ff046e08e403a81cd0312323c34291f32642188c7f7807b07d60e24410896d06be2b1c1a98d5c90434aec6ea882106a62b12410d38d069e332203ad04b261e4f44066807d03b2323c0c88685003a485c8f9807507d5138653380b90031125631f8b86825f0ffc97f8239090a03340d984770902118c34e930f27a21c8c18a8305039a04bc0c68346825f1a4c1a381772aea4aac395888b1096323c708812f2326160c2bd94aa825f1cac4418821110a206455296570916446c24a84df09c204bc8868ec49c2316dc6eace111b7e387471091c51ba9323e955872b1106438444288190ed24b2c8c9834f2576323c11a92c6a6430f2c2548620a61f412c15d530b8e464dd41f783cb0e460cdc30d813909514c1e88d9301970a18fc6fd52ff8e460c1442ec85d25f3055c19b42bb85764b3c31f809b813637a2967cb790a0a2dea965cdd328950aeea8685030a0e0aea825c4810a5a079ca5f81d520951a761e681410b2e56bc3dc849f0d3a07142d352c9868a25d489452c79b16433c6bf52c58e6a1b42955c6ff25554af65a5834f16e54aee5b1863f1ae14ab65b9863f1b3d4aae3818b939c5e18fc5c943a18ad20ed426484c707423ff21dac569093612747fe83b5099d4a9615091f1054547ce90087350d9647cc948c137231d499637f8575224547e639c86caa0971a7c06643ff8e5239dc825926502821ee419c83fea097412c0f492648c9b18ec326504ba3f2412a947c3052afe4fd2825d04b0c7e18ec5d28a5b171e18fc31d93f5281605dc5f98b9a9edb15ec7b65265a09618ec8cbc7290c9b49943265047828e411a2cbc1410f720f3437795af2a6e165c11c80cd122e01f4ad1504ba096465a916c39d1ff944be1849552a09748b489781e3209548b689781e3245949961a7915aa497075448b512fa25e492c8cb8cf7069e076c6cd524b8c82465c182922d27ea502c0bb8b9717e65ab45c5522d8c821ca48ad9223869e2da290acaff06ae33da901c35306ae32628ffc57b0a0a1da28fcc72906ae456a8ddc3cd1e25465e3949189a2b60d5c87d512f9cc219045d050fb95fe190452b50f99b2e43c61a98afa9fc31ce426344a189423f82872c3570785431e21d86a5188603320d8c56d0361144628890c6918715b446150dd8d4a03323dac49324f101b634c86710f6a1a5490d86ed0dd201b41a349599faa1bec2b58958910f141444350d58d321b225d4c71d1751434638f8339204d42ee356874aa167)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199a726c02b004245dc34081409b97190431c8e831b9637fc7448e672d0e3932751cebd00ea17fc3788ea29be7403c6f9502d9cd218d4955500f8a8a4ce47e04df39d7a37ca7e1c2c11f7f03bc17b4ebd80ea0ec41cf899b1d4715147e04df38a8a046c03a8df303f608f4062848700ea19fc2a2962b1d7a1774816895b02b24f32734cb471c330d5c52d4df390fe17fc2ef823d1bab0314243454580ea37542a283ad1c32149c1f8454580ea37cc1d8839f1336176439186f90a8a0f5c9ff82371cd200ba62fce230c82186e91792ce8a8b01d46f983b1073e266c08d8dd52b3e17647518fbf0bf2317c2a2961b1835151603a85d90e463a8c3128c5f1be6046c6ea83b1073e266c7df85f90df24ffc30d959f261210242a2873a98bf01d408d8dd51be60ec41cf899b1d463efc37c872327fe1764312861b18be4c2c1978bc1067208742664fbf8df21c8c9ff85d90c4a186c62f94cd29aa4fdc830930a9d4708dc03a8df307620e7c01786f90bb2266c734d47b1f0937ce03a8df31c3317642ff872300f628a49ff83cb13363bba6f9cdd50e460fc46f9830526e937ce03a85d90bf61a04700912925b5317e2ec8723079a4ffc11b86211316317c7e146218c4217fa6f0c36b03ca0bda6eac0750236567c6e9c0ed090d046e08d8dd3090207548864dd380ea19e408d848123a6481c89d807502361204547867923a6075c0664dbf97b217ea62fc6f90bb649da5c4c5070a0636fa0aec275057e54020a0c98b1dfa17ea08dc11b028201d40ae8679171238041d88c492612088488c818727d52e2608d814100ea00645bcd031266a087c01589c28d3b2d9c1a78b3e823701d40a086790d3a17f4377830702352ade19c8bd8916f08f470c95ec8d3b19e430194bb1315050603a86790282057e1d6852723e5050634e815f02821ace3598b790a0a374a359c5070a06387c31c8b8882832adc34e807502ba0c1c33c86b3028237cca3c4141860e05044ad46b38cf2378430140098bbe08f4004415f80ea057455b869d060e19e40af9031027222dc1c486b31baa37cc62f961b1cd21bac19b4e69827204340c48e69068a25d43c286ce9cd312147514df3a6e24e049be92649bab01d4183869d02be40c46ea81390cf21be42fe86ef0dd20cdc734938105820a82359c1390cf21be4392851b094655cc27c83d324ee176c2fb86b3054e0a9494082ef0efd1ace95a80e10d65375603a815f206204e499a8ab70d3a403c1964c5f821e317c3958885103212e455248b780ea057c8188139003a1a740ae83070cf21be42fd96a30dde1ba475e83371cd222dc06280a2916f4e049be82a282d705ac0b393cc82bf2adc566414182be0c1c37c87250282375495c827928f1057e18386790df217ecb5186ef0dd2177495c8d07116e4f340af8fc1066d37860a08dd58cf217f4a66905723b522deab9851b116e0fc26e9cdeb0c722dea5bccdd90c722de255bc0750d3a0ce455b83b117b2491c82c8dd499af0ce409e832c970b374c5c24bd99d7a04e477e4ab7860e19e42fd86e90bbe43c234ec0750bb22adc0ec869c956f1c8c34f82390c491a7603a92cb2b921a7455b822b17b201d4ae48aa4994737cc2828de097b3141c1a98fde845708ac6b785031abd0cce09c8723066628a49048174956f01d433c93c502ba0c1c39186f90bb20ec496e933520c24facae4869d0b4609dc9658cd72d520e7c7c2848919461a14a5c83d307ae2f643678ab7052e0d3c8c98fbe97b3457c442881917b22a9296ec07525962b327efcfdf15914b2e33c93c507625aa41838339151e0fdc4fd8221027a30f4a294cd780ea572434e96a90cf24f141d885d90e460c1c37c84ff07aa0f7c9ff94b9046e08e43429061044219449a2848903b2328e1c48ca3156e0d3c663899119ad328e8af8769110a4b746e94ab7956e0d5c65152c98142469c359415d9dd21ba41d4847710fe0c1c0ae83f114523bba0aecee90bba21fcacf851b02ba3af40b983d12a29057628d8ee90bbe177423b959f075204e40ae802f258f54540288a0508894aae5a18a5986ae2962932c0c5245b1974151500fa01e08f281dc6790de240ea8f9d5450bf61bbc2ef90489d7b1bc475e41ff8de207fa878c32f047a0ba41b550598cf230f470c8a0d044140ee2ef83371c324df43654ebd8dd20cc20ffc1ff0bf939ae2b98e6a9caf0b047344e2188fe03325d5c34f22910ffe34c93e686bf149c480922d0eb501d603a8e2123e6397c1af81dd25550dee82c8e5f21e2395a1afc30500ea38841ff835f0e3e4f2c9f3827b0ae220f42a789d103b201f475e882106f62eac31c90f897572eac5be870120750dee37d852707e20fbc1bd83af246213c42758ecf1cd251e275ec3ff06be1c7c13d807503b249921afc30500ea2b5c8f988211d7a18e496392c91c5227c4a05835f1c894b2603a86d2a58f01d471091f31cbe4aae75e90f18c7243c275ec0751c4247cc75e8e5ea4cb388482c51f380ea3884318863f238b2dac8ddc34f1685443633e89750da142ce31c8e44a0b31ca4318863f16120d4c5b54fa79f4e20842bd8c8e9f4f04ac2bd8ac69e2715c45e1cbc3025639948914bc38e5220848918a098a0e2f0c5044b9997323996318863f0256141c5bf4e5f9b2e18e45b44225805a00841124e419e260f4ca6c4e21a5b6) (q (ReplayFast.packedGroup 6 0x291e1ab8355148d2f6e18691ac96df2dbc31c8bd996e6291c1aa8a4896e70d5c5904b6f9436054a5a7ca4916430d6458c4a0980a24b22410ce650e522824095c12b1041286e50d81dd0032286a55bc3cb07cd2a5609f87b8892b15ec24a4a918d8a4c6c3114a778e420f349054a698e42167428d813f2315295e0048a4b0c7e2a7251ac5270eb5286e4a995c922e2281cb548389076208840fd8581143628d45ef8bcd12da2f3a51aca6906ae29ec4b68a6a94370d541ac8a85152a25b454145818e4216024a9c953147a18fc5238357163126a600489a90c7e0d5c64149a996662d5c5a7838f1d0d254e1aa8a3d06b2555247dc0091436348a42ec7030e0a34a2333c785047348b4150415382a608e22fcc0df054516ee34192828b2f072483e44bd81c61972254cffd17d10cae53b832b06b22a421d1c35714990e4e36483d30c4d0d965948355168109e65a0835714ad08361b5811b83a6251a03ac3ad1c0100260048075075a149c08d91f30d024344b0a8acc82d712f4802410b874658aa083c16b108d00260838009108e002408d90d102d5041e083810b00b201d437c85d9073e3e144cd85f9041a51ec60d420d8236041c085805900ea1be41cf899b0e3e4ae413c885c821701d42ec8107023638042fd86812b264b8c96d41078012042c03a94cd02361c7c37c820d07620e7c4cd83650bea42ec3a585970dea0b1c164810727ee262a1b2c0750012042c08d820d0762211c2fe8ab702d50836a66871f0bfe1bc42cb90bb0e9638c41648666821701d437c85d90b76046cb58839f1f0a0d9438f874d041a12a408593f4841b152c9fa4009823601d41b2839300121be438f85f7060e1bd419791710e9a083408381cb04f2153c777937518e508369b8833680130e4c08d8075065e45c438f8679286e177c45b80092076056c1064393823601d48b886790e3e5a8c92385df116e262c3788a34871700bc77e90ee86cb0e4c1b2838b108f593c75e45978e3e42ec2cb874a8c4329243208a908b2f0b2419b439387160d9408d839302d70d3c0b586410c72368a2a2c357160d0e4e590928c87170d9408d832f252a033403a895d0cf22fc4183947886cb046c38f80750df217648b8959f079a49c493b93ff046e262c6e98620865f1a849f3432b86aa29da11ccbd706b20064546415386aa0d5c00c8a72823701d40a9811b065e08e4b2183ad0a3e4d8c19583650de6126c9e68a29029e0e4a197c5632ca601d208dc15302360e2c19786390c8233fc1ab8b0703c6570a244c355185d0cbe1c5864102a6046c03a832f0d0212245ed81e92ca9122603a832f0d020e2c0a981e902361904ad3432f8a8a01d42ec838b0c82046c2fd8389065e4834661432f80ea51741c58641023615144a9832f067212242cb83392b0d165e08d8503069e35da244c0750bb217eca2e8059073e190437c8f850912561c395888510324cda2a2c59702a50e2e08d82391d7a15140f48152847301d411c81530d0207740f48acc847301d49e2839f071601644cd8153065e07540f38723019a08e497c4333a3aa0d12197c1530a5a01d49e2839f00b2266c2ec832f266a0ccc60d432fa78a0e7c02c899b065e08821c5c0750bb24c5c0a9838b06720774566438b80ea176498b96b1299a1c8c37c85bb073e3e144cd832f131644bc0859630865f1c8c11b832e82a70e2c0a98075108e0eb4293816723e61ce4657484782a626a41c580751452012c1d686f90a4e36fc47d83650e723ec4657814f108d26a603a8eb70717054c0b6838a8a8b0d3c0b5438b80ea054c1c5804b0a8a17e42fb8a2927ea3a0c1968103183515160a9838b009601d447d8e828717046c2a2815307160f5c1f18075073e0ec41c4887f299a1be45b78dff1b9626a4aac8efc96df2dbc1c583890236151475e834f06721b4c5b08b7312da2d8a5b7c11b0a8a0e2c03a83b1071253345ec8b6f262e37fc6f94ebd968618d45a34b6f80ea0e2c1cf83b11336256a1c5cb6f071538c603d81390f492dbe0b68152871701d430186810bfe1ba4a66838a8b1300b4726432b8bfe180c3778fe082d738c45b741538a8a01d4195815302d61622720c681183505ae1d6852723e60fc439c86811c8232bc8bb816a8b13054c03a854506560eb429388fb0b1245dc9e64eb7875a17fc30186ef0e72149c2634ea38196030c17b4e318c6a2daa6ffc6410c723a246ff896d1c610cae03a832b1c020ea40a98ea32c364ae2751c0751c020e7c1d8899b064a0d1247dc681043e36fa195c15300ea1be419583b1073e0ea42fc8e83266a3e544e188fa9d07475496d432b82a60cac08d854500ea08342fd962b0d0245dc18283450da64b8c6ea927c9ccf2c1c1ab8cfe9be70064816415382a60ce403a8545299a0cac33383b1073e266c2668681266a4c5c0a086e91469199e2ff820d8de21ba42ee947926ea4f320a9c32b02a6046c03a839f0762266c5ec9317299a0cb409c898b041a00641368de11599054e19580750a8a21fca6685ff0c061bc437485dd0d020cc48b2912f279a3bf40a9805b0032531493e432b8a8a01d437c93811d4607ec333832b267237cc2fb898b0dea042caf04df39d4607ec6f983f107d6151403a8e4d1d6d199e2a280750cce0e7c1d8899b1f81199e75181fb1be60fc41f5854500ea39341e8872509d2) (ReplayFast.packedGroup 6 0x19045238641164247d253ac35706aa29ac53a8a5514ae29ea534c5070a06332a399c05b06561a7e34f873314d12b1e52d8639160d2ade02d8ab719a6330c423958f13212ade02d8357159e2b7c58a8a5b12da18e41c493c5160d1a7e5348681266a002434f861d00b62ada34fc05b14d21a7cacf8a9d908e2b1c54e469f80b629a40048dd50d5e1a7c55bc847156e2b1e31a864114b12ade02d8847153b399c31c8e188a8b15144a84a9180b629de394915a8b6f1c14395888b10960d5c2db8a5494d3016c3948a170c76462252fd1230e364c0a52bc6892c31285e02d92150c7e39a248bc71b0e9a1664ac989168c3b1be438d85d92cc6188c50d93ff11de187232bc657096527ee0958d7693d7320c1ab8a9c935333b42838cc2929b1c0c3828d2a90b756841ab8aca8eb30f3499a85d90eb2160234fd3350bb21a0411d96630c4d186631d8e8e8c2f480c4868aac82570d3c669405b8256185c33e927f00b50dee240895880b704ac30b867d02be016c30b86190ca20dea30cc05b0c2e11dc242869f05da283424a878503a6186234fc617090a016c0a8903106f50aee28992f483030eb4b51405b8256185c33e805b0df630b44ac405b80b604ac30b867d2b82060415d81890de60c2c113885b170d0aee30b818105de016c09586fb0cfa0aec447897528821a7c05182a504ce149c4a684c5156e3ff24a6c527093a132c1ce887593265a14017469f8256016c34f485b8a4e04aa34fc3af0a4e01ec1f842bb8c2e19f402d86c88303185c33e86d100b71214240812b0c2e27ec4ac861702560024394834105760b9c362885b03020f2c1ec83d307b645d41a28189051e099c02d849d2091016e092805a8577121423b867d2b8208e413182670d3e089c025805505751a7e33e848508ee0a9c3e492970577149cacd413393264a02095c617026604ac23b82bb026e58ca333d33118b9116e1ad8b328257185c0958133057607344ba42bb88b6185a0c0ca131da608ea095c12b0c2e40c424281510c2d04ae09981db0902118c30b813305761a7c4ba88750256002469f8ad7178615d47d38181173242cc333469f89020aec24284630266185c34f894d10ea18624a6c6170cfa1e1447dd677254921d6004827f252a1bb442e8f130e991a7e30b867d0d95199e5cc8b9685770024240861702661a7c09b89750d8a49842b088fb0576199c43a9175031123ee39083cd1521199e20691710e5200241a0848110b605fc33383d907a60f6c2d190bd1f6e41b482990b52182095429a85f1172d1a7e2428617026623ec34f81cd019923ee35a867d09020024394834111f647e424284810cfa26a44a68227052259da4d4c01f0fb64a944a5906291f709dc00482a1142653cc3139033079a0f4c1ed861b14bd1ace28385051bb5179665185071c4d04ce30b8133018612148864555831a13d42aa86f3250113d60c68556892b19f491689ea8267185c0998619092a07545348616892b13d430b8133092a45c41bd4495a2e2285c176865124ae118c15d94f90255062614683448267185c099903102a300ac00e89dd131e098c0c480cc8267002427a8d2f0c2e19f40998ad71e921acc7d385e51f8a04aa099c6170266495c82581c512e904ce30b867d026625d4066869f04c61b3c15082a308ee1972099c4f514ee295c30b80091a5e1ca415d872b110643841a0813311f61a14a258571092a299c0a8960513522e5247dc2770d6a216c36788fb07a60f6c52fd0c3215242d47db82b1233d295e52f835325591256a25857114ae125247dc85b07b21b3a099c4f514ee002415d813310b62dbc1e580090e520d04aba8ac7039242ba099c617026e002469782bb0e56220c8708685111e23ec09981512896160c2b88b9514af299c4d4c18d13ee156247dc0091a5e0aec395888321c2221440c957523fe512c95d84952b4a157c47d89a914ad2dbe00486170cfa216c1ec86c8958f2b1c8ba8346958f284c91c91c294ef185c4fdc67d03a627ea27ac61709ea4a5430c4a69a0624014361802b081636fc2b746198cfa25d44e886ca89eb185c33e800909ea40c400e8a691e9218620a2c30d09460514b4146198c2e13d4818861903da0c340c4834694d34cd42c0959f1426470c8664a1b8dce460a42dc85b18b2189a27ac6170cfa002430c84f51a7e2b5c7a485e597e20024410872b110643843e985e50c7218c45ef8b568bcb2fc487c863f237513d61e685e5027e071427a45e58cfa25d4066869f0bc9199e1e6851b14ee1bcc33345e59fe6189c2f28a132549199e09f928109e9186633e82ed141a495c9e086670a3627ec5348a770ade548a30bca1b195e186456380190c2e2b32563c481273a14ac28f8c730b3203940b089d1297a1b3c37590448c2f18646578a1b16de12049ce851f0c2e05b46394a17958e323a4a9c485142d186630c867912a61be46168acd03d2254e30c921912a62b326dfc4a70b3e062c2ac49538c321be433c95ab195e186433c8a8f0df21b0c89a873b0ade06342a189d10e9d1b0e33c847710fe0ea477493c1234e177443b46198b9e254a04dd50d0135185e240861706d61b0c30c46178902185c368485d8e022172694c48d272d32be2e78a1b16de254c24092d50cf245640f4926297e3397c5f4c6310c7e2daa5efc35b2b4a1a3430596750785))) (q (ReplayFast.packedGroup 6 0x39e6a66805a9cdf156c2a94e699b7a022461847538ce21a5c8ac42498ea609541248fa4866f1a5c82e8dc11426445431342d78e3e0cda168c2d105ad175e2eb916c88f311e41f74e6782c20fba732c63d1625397e351857c866f050c19b4e3981861692719cdd52af1302ea8394f4973729745bb8089165d0b461688daf05a2302a5c7cb9b171e2fcc5d246a78d4e0332718cb831bf218f470542fb80a20bea316c67d0c59389e338938498170b5460543c18a3e0f0269ece271b8d1c463888d24970b45a46fc47119c6234b2191c4d506451c363888d2d0e1a34f2388c70f0e2238ca003cb85000d310662080891b8537b67bc8dec9c0f38e473785011c0d39363398c3d047d38c62808d369c5314046924207847e284c10384da8c37186c5d38b910a022e0a713c5011b85386657b8ad10a022b826dac3e71b6a0fb2706ce0100b538266f8838f1b8d380e38487071c51317662e8dce937f30c46de808915a1090e4df8242919f0ebc46740698cd601a43364dff91de013c3ce4dfd8c2219aa6fbc3db09f102fe05f84429be719d48744de58d2e1784b554de38d0a4f226edc56923d9372e0c5810c9b7f061c2b084a5080e155a65bccb72ada37f26dbc60b0c12423a1c3c6eb0dd20e1a6dac0e9090d34ae06286b08e871c2c3a18fd1113532de7068e031c1132beb0882a08d3f1a7c7404ca388ea19d48824c8fa92a156234fc69f0c6a18ec73c4c77a392392a62fc40324d131761c78e0a8f5b378c3d690130ae638fa50dc6ed0de647021e7c3cf14351286a7284a1005d09167c082451f053166ac980cc889715a42254c4d989a182c30690b8989b420c304908c987f1ac43354c1b81d655725f8c4fb17c3031c3354281a0b63ffc140907297bf446c61f43f9851a0fe24d0c0350066000a3eccb7707ea2e72356c2c30d59111685c860d2119001e4d083b30ad219fca81963900a2001cb0080a101c6104489343c1874e1f641e090ed0889172624c85c906f2155a5e4d3471fde3e124dfc2c90e95230e2b08187137d043e8a391c7021e230a5e1c56d265118b64ba9389019916463408c4c888b11d42b285c7232a05842c8862d08892eae6db85051b692e662b39328972b03640394a6994d232dc2828cba970f2dbc7fe43b5ac020ed4982462da2220fa2083c62d020d2e161d988ce96df0c2c1338344969f15cc2d845c9893217225a5c35519252c86649835517f92c661a9946a962b0d3c65d4b0784ce277257ac3550785195ea56865718ed2b7e1a78a48959f0d3c5464acb86ae2d1a486c35312192b1e1a78ac586a6292255fd4d713ce1b3210ad52f2cf608545e44a7d86a60d3c53e4abb9a920fd46ae4ab78b42033254fd56319312a466498357154d22fe06888be91c715b44714a7b81aa48aa53ac0db241d29be381903494d715849964a5f80563792085c5dd021528860408fea8fef00dc3fb494d856245ca055c0cb015522fe01f88be907306e441c458d88ba1632477c6772c2d110606f8440900319cc984465786aa2f8230ecfdf0a0e141456245b780ae0eea0afd2811001041e9208d5a80b7016c0ed85b680b7288402d800914d64cd4340815f0b6e041c2ec959f0eb24f1460d8389073e37940ee8c5f0c3a48144a686568c3b041cacf864114be4f141c4872900120d0434e8c5f08d61874697872b224622145c291931032446c1a78b628c3b4f142ec86f90e36187485f83d5143623ba535c05b0ca61904531d14f2cb5195e8b3865694bf2cdc1a78b5e94b32eaca9d914894af1dfc1a24a4b999a0d3c6b84a47ab6a32f2510c5b703b6288402d919691870e244614a2180b61ca431d86410b6e456c1a781db16d1285e24e88ac91df23bc37a48479b160d3c67347518d123f7236bc3bd14410e462c0875107211a7e73f86311d110bee14b82fa8c432afc6fb45b780b6292c4238a4b078616dc34f805b00121ca48ad86f92b3e188450b8359148e190459c8b3716321d643408b3b278a1cec28183890ab61b5c59e881d07ea20249bb81990841294653d86352399292e1ab834f0b6e016c0f490d2948f176437c805b00120cac3ac9317266a1a0410f8e4d156e264c38d8801068e14ec37a4a178a3e590c1d6893f82c20fc22dbc05b142e19042db893f148e211c26c8b4e948f2a4449fca170c8218d452c85b7142e1904004893f2b3e1364ae087392ca60d5c1aa8a6b1382298c53787110a0a11ac52f8a74927f285c1ab863b127d16de02d8a9d0b6e016c3948a4b0b6e285c3208a4914a2291c2db83c3142e19040048359167e2ccc59b8b190e0a11ac3ac8a5f1676295c5a54a518b6e2a42525d59f22b5291e2db8a170c822cfc2838b388b6f016c54e85b706ae285c31d805b2b3e43ea2dbc05b153a0d5c50b863b0c82016c00485b7127e291c3ac8c5e927f016c87d45b78012285c320835706aa292c382872b110a222c40c884b0b6e24fc34093c5149e1d641c4911b14a124fe4e0893f14dd16de1ab8a170c76190455d8aef08d616da50bc05b142e2a7c563832b09b2211a563ca17153e016c195835709b22b1a54fc05b153e330c50b800906562a7434093c50eb20e245654a9f942e016c004832b06ae2b3c57a8a9f0a0e1c14395888510322a7434093c50eb20e2488d8ade959726446694a7b960e18c457f473386ae541234fc69f0e66) (q (ReplayFast.packedGroup 6 0x50c30891f8831712142ed8e01299a016433c818b0a9e18446fe912d23a92f6e33c88a3299a12142ed81fd1bfa070433c88a31c024fac07f9539027b3804a6680590df2176c18384850cf21bd483081fb03fa521409e8dfc81ff19e44518e0107be0f4c9f58fab20ee553c33c88a31c020de407f933b1c0253340e6c059131d03fe33c88a31c020f7c83b9139299a4fac24285db12460f8407f81cd17b625c20e6ce01299a03fc2ed867903fa37f40ba81d3068103fe02c83790bb619e437c80ff005e3d940fe81cd1bf941de33c88a31c024faca9c8fad8a8e40127d0cfad04ae09347d04fad9f5a093c83c48a3881610bc4514fab9c02599c8024f9f9f3e095c12790769f3f3eac1268f9e945f19e485e921b0d32380436486cb27d6167c51750bd88160de41c29436a17350dc2ee90b58bb6102a859c065010a115c8d24215842a59ec64c82131805393e39c82a5054e0afca5a43618df615ac72781dd06c1393e37d856b266538be3388c2c8d271a4c391833698ef393c699822d1739199e63b86671c5d25ae11186f90cf230b400c81fd12d63802857c7331f0542a61ab8aa0a11f447c3788104a0fb173487380951066202435b949289df176c13595190bce2772275cbf506aa322a100c4ef09d6080219dd04706764c3225ec051097a10f4a07506d8bc219ac146822286432214441882f21c20c82748c0d31d21411e227841511113e6e3ca87ef09ba11747cd948098ef199c63b4429884e10a27f4c0cb01860be27d9d39b08113d2607582f89d9f017c0328fb286130c24898499ba1061174845449d8bf212749b1460187620e7c300898a8e4b1774392899b1e9200ba300c1471d9d17e634085df043a180224ec6ef2a2e12722d5c5f9047115962b995428a5711d42b2851f0a5647bc2d54a65880a200211bc581046e0f3437c8a651fd2411c4c55059a22e4f32683c6f908ee567c1d4887f1dd2042c95c86ef0dd23bf468392c6a0af174caa150538bb630fa825ce21089116c61c485b096072c0c67d81131bf539967328a5c9d172f143198e8a9ddf3bbc391928e9863044c5c14a799862044c53c4127824e0ebc82648cf824e233a097c12f1fb94126a928cee9b4b36941a78d00a077547c6b450359b5e0d3c685503399de534c662502d9ba20e3c707444ba7ee131a05fc569017e112a5d5c1c913312e265c48baa97930c145e442158bda0852809d56b0785403e3388dfc915b58547e588ad073a1bbc6e04b2b80b613b42b6864d1656027c8da813728c52cae595864c9bdb456c1aa8a008c9b403439485ed0c99100e201802e9b8b473c7954c6f8cea15b4a918dc4895f0e3c25795308d671acc6f640c98ac231bc064500d83b613b27f5d15109d933065c98cc08e671ccc8da4f5b9d5a21f47664dc5880a24aa5c9c02d2a95286e50d89c28c33088c18c4545a75e284c7ad44ed89da151430c44ed8a8a016c2768dc495d309ac574879c971f09ac0fc9462943709cc4ee454594e618ec31f805b17263fac0f48545151209ac97b9065069205dc0e38a1b171d1516318863b0a893fbe1398344972718ec1958a73165711dc02d863f0bda0eac5c98b2a9fd70bb413591b515d3179c04e89dc8d47178435193af079a284c5744fe18d06159439d8fd18dce4bda190d0cf06424efa544c4050af129b6544835714da2a22539c5ed14e52ca6015819094e729cc1a78a7300b60d9c55cc353157129ce53983570c7e2cd431f863100b62434394915b1652088a539c05b121a18c431d863f14920d5452d8a7309da2aba539ca730d2e28341114a7394e60bb432884bd23692a7e1168cf2921b3f4473c890d063239e47e88a9e9fbf160c75a4fd18632016c566863110b6198430c4fc58a664452577caef06ae339a2e4c55d0b910b5e18482d698bf1bec6ed4a6f89a229ba2f3c5e718bd006e24d801a8e5b499c3964025809e00924b0c01906551256176849486330c6473c805d8e52016c02e85b51ced017602e86990ce20ba4364874b24361bb44b083469f0709ac83289ae91df079444043198632016c7c18e790e520c6402d944704d623bc17682eb004239dc2f0843b1b8243747dbc18d06913e1618296ac9f071ccca234dc188120412630c69714190d9637d83649653283434b8b428e6709ac806834886cb19dc4da4319801239e41b283190e66318431f805b16521a5c33886cb06b20d547db8a4896531ca45944c618e52318451e8dc106aa25648ad4dc198c23704aab8355197a3db46664dc18e52016c6f28b2898c31ca402d875316530d548ad473380b6270450086971b8241743388de507560cdc3a983f314261b2c231839329e63edc3ad8c3722be221451e8733100a0e3c20e4a0194022ca43208c60972718c47c14b2b965218c459543659cf22e4c1b286311f093ede0e789469f4f2c0c1ab8cfa9f4b251c1b54f8596563e0e1aa8b429f03266c8b24f799c7226627a4c1470661023e06a808e86431a141904517892e145c8244f138bb619cc9f5866e9ddf4b6c9fa9381038e0cb275ec71f2175350e1d8839f1385047e139811e97a719cc6a143238faa0c8a5e8c68128b92a265e88359150d21565e98a888e671ccc42a4bd386b20d5c5e947af84d61eba75bd5d31e553a1e47780530f393a0e0e480cc994b1c8465247c7a22a1f1a740c26d13b9) (ReplayFast.packedGroup 6 0x3e741ed814f2106460481c4169886e023c78c8487097e422426081692666102a0b4c4bf211205a47ce84ab0846420421b808f07b2420c1b787f720b6015424390b9248512fe21b842309fe1d6c88a84ff02c20fb2211c437011e130c1e99089210612fc87b842f090e189c43381c5031a108a433c6b50c96420c04780cd0c220aa48468c4d08be27ca313c08f09a2135c26990392116072c92885a90c224f9a25fc3e11f3a10dc04783d32106130c84484c5097e421431389c72116121c331886709a22d142d148679e3223243fc87751f1a219a4e3c4d313c61f047ff4627886e023c1e984c3098a189c2434731a936142a313cf190c4e1b0439d4627a1fe189c626805b147d10de0b289c7210610dc00d8ee70eb6125c1e8959f0dd61cc424b858521161d343d68b2b0ccd3a4661a904e938f05944e38437886e4a0a51bc4d713c747f458f49c7a1124204773875b092e16143e1814d2116413c81c84d522fe241a4a6d36b2071219e930907490270b1c8394363856a0d8a3c4c2c324251b3e06a963d011915fe0ac903887f71154229908d138e422a16ac41b146d0b3e8e79288855706fc83f42878a664c32081c3dd210503263e185330a9a4c34842408fa182040c04780c512f641d40728f9d01da421c58f82b70eea09dc142827d102a416c83991a125c6423433280c90373113c8424103811e03144bd907501ca3e7407690870826105c20d908521020de46fe904f050e066443e40dd9e321cea067c3d72105023e076908701860314845845301ca25cc0758f9d1ffe41d404780c981da421c06790e90d7a4d5a047c08f0192420c06180c501da421c84589731ffe16bc844841b07aa4202064c0c3018a03b4843908b12e63ffc0728f9d006603ac83a80dd210a06e4209846b0836040c840908d06f24fac158840b0192095c4f140c9a10e106c8409075050a09f4044905b20e601640fe80c918ae1b3c52d41b981ba421406180c501da421c4b98fff00fe03947ce805f01d641d422981b904ee0a1413e905b20e623cc971908d0c960ac435d894d291a15fc91988128373030c06289731ffe03947ce80eb20ea219c87c877a81bb03b484380eb20ea030c06289731ffe03947ce845306e6105c06e925d0ef61ddc8d187e3119215cc1fd40dd81da421c20b80cf018a09dc142827d20b641cc971864b07fa1ffc3f1876f101a3cac16a846e811f03b4843908b08a6037484180df1ffe03940758f9d20ea00cc0dc9085082e43b404782cf112506e60728f9d006603ac83a878901da421c22980cf020611b4449880f1f521de4433827704fa433a081c0eb20ea03947ce80ed210e114c209841b219a420483983790816192c08188410f7d040e13e82ab00ca09749a081ef20b625c487c8e91037206f48278103207143e63b790e8a1df053481c50cd8826106c466837921011e26846878921f529d629993ea90831dbc58f478981da421c53a88110ede039486640dd81da421c84584530f1243bc842837f21f23ffc06e80e11f3a41d415882ab108242348398811119a1dbc04b843111e642047d48202a1f3422c076908708a643e43bd877d0ede2054420907501ce433287cd08b0f1243e40728f9ca1f343bc84280ed210e114c87c90fb81d641d287cc37f05620aac420908d20e62044466876f08263cac1678866a1df03b4843845321de20443b790f920ea038407390cd1ffd43e6157907ea1e30f5c7ce50ef81da421c067846d082e3ffc0708eff20e91e263c490c181be3ffa420c0ed1dfe421a3c4c0ed210e422c22980cf00fe430481c8061037a21343c4880d108211b4209841b082e420484291150a66162c26a83d52111430607690872116114c06780c501ca47847ce9075006643048c38070a18343047ce50ed9f3a017c03f80ed210e114c067841708da2034002c00520fd43a612b8f2aa1cf4b6482750d3856e00f413b827d20b6433e4799072a19b2c7c7ce50c389ce40e2860c25720e942fe37b8fd2a17b3884a3e50b5830e4a7a3c1cc6f00311ab63c186ad1f1d41e65a4906586ae2972776d4b1047136967768f131c0128fe51f8da49a03098c1514a3f9a02076caf345e7a5ee09acb0490650bce1bb41a4874d09f628fa83bc67704d658242bc906529ea34ac27d8238987f1aac16490d9187d408638787071a8d349655081131a493eb61ab8aec9f570d5c5804fa596ee32cc1098c1e9ddf016ca9f4e879d0e0b0c0f481d5221a44ea743c5c70e72481a70cc57b28323f726fec54d0811043637786f10219045608a8cf88acb124c2b24de18106497a6e6c5330b45318e6e68dcf2afa374253cca7917b92fb619c8bec92d725ac9234bed98c64fd40e08fa4976b2ed45f64c63a5b609c450883391bc12ed66318bb52bd22f726e5c3391ddd318e5d78bb518c534f681093d8879f0f3c250438b8df20e2a3d7c4930b0649e207cc6810bb6312413580af0f5e03e47434bdb98923e0a4d0cb931b81228e10f8f94827b19e456a813d0811187610f821d005d050e4d08072827b3eb433c81430bfa050c09e41cd8c3a38620a1c67915aa42d209ec67915aa0734a1b40ff8cf2228c70094cd27d63eac07f813d0e462f6c4b8814301f6058c45b832c831734f46de41438dd6176c18386790286153ca58818a8287050c6e5418b8dd612140c595510aa6)))) (q (q (ReplayFast.packedGroup 6 0x1bac3124013811e11c477f86b720ea004c846405782de3e72027c65d121900fe4f091e5208d009687780572102067c84480b1007e009407e904f02c23e7401c804f210e06943b58795235201e2027c1611f3a009407e904f01f6420c02b90811e3205944f084550ed642343ca928509a230d2012c0572102067c058803f011e3c64027908b038a16fc2dc90870c4e05847ce80ff02ca3ffc22a91790f7a423414e89990566112c012404f809e413c0cf9089007e16b426a91a90f3e442c41587710a1212ac25f80b1163e4abc7ff404f80c2067c8448101211613540de80b100ae067c3e1875b02c23e74299808f20c604a4154803f0b5a013c02a8fff20b601fc58f80d10ed64d843dd84612692204c84641018162072496c87cb210a14cc02b9081007e16b42df8161210e0cec7ce40fb80ae067c84480b1007e16b407d84ab0ac6131c080814d2072135c60888270fde1e547cd88c9186a422c873908481f703ec01f819f00ae0ef423a89e481f7023c05887bd1ffe03ec84383bd007e053481c81ab0b7e266a0d5c0b1033e422402b9081007e16b426b92530fea442c4148c350a1a413c48680fd298503ee0cf908900ae4204058803f0b5a114431380d502ca11b47ce8811029e468c482903880f316fc8454057833e06ac84383e11f3a02c46848fff00f2420c02b9089163e1dac3b88795105206e4255812901f603f481c904f09ae30d20dcc19f211200fc2d68c1121dd06ae03c819f08c6399a03cd0f100f20f4c843407980f23ffc0198377007e16b458f8775102a03fc2098417210a44547f681ab17461ad40dc86b7211906e62d6808f1dfe41d416180cd03ae3fa20d5c08f08a61154845908d0b1e164c86e83d081ff2c7c3ba88150eda1de4068803f0b5a11b422a844f211a421486983fb20e901e60588d09210e0f5c7ce80d901fe20443b78f8700f2416c8d38c5681ff02c46849087011e1ef401f85ad01b203fa0cfc52d007d0596058803f0b5a189c4f091e5111104761f08f9c81ff104c21881b908d903261ef90888163077401f40498f424d6201fcf1901620124214803e80df2c7c068926a807f02c402480ff1ffe01bc064803f033e06ac0b28161011e121c87f90891e3249848278f9d07da315c58f91150c361dac268865f09e21e5408e41af94d240ca07fc0ff016101be02480b1011e01bc21587bc80df12fc7ff80b101924204100806f035e03240588049007e023c170847721724a62037c0fd209e2c7c3b5879501f640e461a84d100561fbc03780b1009203248408c571f260efc23b90b90d8a1b1c205908d20da3b145029082877f02c401f808f05c3121c20982b704ee3b7a100c06f007e0804a618f92840302c40649081007e530c0d7cfff163e1db43bc808f20b617c40d7841308ee0adc01e827705022cb483a41af890e243435a864881ff013c21e81af01b901260a69085019242040b2908901fe013c02480551ffe3e7482d8f930be240fa07fd039019202c401f84ff0402134426a84d72116420c1ed80ff12ce44ccac9905881ff3e7407f90848403058481c90850192420401f8f9d007203fc0d2876b0f2a30d426041a59f3a01dc58f8c571f26469c7ff40ff819242040c988bf03523ffa064c0b1007e015c1ef83e107a642247ce9083029a40e426b80c9210a278c4648fff0fea342488581a51d2103267ce9083211240e426b8201011e0de424380ff077502c60a6903902ca399c84380c921020efc05884372116071404784c3019a13448999593246102c605e80b108aa1144227846508d20fec8469083210a41d41eb8c571f3a3e343b687730ef21f3486982e123ba3ffa1dfc437211603248408165210e023c0a69039077e1154228908d21060f5c81283fb20ea315c35e8ba521fe1a6c02d8ba6877f10dc84581c5019242040b29089011e0efc26884d721060ddc21183d0877f03248408057007e130c84183bf036a413c0cf94ee898710dc84581c50192420402b9087011e0ddc1eb8f9d01b20334154936b209e03f4740802e877f05948449087000204c43b58161172a3e72098c7ef0f2a0efc00a8130886f421c2298165211216bc0a69039098612fc26a8436898713540de8795106e46a42c5904f0a661f0a21bc0d908a616bc3b5880d104e01e423886410a19032684380c92116114c0b290890b5e053481c84d5086e06f482787c30a66162c0b0883b1f3a1dbc4f044378192422c0b29089210e053481c91a922161dc44f084be81930584047803f02ca0e240a69039210e3e741f484c313c21dac3ca87e30192413c61a84d1222e10dc1e84287850e1692313c08f0826106c3de8ffe8987064c0d4926f1ffd1306a77904e840310e42128fff13c64212091c5af220e422a08ecc35207100fe2939089007e421c255808f0246047492a87bd1ffe399c1e48ffd040220a43b88b1f097f05847ce420189a23c64284850b0b5e2434100908a823b149c01f8e670a4e43fc091811d024a12fc1d68efd1c02390402d8d3c897f149c01f893f0246149c01f9087011e0e9c1ce92b507ae3ffc1e88f9d163e1dc441490890956023c21b908b0b5e143c5398aee886f0714211cc59226505a64f0841506e2509c3b6403f884642040b4908506e210dc255808f0a4e422409187bd1ffe00fc20c83950fca1fb43f78775163e) (q (ReplayFast.packedGroup 6 0x42047de84b10b8e2b22067c079210e01ac7ff819307e6023494b84330ebe1a0c06e408d9f3a0364008407980d63ffc0478f19085601e42a3808d0326028ca628021264e102a046c0790a8e0094480808f00d63ffc21590892052023405194c51a1219740109081121a102c258913715a1023603581a11ffd01e60358fff0342181a035d089004a40a40358f9d01a22c7c03c904f032a1f7c0bc800b01fe420203cc06b1f3a42240679083163e1dc4414876d0fce1dac3f783f300f2422c01290290a9a023487b858521021344258836f01fa531a067c3f300d601e48458f9d004a033c82781010016064c45a8174820315342df910f02e9033e1bf80252052065414e406b819e0f6c06783d7010e42240129029011e421c0058195209e07040aa906320720404845886f04661534651910900d6169a080c0d508a613540cf40cf819e42041f0808c819f42240aa903921060dbc0129029096203cc26b80cf24a6531c05d93ad0f2e1e7c3f3882b01fb0e64318850a819f1fc48c2819b246d023601290290336002a03ccf9d01a2004201dd089004a40a42159355222a24041e983db210238047ce84b101ae41d417d905b1f2617c45be401381a2015a008d08500223e748449087004a40a401a80730ed61e54493903903861dd440a85af08a6004c1f740118ae2422401290291f3a00d404780110076121c039876b0ee21fbc3ca87fb1052249c81c8079085e0f4c841899b09a6219c1e281b3189a1fcc83f8665056901e60478487211200948149081217212c448390831fda4454480864b0d6a023c90982a90d36423423086910c0a281426888210a1500ee78c8428802300948148f9d006a0044209842b1ffe066c03740118b5a15c4844802520523e7401a808f002201c43b587710fde1e5441b8829124e40e401d90810962241c284850f210613447f6911506fe28142f08009267601e40ea90dc807716b484490f70a6615c41e990831336134c155858a80233e7401d8c571f260f4c17d90831ffe004407e904e807716b48448025205200d4840924f096201cc3b587710fde20a4483850f21063fb42408e010c82188200ad1fd00e5002e00a80cf00b204047ce800b20ea315c8f18277036d002e0808f9d002a033c02c80252052023407a904f01e640e400580f1210e035401d808f00de2c7c20984170ede42141bc89ad1bfa07f4845907308a61e24846907f037e3782080c08d004a040481440cf804a40a4067808d020303cc17040cf8402040c43e8f9c811b040404683ef004a40a401d8015019e02347ce8b1f0eda461408c84ab10fa09dc037841304023fb40818059045217dc0949075036f09f48ea9072825319cc047955c820709dc043808f036e2cb4140408d802a0f5c8438015020242240678025205200ec841808d0826040c08c878b0f261e8441581292116134c2d7850882530de401290291bfa4fac827853302524fa2081d08701aa080408080cf002a0de48418451011a040c15986b70d7a423483a93510586074ca5a42b3a10e420c22880d5004a40a401d84711022491440741038826422404785af0a02422c8128dfd0552413c0aa894c811b421c84184510202422406a8025205200ec047808d0d9e1dec3be91a30f1e205408c846d0b5e140484583c5204a1af462682c320e9033e080908701aa0094814803b210a105c046877b0f1e046400a8025205200ec8439089210a105c0378f9d01aa02343be8815089e11b42808a41019d04060818f9d210e035401290290076021c0a1810110f9040e1f18015a10e42049378f9d004a40a401d80152112040c5fb877b0fd2468c20d82b306de04d43178396802b2fdc3bd878f01aa12c491b801505a9080684380d5004a40a401d820121120cec84084b117ee0b543bd801506690cee35a9087004a40a401d833b210a105c22786ce86770cec10090890d6a421c012902900760ef484585af08a62e8c87843bd86760ddc878829d804a40a401d8b1f00de104c88a8dfd05390cee10086b5210e035401290290076021c84184510d9e104c20b908506f20cecb338dfd0a924fac82784c90a660ef47ce817902850ef61bc813d23190cee843908308a2422435a908b0b5e2e8c2388f9d101a3e6c170c15520710ace22882e08403080408186b5210e0094814803b08a20acc84082e188361b3a159c3e304031ad484380d5004a40a401d8f9d24de420458f806f0ed61dd42098417102a421400283d52106114423885ad0402422ca8393eb053b413c299817884033e6c2bf41b9804a40a426884e92b3a40e20dbcf9d20b641d47d4891e800b1344047807f07aa0f8c1ef90831f3a3b3c84380d9163e1dac0db903909ce422c90982a9000906de8fb910b004a40a40d5c9ef20fd067e03f80252052023c07981bd23360aa48314179804a40a40ca80f50ed61e84094817a82cb0094814904f032a3e7407a8b1f0ed61e840bc8129836e41fa080c76d230a49ca07fc53321ed00462d6808f0b8a070483182a90556422403f8025011e03fc06880d31f3a41d4008877f211a41fc39f858d21020de487b842f084a24042be918c81ff134c22e8065234a4d848d18533120e43dc84040fd804a40a42d6819501f6171484440fb804a40a407a845d09a620e429990f7210202c64838ca7246d01e6a848e6f07a2) (ReplayFast.packedGroup 6 0x140428190488017077482090832112134c84580171f3a009481480350326134400081c3011e00ec7ff800b00de16a42098487065e259a01dd0832112134c845801709a200140d0934f0aae16141f7401782aa000684190390002005c26b816f2111005e81c8005210a420c464802520521fd488581aa800340e48418005210a00948148f9d006a000402488c8800300ec7ce80012072420c26884dd09ae422c84485bd038a00948148035000a42148418017210e0364039876b0fc6523c7ed4017a10600148428585002e14cc21c8fdb1ffe21043ff403b804a40a47ce8035000240e40798005210a420c1b98457210200ec02b908b09a2135c84485bd008e421c2c285331fb61ffc8d1876f0fd22f2c03b8633072d011e0e28005210a27843b587e3050d005e2de81c521060014842808f0b0a16a424385331fb61ffc4e891a3189a2f2a000c025205240e40798005210a420c22b808f1e32104c0009087002e420420c8fff008e3e7401d908b038a16fc243805709a2441c2d4943b097a416cb518f930cc617c4030c05b175d015e021925300931fd43fc910b0eea26949d64047804a40a40798005210a115c023929719a205bc0c9904f211206d426b923702621e2a00bd0390002421c84180171ffe0474002908507be28dc8444017a07200048438005210a420c22b802520523c6468481a1209e06d400b907507c23e7401a80d70192135c03981310ed5005e684805305360df2000c413004a40a40798005210a420c1b98065010a023c20b84151ffe42040298ceb26f633440c9904f036a005c06c80db1f3a41d40b7828f052e4224839905b09ae00040f9923c802f06d4012902901e6420c0029085002e1e5c8ce87a3216605ec1548535211607144b94017836a00948149083275a135c844816f1f3a00d403980490ed5004e07a904e8023023c35e86b720ea3ebc8464005804a40a40029081008600440478f1900263ffc02b842b0b8a0f64243908307ca01947ce801701960aa4035908d29e63134762845f033a4a6c056806080d710ac360861106fa427c20540619f3a468c3fc91a50eea035c03b907505f63e4a00bc01100ae0f64841800521020094814808f204a24e4909908b1336413c81c84dd01ea005ca404057800a4204008808f210e01847ce805f01b227843b587a100d6015c841837f010e033481290630366422c827907f08a646ac15e82b51df24232043c011210e01840ac9039000a42047ce89e10ee61f343b780d900be0aa4043907518ae1af41718351233d021e065808f07f61dfc83f91eb20e5015e008857f08a2004402b806b000a42040308f9d13c21dac3ca876f01b2017c0479481211616f4a839025209e0aa404081b5234901ae012902901e615fa030c16f0021015e0029081002201843b589e100ad01862688005210200443f787951f32420c27281b92115004e008816f0026021c002908100223e74068806109ca422c77b81b880c33e7426880052102004401290292106050c3b587ef0f2a494c05d899b275a430a009c011002605bc0b2401380fe0044012902902b240e4079825f211606f40308939055201ac841899b09ba004c8cd406b87b20042030c01102b240e412f908b037a009481480f300c201fc00290810086023c843800b01aa064c03584532106418c1ee82a90f4e0692035c4510077520426e80178f3e1fe492940058022009481480171ffe00141ea90830076421c00580d5032a413c0b78f9d02861dac0ac90391f36097c845403b87be004200bc053011e10c405193ed0ac2023c218937b06f2033c2054011802200ec00b83d72101005e03581930022005c82780a12116009481480f5211248dc046878a80d701ac7ff8011008e02848459089004a40a404780a3085610c484390810b5e12c4058850909aa0b82058c0252052209c046c795124e0b8201dc06b1ffe004402380a1211642240129029011e420c269803b0146104c2158431210e42047cc931d108500ee050908b2112420c269899b002200948148017209e03d40358fff032602c4840843107c2421c2d78a7510710046050908b002e413c0358fff21120fcc0478f191f3a004404680d7210e41d4215803b05f6420c06e8193035a03ec930931e81bb134c01290291a12243484084b10e62241a050c0a100d63ffc21a843301b902860129029002e413c07a806b1ffe422404780a1210203fc05380a5218a064c0108f9d246e1f7c204878b015a14cc92440ff804a40a405090810086005c82780f5010201ac7ff808f04ee03fc010804700a2102c7ce905b0c96017c81282a904ca41cc0f9825d0f7e1dbc3ab89e100e60dbc843803b210503fe0509081004a40a400b904f01ea01ac7ff9089011e028c0c992370f161e840d680cf081a14cc0bd80ad036a1e3481c80fd82aa3e72067cf19264d02860358fff011e3c649bd9667264e2af203cc9930695005e0358fff011e033c845801703264b6400e802b0212028497b8c86802f01e4843908900d63ffc067908b0a9a4fb48408025205212c402181c9011e033407e903901e648dc3c587930f761fbc3f68905210644541198413072a005c32582a904e2098483940fd80d63ffc067908b034222d2067c06b1ffe0684067806b1ffe0fcc03c9087011a42242d78571004a40a494b84310866))) (q (ReplayFast.packedGroup 6 0x11fc3bf89990d95048e372855f09ea048c23f877f13320b72091c6e51256025c2af867b01be45ba04bc67b0abe048c2aa873b026e04a415382a1012e098c4cc8e210d9904a6091867b0abe1cec2aa81f904c60a4485e4123824619ec2af854d2001048e5448a670abe19ec7cb411d85320d2a08cc1eb03ae316208bc7610bde12ca08ac43b0785043e86e843a821b147c96b852a820744a45f68a12820332241168b4681fb03dc53b80fd0786176c07f810509de4fac70640ff8656076c32940dd94ee176c33980f719c203746618ced135203d48af40fd8c96016a07bc05b14ee03dc73c80fb01fa49340fe80ff178224ac19540ff94ee03fc73c40fd94ee03dc73c80fb01fa03fe02a805114d60caa07ec40713263fbc53b80f71cf2088407dc5db020a087410f961b080e00ba07bc55f0f5629da07ac48d0641037606e84ed01e9037607b80dd19ee15ac93f93290ce6258206ed00d01ba016c456865281ef03dc0ee8e8e81ef03dc07d961d09b20caa07dd00d19ed03de07b961d075a127419540f799fe18c467b40f599ee03ce1d68e0c81e32f4c02d40ddab22037205fc411017d03762b486fb22020caa06cc22d0001033e2ec80bb0bf50326246810e8163572c08a40a181ae4d0401b91d0804b00945dd409581320a8a046c6b31c0d01f67dc824b215501be65d9669014203dc613808d1a4201f405893b300de0bb433e80950542284c047406f816203240378de88193348405893b301ee309c03e808d067e000499a823e81770f547e640b180fa546c04640ad843e0e2a04ac095014350bc04640959a424ecca68808d011f0cfc000408d9be203dc6138b7b00b6190431c8def0cc237aa043cd43278901f658a8d5e80ef153c4ba92d480e7158485a406f9bd618bc6f7406b9bda57aa032ce651601015ea1489f08093090438d93e4807f2cbc1aa8b488077563404a4017803234f2005c16d0076146c03d800b0c0617f41eb8056801701ec28d8065007621fc73c94cd22861a04862806b0b0228fc00585ff0f4a1ba42ee813b130e102c1ed80168017450c01d8e7900d6160451f800b0d0201ec03294cd07ae0e7c01f86ab1f021c74813804880d700ec43f8681218a01ec28d80651cf253348a186f91ff201ac1f083d7073e17d403787211fe608dc16493e5093e103c1b5807280df00ec03d806b07c201943408ff9299a44a443f90c5228601bc102895b0d0239e44f3836b245201ce1689069214a401c85384171f4901be300823e80d717fcb5885df0e4a08fa032c03b2d46491c1eb83b107c6015ea2d813b1df9013e0fe8e0480930bd402d8341147e0b44005860d214500ee01d804b1dfa39048bb804b008f47544ee40438e02408201fc60b088900ee03e81512571009634586891765005e8058b770c6e373a00acb6500270d3c59e4011839204340174005818a0b0ca6540018022104c009908100020f4c8438005210a105c7ff8ceb06ee014c0058f9d004a40a401a80d900e61db48c2819319a2413c07a8119095611041dd401180163e740129029006a0004009908107a6421c06c80730eea20540029085089e0054844846d08de16bc84581c50021004e00a9089004a40a40058f9d006a00148428f1906e212c40b490870fee416c009876d163e01dc0d28fff18ae01441be82fb244210f2009c0252052005484484b100163e74002908506e200d43fb905b011e1f9c8c28395082610647ff865d032606840099236802b0094814800b1f3a00d40008005210a02141ec83d5210e420406c89e1007e10541b894350ed61dd42f887e3102a416c3f0930d13b63ca432585330c7a41d41fc9113211641fc2bb8362801700041eb816f2112002c8438005210a0094814908100860dc420a84b1072a4fbc3f287eb0a661f8c41487e10c96016c287850b0b5a1344091400b87b6000600081551f3a00948148035002e00540c9800b000a4214841837300ca021478c89e311921ff47ff87f9230a06843ba904f00ee4c6407a80d70eaa045c83a821106fa416c028829a802f421c000801701b203f200bc005210a002c84188c90ff21dd4000802520524c6407e4015801600048418005210a00948148017210e05547ce803501b2005200bc00b00020014842908306e60094814808f02aa3e740ac80352112278c7ff88c90ffa34243fa87e7210220a442184b10826013c285400b8002070c8418025011e134400580172112134c845804903da00ec84385850b52240487e81cd21a2070c00280252052023c522814b2676007482792b7032a028c7ff403ba106005c8448001001605547ce8025205200d40e184d1000a421422b80d9007601cc280876d230a011c0a5933b01e2413c0cb8118808f420c00b90890002002c02481551f3a0094814803501b201cc3b5876d0ef21f8c269908b09a2011c840808f1e3204e402b8fff19d610fca2840578002070c8418005210a00948148a7b082e413c60b8fda8093420c00b908909a6422c0058001000a421422b85ad0b7e421c07e803b800a42140129029006a036401f807321021dd440a846d0826105c6758ffe802f0564000400b800205640ed84d1002e420c0ee81930002070c002800b148a052c99d80f1007615842ab403ba112134c8458f9d004a40a401a84d10b46161487e908701b201cc3b691850232) (q (ReplayFast.packedGroup 6 0xf1680e879a877f1ca42f6900d00b6047c1dec63114b1047e3518de50cee01aa03cc8cf1b7e061c08f807886c340341de83550c760efc1b080fc877f0efc80682772b0240341e28355042609dcb308f6d2cfd0f16326805b1bca40341a88be8877f0d54394805b0c7601b414b43bd84ee2b321d9ca2900010e6e1a988b284d309a41134399873219dc93f8f83073314541cac05b22a254fc1c6c71d2d36166c05581e5156d0e2e4ee8b2906910e068ec82a685772c14a9f414585760f240a28b6f0a2d059e0b383f086df0d0451f900b16ee036468f42bb8a26051415d836f029e0fb21b7c49724aa051428982bb146a0dbc20684f9070e2e1a1b7c497028a28d415d8fcf22a24954134836f033e089c6ff4269805a09a21b7c1450a2e0514288851324aa0f246da42698cee17a41348362828b144c0a2962122a249541c0839d075a125c7e7898f1f2a071c9cf8cd11c7a39da0a2c39d092e3f3c583839d09520e041ce8739098a0dbc24b8fcf22a24954657898f04c6051466882a712ea3d221c0c39d075a125c7e7889113b90dde23d822686df0aec1d7802e86c71024337434d803a0164327904d03210cee28d9162866b2dbc00c43279dba1cea190c38d14de38fa183c1fb23e10bee84b824f1f750bd650994d7054104060808cfe85e7436499c834485cf161c9e6412583120daa05fc80b10d9006e1a7822a800f006c00383b30cfe04943ad80be85c71c7c9fa92db279607247bc874a85c318ec51f424592060914128824b20450b7617386a10d950b5e1a7821285ab176c4a190531a563bb2168c7392b9d04760c3811c81a7402406d80d31efd07de33c86f903ee56aa163c501025d0af66b3863d16c10ad603680188567140479142ab8916446c2e9881f2bb90a8e5a382a318b50aa61c48e0c85472b2c0ed8a5a8343068420540a184a2028214ec58917250a6e33890d485332174386429781fa342a149c3271f810a3e5f68538851b176437c8681266a05ec65284a1060a0f3a143c0c123aa397a140c2ed0cfa09ac97b830b254909f61fa9155237e559213ac28d1ee909c62ed810512e213bcb0d42659c2e34da12fc2ed12ba4f040ed825e84c3194450681d31449097e5068495058e09760e980cc8467174c9cc4213828e33bc04780b9017633b41768213201a339c9d3805a84272cfc0a3821319dd02ee0a38cef017608ca110c5e720ed02ee05d83c3017233bc8068ce70bb6023c33b81eb81f2041427780fb27d64f120a3cc79017102ee05d864b017250bc12e40bb967e02ec3208cee8177023cb398ce70d022cfc1108715278a02ec89c40b9967e051c67380b90c7a33b20a3cc9704be051c58c81eb19d2023c2ec805b19de450c7208a5f04be0f0c0a38cab19b20fd41308cf1017233b4665919325d6424a130cc6b04ba097e64b8b1904be339c05c967884bf31240474147828e2cfa064c819105e03220a3c0b919da07ac674863d2b3e339a05cc08f03d633a433083c3011e19f40f58ce9192e45c40a38ce704be332c12e9225244e13fc0378b19137602e466c91931956424c89e90f4817311dc05c925b0736341212fd14304bb016c677414783d633a40479335206209746658391028e128c3dc425d83d633a4047867d2b8201bc50383892d5245c4678896d19de489406783df060e062496a41eb992e023c302825d001233bc38c8b3f0c6e18cc6768ce70cfa450c8188307266a332c45b81eb04c2097c1148cf084c307ac818801d266a44e437b88710bb6380483083df1e260a3496a425f8786174c34683c319563f7c66c8a5f1631097612f825d19dd097e635825f0ae20974677808f167e18dc3198ced19ce450c818955f232600ac3758097031e586c647425f84ba33bc0478c97190233c41ad870f1266226444d88190fae215c59f86370c6608b471a8ced19ce0c7436d91430e5a40c4aaf8ccb00de1ba4a1b8ee90712586c88d83c309ae1a34309425d8c722cfa114c32f20620b5c03b408f967e023c676825d044318dc674408f880208a412f94cd044233bc2ed967104ba50bca528c8119d22cfc116808e84bf2cfc12e8ce90c66339a12ec40104ba08849d88cee84bb088419f8cee846f0d0406c42338c6a33a2110c22119d208cc31a8cec84672154200900d19ce07dc1144221a6f208a411982210ce64f12119c5b504510886110822980322152110ce7900b2176c1c48cf1075a01bc59f822103f625b46658935042718e46744211873e4f12104c30505264a4c9fa4205957e0002100c2e71a0107de33886f90bb625aca078da483e703ec07c410da4aa04320f6cbbb004a2efa0f5cee90dd2557a0ebc22d00020716a6b836a83733104570408b81a2022c8dc41b780b657aa0dac6c505863efa0d5c1f71a15069694586688343025c208419f8bb6248a0cdc9d10b3e1d320cbd4b1219106567348089170105eea0385fc82f30bcc36441699a4a322a0b2c1650cf21be40b485bf0b721b4444786c882d319e40b486790df2170a0b4ce870d9105962e09004829745dc8ea94ce825307f40944143978e2ccc58d821916ad04ee5698bb118ca084c67d4131ad4a0d32091cbb51e09025e2af867b07020d140918405012e153453340978cf6025c0918405025208241a3412984ea58dca7b41238cf6157c39d867b0abe1b9427a812328fa) (ReplayFast.packedGroup 6 0x26340d3413d827a2002145c357115507ae02d80788107258ca708681010a01fc041835711a62f0c62489b91476108432d83890ba64f140ce41a7810202141be4127910a0d8403c900d024e0a2c0f581a726522f6c4178805010a01fc1cc89ff004e157c20043998102021495f853d0926273c1cc89e8834f09dc4af8a23215e09ac7c18349034e11f20f5c885024e0a2c03c900d100a021403f81eb14460f3c3998117013e283c96889b2879f232c1ab895683d701e4806812704ee2214145895f0d6a0f3c0f583c318920fec27780f92c36084430e41eb879e0fc437c8079201a049c13b88850516257c402808500fe07ac5e18c2d1892100650a92d1136d07ae35a83fb03d626521fdc6ab05ab09ac27782d4879f0fc403c900d024e09dc442828b12be0f3c1fd43f180f2176c02d43cf8df20f3c61683f087f745ec1e143cf910a2014042807f079e4b441fd83f186ae0fc21fdcbc325a626da1f8d17b11a10f3e8bd8a14851701e4806885f010a020c850865b2cca4bf436c819d0d0a536c515896f0d021be44178081010a14f45058357281e236a093c079201a221442f808501060f3c850966525fa0674342812729b628aa093c28b07e2243cafa812687e30d641aa95f511650a2e03c8e79041e217c97e8685010659940ce808521420a2ca6d89368517217c97e88050f8a021403f808305161aec1aa841f12810f3e1e78af512590f3e03c900d079e24944af86f9110a20bc040808507e2247495f891907f657c448a43fb810a0204442882f257e246440292e5136a24821f8c6f9110a2014532891525ca2a6449043cf86aa23841e2c64100f10df64a292bf129d0d8649e89a300f2016c1b0899d18920d5c45d436180f20d8431d89a686c324f41aa891100f20df402d83611176159c5c743bf801201e21bec07900b601e41be899d075f0024020437d927a0d8445d8c491345047e9fa8543279503760f98a2680f301e406e811f11760d861ab893c823f01e41a7839a80f301e408f896884571e6c46f9628823f037403c834f135501e606e811f00f1068e1a888dc80f301e40d183511346243a0d1c079134624f203cd0bf00f208ac1b081a3144205fc1be914325cd0df62d1966d2725068e11594f1034508ae1b08079081a1e74624960927aa26820d1c07900fe02145108083200640440bf826b06c208ac0d1961e845701fc0428083200653542d3901b20321cfc1158a4286c301e4040807f0106061c7f282d784c6076215ed2bf139101e637b8079057a503c14a8348857b08d404f86f701020214041840d20a20a541be422b8102021450f8a0b137a08ac9729151100655044ec423584d60d22063c0c7020908ae040808500fe290c50589f525a24bbc8e5412b812602640bf818304d6511c0878bf080f3069c03c412786ae22ba08fc0a922c1045e7e88c3881bb31e44b48c7906ae076c46b4079815248ea031c1870ac24002020d00d0082018c03c822b022e2cac1b08d11110a037408f8bf9046a2fea08fc82f1656016c276900d023e01cc07a8d4c823f20bc02d84ed201a08d403980f51ab9037603c811700c62cac8068d4f046a01ba03cd00d00c62cac02d84ed06c201e44568c0080f313b408b806300b640341b0807901ba221c5ff40f597e603d486b4117a01a0104031805b09da0d845fe811700e635b208bc04100c640345958d4b0a66045c1158d5b020e519c68841178082018c8068b2b06c22ff402d88ad09d90376276805b165622b2031c2d709da016c0318b2b115a0374276805b00c601e42b586fb06c2045c999811e822f045c1398a17075e585208bc34b022e1bcc093411f82ee2fcc485411786960c2c50b40dd80c601041b080dd161613b42b586fb2666016a06ec4ed00c615ac37d80410c76518c095406380822cac31f806317122dd42768b2b06c2270431d863100b609ac03980dd28d2221440c848b11061c0c08b82fd069e0d2c6548c75042503766dc86611b75018e31d863f0c6203741c7811f069e016c2768073046a0e3c0318b531c2a426470f42358e0608d42819166823f0d8461b87651645037602d836100de0efc4f8834f110643845bf8063023e0af2031c05b0182198406e8062877f37646ee866118450af6619806d185d047e5f295ef184503d60bb83f3211d010602d8631077e0102031c34f0c763432020cfeb057a03d408f8041071e0d3c65f40418bda2b5c16b80410c7e2d62020c19d1a7e0d3c65f8507133e18fc8af90e3110a220c42888190fa612bc25980410dba1244247911d00c64fcc0f8875c857b13b48a8811f00b6403415e86310c76369c6f28db0857b40341e282bd201a0f1402d8de50c62358a1e2c6ff01ea403402d838f0c6218ec1e2850722be2214a998851103212bc18880fd1bca326a1e2cd8d1bca364207ad00d023e2cac02d84ed06c20f146ac8d4f17f205146a4850722be19dc0398d4d0aea03d437890f2878b13b48a882d7023e2cac1b083c5196a13b459583cf07e218c46dc43f19656016c276850722be222c42583f100e64c5468e43f18a0e457c44190e109da2cac02d835b22aa0d3c0398ca8879f30845f18c0f06b6141c44a85710aea231c60943c580b60efe6f2864c823f403402d83bf0e5217b408f900d00b62cac1e283cf0c6218ec6d143cf80b62cac1e2834f12a1))))) (q (q (q (ReplayFast.packedGroup 6 0x19e3898d3c807f1b840339145014e009c01f871b02da05c46e98c7281bb019c37680bba5ee016a033c0a700ce1bb4966832a80cf02ec0538067004e1c6c31a815280cf1c6c37080670632088c339940f153902ee38989851a79029e0539538816b30c45a440a78e3e1c4c01f81e503a61c6c4e8874f02c605c448081db06d205b401386e10a86401492c94630446029c18c8a3f176a0bcc05a824502d208b453c905f1fea06540e6403f8dc21bac1b580eb007e037405d82e901ea157c517897b20c6156205dc0dd06d603ac37680bb15c60bda06ec03f0e361c7c0e2800106d603ac38986e101ba076c07b873b0abe03ec1fb8e7681f7029c1118319147e2ed41168b9b1fed03de38d836b0e261b8439c8e7701eb0ba4447897b0e9d037601f86ed259a1c7c38980dd0e3e03d201fc1e9007d03d680689ea81bb42a464540d58c6a0a8a01fc71f0e361c4c0e28001007e023c2b8874f06d603ac0e986a700b5023e51f8c7704ca15cc06e403f8e26035407b803f0e361c7c38981c5000203dc06a80f5011e08b427540f78e361c7c06a80f50fba1c6c38f81c501aa03d404780f7000208b411740f78e3e1c6c06a80f50fba084c38d871f01aa03d43ee91e8811f1c4c38d8a3f01ee023c4438cdc81ef1c6c3898a3f29c6221c62340f5838a03d461d8355199d03d600080f516460d5459d40f5845a2f9c1aa8c7c81bb34b406c8b9081ab0fdc05b80bb8dd21bb409293168173183485b40b78e261c6c73b40b58c362e6c7fd40b38e9a4a04a0840a9815202cc8e38817105a49d405b80b50786556c1ab81e3161d02de05991c7102e20b405480b703c602e48e38817105a2074404848d10da592c74940b9891a592c73940b7816e02ce0598e58816f471c2468817105a02dc1ab964b162d02deb258d0e816b471c40e880908424ddc0548b11016a0a5c05d81e303322a4a05acb11238e2074431937702ee02a405a81e31ce257fc85040b58e7a02d41ab8084816b471c40e886326ee05dcaff8658816702a4059880910da390c671835703c62bb2059c81d109212cc88d91c70db21b54aeb8e55016639749388e432d3a277a059c00d1406227429f86890caa1d0443281bf1f0a202c6998421083a21b41ae80d508ce4d82054cc2b238e207440490352a7e21b40ee90488113064400e838a810b2c4c5878689162d020e857808184d626bcb04809306920724353407f84d6431a03cd3d32721003e6598a9301122f72006c079001207ac3258079001a18ec31a819d0bc20af44af80851cf205ec143800f01022422007c083001e01fc04282bd010222640f595a50d0a45ec46e4085857a003403c8083001e01fc31a819d0c7622640f58925018210eca938a2a801f0204472400d81022394040807f113207ac041808506b656944998685001a02a48bd81a2801b01fc442807921b61f540f5864b001e003405b80b3016a1a44435919d0f6608c493d831c815301e431888fc810b01e40408085033a18c405488fd010205940f5806d121102a604082a2810b0204151808122e22422040c07f110a07ac03c8639033a02041e2808521b618fc0548a43145637940b280750bc902a603c808300fe2214042863f21b60f140f58639033a178444c864b2b4a0d44342895f25a619ac492892f14261d4c2c08075186d02161e2807900fe221431c819d03d6260c093875312ee27c44be408180f2190404081eb00f218e40ce80c129c203f2040c0790c7245c40ce407f81ee067c03f882f03d6020c1b38079010202e41cd915100e6252407a894e81030d940f5407f851601fc06e882f010602040548a8903d502060428081105e4afc0f589b112820d5c03988bc81bb020c06e808306a224544878085010220bc95f891d03d60d5c63788ae80ff01fc07b8085010220bc14592bf082603ec0f580791cf2243403989f881f7104c041834f105e07ac4ab80fb034d0af61a8808281bb0d4448c407f900a01fc41780dd03d6020c1a88353123201cc460428b81060d3c4a2419f869e020a07bc08306a20d3c48740dd810602a61a781a6810701e402d836100f2403406e8083015201e41df80f7033a18e447e40f797de0cda06ec0dd00f20d841be808380f2002403c808301ba03dc1518639033a1764054898321b6016c706867307520eb41cf89d306c6140c509858113d903de07b80a900f218e40ce8a070012016c1d48336824f01e431c819d1bca016a07bc16501520d8403c8081010a23d447c8bf311e223bc484959500b6067c47640dd80f20d84806864111fa01e431a819d0152049c03c805b0bc205eca66829d2b3e0d8c6e091d4815301e41df80a90e0a1c0c37f897717522622054c07901520d8480680830c821cac47e86f9024e03cc4768507153223e2054c07906c2403405480f7144e01e402d8e0d07520374a70412780f2040e339805a8153025c054836100f2403447e86790df2503c14588e0815301e41b083190c72016c0ce867118c2417434b85e10446040c1c9943681070d84093808307e20af41e780a880ff021403f9312879f403403c40a992ae0d5c46580a900c50af6442882f00f2020404283cf201a0af44fc43cf83d619c493f8079201a0f3a1f8c07906fb40345134083910a217c402837d01050e662a08a6686fb221412f882f03ee07ac09e809718be) (q (ReplayFast.packedGroup 6 0x2ea401f40ab83ca076c0f4943301561bb41a28a39019902ae3a680ab204903761378be080bb455c89f8002803b017400e825f03d5007602e80f72bea007437c80dd0e9a1d2c2cb83470cfe07fa07bc05d1cf203dc0e080190bb619cc06e81a28383017473c80f7003a1d2c3a686f901ba165c1a3913522320c34339873b0ade275c70040f7803a1d3406e81e30b3202ac83d401d80ba1bb473c820b068e0ccc0e0801d01ed082e0f1805d00b60c7438e86ed068e302c400410392fe50cc50c40dd81ba403408180270c321e0c51e410383b63e0c02d40dd9752040c06e85db02f6082c132924d080e2772132c5db02f60cda105c0dd03e71be48a281f281bb082c12f932901ba0d14132834881bb098ca1980dd2176079462c420b82061be439d91350a8626bc3a7820b22550b6e4b58da4855731e40e58165099a072c3c38679299a07fc19942759b6e0b6a0e5c6f928c6072c2ed81288397287409481b9085a04120c0c02b206104a60948a1d073e1a042fe88a3030204a40b289231dd21be42b79462830304a43408a1d073e05ec4c9903103060b5c1a5412980ee1a0437885d9068a09d40e586f100b60d1c818818f04be060443f81292a7d072e378834504c60d1c2ee9335138605fc10f862c80ef072c37886e90e9a1a0416e928100ed072e34082dd03964a5403b41cb80b60aac50e86810bfa0b7412f816522e20ba43a6923103950ba6340817b143a059471c8e83073e263a155c59104be31ac7774265868623fa0e6cc8b045a2d220e2c1cd06ae06ba0dcc5db0337586c720416b82d635cc1a78cce82d7333c1ab81db15b504a6b0f81650add049e1a78010824b176c17440a58252016a008c0a51ad22d8429880111ace489431b8d62814b02940b5805a814b02946b495e31ac1029629880a5244a358a052c1251ac100460528c6b0021029605280119ad200446b1863916c1029605281271ac102966b580a500de066c2bd91431ab5066e0b58d650dee02946b580111ac62a94aed8fd92a3a2aea0b5d67f0253312455241278022358c092c63316c102965b080a51ad2059431f8d60814b59fc33e86f7185a2a92008cc910022359433094fe8113178434b92252ad20f641d540118c96597402d8d688017059418e84cd191a04a433c8a8f00160f7c8e980cd063a07140c6913480172a3c33c81290762022468380a5063a45c491882290712002c0ff835d02ca004463981250c36049c0b58e78824f28fc5c88b5d17062ef41558b48824b016c51f812505f61824306909d1f461b14093412580b628fc0cd8001226a4cec092836903b63e847bd84d70371049681e8f890c120494821419b947e09941168e291a59022618e8165011104a633c8603063a04a40ff8344801719e400585fb0dd20dba005c67903fe0c7400586e902d617f2005c3e125aa19e436480e7001607fc0b2819b01650dbe37c86030bf61bbc7d8436182e644e20bcc1790d950d7633c8c3d22e222da114cab504510bce02d836e84530c7411441cb8e361c4c51f871f0e3a0d04a688c4d00021d1c04780b8802319e400886e90bfa0c74376816b82520d12008c31d02ca022433c910305e6059433c816b074a0ee437c874d0b4a072cafd92470bbe18ac00842f38cf21be4a1f867902ca0c74179952b01120d143769648866f4754a66431d82ca01b2179c0cb0d420eda174c6f904d6041427790711f650af6ac7911a81131c74b4d91351752006405585a103222b0c04442b58de24c5a006c00d12610a76006884c82a7054c7a6428ba9a20bd2143d44d147d05be1f5816f07cd08be1c482c6839356f466d419f869e33720cec5212c4103ce079819d033e072472c8ce1069e32346c2420795e254420e4c0f3033a067c0e48c6b1c9245c451f8633173907260e48207036a198a103c207045305942664207a2e219e4103944518d628fc5ce834101b234ca103d3350cf222dc11441c984be071633c8a8f02ca1be4036873b056a1b0c440856f2c921ba4491419f838a067c0e4820704be07da103c1c5033e072412f8a6c8393081c80690950391081e0ee82068443120444b85190b2a3a1a103c165201a07260e48cda838b067c670835503d6312a0cfc207033e0714277805a838b067c0e28b2b1c8d07160e2805a840f067c11093d7038a173c53641c58e522fbc1ff820716560d040e24221833e194c37c963322961b0a0cfc19f27c507166988e4501b22e5a0cfc05b0f3656e4670419d81e606740cf81c5044208bc55482459892016a117c0f3033e071411095bf0339088635a81eb8106016a0e4c35715c90716079819d18d607140ed8fac8107020c0608220838b03cc6358c2a836b176c700926d27d5067e079819f06aa06720cfc0f3033e4acc0ce419f81e60674635819f036a078c53641b5a5c229b4afa80190632069e33985db034705ec0a5419fa5c24034ad4419d98d606664898ce2832b0cd44e140f399ca03cc72e819501e614c472e40f399ca313c0798e1100b62f0c5cf86410c72396c3498e5081e7016c33b800909da392c73c8e0d01e6176c14e83890752379c5cf8363132218e45098e1b126a39420cad6211b1105a60e88ee282a7074476e412784ae3e2a092c24f04ae06d481b40fb8d6a181434b805b0c8d03de38e803f032103d638d87130c6e28fa053c7131ca5) (ReplayFast.packedGroup 6 0x88c1a0969500023c141238a62834b1b9ca3c81a38582090414986e712b501e603c938c816f15d405b416590c204b62468282824b18140eb40d998920b5205bc48d0e8902a624685750b62471a053c5c911d1023602d808d003a1ca415d80a7011a007401d830b024a2b32053c01d011a176c33994cd0bf609c456640a586164a9a046c01d011a0294394806b00b600ec33985db0df23804a66817b03fe20048ea907117d64faa052c05b189203045d6408d80b600ec34a406d80e608aa033c4ed003a185a01dc03b025a01b4033801d0e360ef48a6406d8076006c3708673185a019c00e803b0dda4bdc5664067803600ec03686730dc21bb461692f700cd01b601d801b0dc237cc01d80b70ce21ba434c8669003602341bc806c811b02dc01d801b090219c434c871d0e361ba43348a05011a14b41f4408d8902389c07384811c4e1ba426d81d50efd01b637486710d3219a401384088077006c0f4805b00761c4c38d806d0d6a02c402d959900b618bc51f406d80361b8403690eb011901b6389871f00b61c6c51f803b01ea006c013806d19f2338caa48297078632cc1fa80a503ba2ed400793c2814b120451f867d06820734102406d80361c7c02d8713004e1c6c51f803b01ea1c74088806d0dfa02340528e8d1cfa351471d8e591b9e317417f83f528ea02a443d92790c160c8a052c01b0dc2529c389805b00760aea046c713036d00ee01d87130036059414b96270e26059414b8b99014d00ee01d9497003500ee01d801b0e2602341e18c6d173238da046c7130036009c01d871d02221c6c51f871f0dfa03642e98027038a2fd45cc90a88077006c01387130e3a044438d8a3f02ca1bb41aa8ce303560f0c2e99497007632ca036c71300da59f4036801d2cfd01b6036808d003a0292046c01b00da2e643898afc80db1c4c38d806d147e37e43198b8280db01b400d801d00b613b42b386e1264e59fa036c01d148d006e036801d003600441a7806d0e26006c38f804100b61c6c65e8cbf063a18d414b401b80da1c6c0d186b5034a572c036801d0e3e01040d28847003601b438f8041011a069400e86fd0e56221441788190e3a07948e3834f0381079603681a506ae068c35a873d01e61c6c4c28a50834b01b437e871b0036068c395888510321c740d2848b0c6a05aa0d1c08d0e3e01b4020801d00b6006c38e81a303d60794245820b063a27ea105c01d0e3a122c52541eb803a016c07e831d19b632644c294fc83cb006c036871f008202340d1834f0e3e007438e95d9003a206425a811303ca35fc4c28aac83cb007402d831d1b0a261455941a38dfa12340d1872b110a20640d2c2a90965068e246801d00b61c7438986fd0e56221440c882f0966068c0e081a50ce20d3c14b41a58e3a1ba41a780fd199a1a640d241c19aa235c42b988eb21ad068e00e8846811b1c7c0368041003a006c38e86fd0346023424681c10e5622144458819105e212c2598389108e123402d86750415070600d806d0e3e01040d1808d091a1bf43958885103212cc1c481c0811b007402d808d0e26079418e95b9052d079602d808d0dc2336c1ab8beb15c9068e38f806d003a016c33a808d0082006c38e86fd03461cac442888b103220bc42581e51fce12cc1c481eb0417292c5a7861683d71c7c0368041003a07220f2c6fd0e36006c036872b110a206402d808d0e3a07041c491c7223618d470a41a380da1c7c00e805b011a006c38e86fd0e56221440c93110712068c0e0ce0d00d9068e0208846825b1bb497b40f58b96174c73d408d8dd21bac3d4874720a901b6389806d01ea0a5c09681a3011a33e20d1c71303462d22096c7130e3628fc5a48633001633e207ac7130e3628fc03680d98c6e2d22036c71301b201b407a8ba680db0364389801b00da04b41ab94ed0e26261497086b50e261c7460686ed068e05dc1aa8447130104b606c8713025a01b406c87130e3628fc38f871d0dfa1bb497b89850222070431b8bbc83831a1c2e981c1038b0bfc4348861277a18dc3ec41c19a5a34cc2b28d1e80db01b438981c109de0d5cafa94ec83831c4c0e08357003253b20e0c0d900da1c4c5e1812d81ea419206cc06d0e260364705831d0e2604a49ee40d980da1c4c38d8a3f00361c7c38e86fd0dda04b46a28e3b05fe122c06c8e8d0ba621a436f8861103e12d41aa951318e20d144c28bc304b239649c88dce81b31c4c38f8d4505461c6c51f8e4d01b20d040419626825b01b4005808d8e3a1d24094406d8e2601b45d7871b147e023431b8e7c811b1c4c1ab8b01212a5662036c08d03821c4c5c1871d17220bfc00d806d0e261c6c51f85cb0dfa04b20e0c71303471c6c3198a3e811b1c4c38d8a3f0e3e18cc5ae406d96ee1c4c370835711c6297200dc71b0e3a1c4c03691df003628fc046862f1709023604681db0e3a1c4c0e2408d8e261c7438f801b0e221c6c51f808d0346087411f82370c35068e04686810e261c7438f801b0e221c6c51f861b06820bd406c408d8e2657ac00dc71d0e2606bc00e801a80db1c7438f806d00b6010418e809a80db1c7438981a300da02320d1c64b034604a400541a38e3a1c4c30d871b147e18cc5c2418b844a0b9a07bcb89031502ae2eb8242807f50cc0f481e501562ea462c803f204e1d2c0b8816d13a2121c639403f8156))) (q (ReplayFast.packedGroup 6 0x4ec08d80050df21bdc37d841308ea10e423c8065036600f479b8f0304aa00dc3e7876709a2477c317809a807b019412b803d1e163ae422b8033001a0abc783403d806e03443b5876d0fc61de401e8ec719fa115c1b986050c120ff43078ed08177048c0018005026e104c21284391e1a3ce405d8ec8826f0f4c089813b023604fc37c86fb242e048c00183d3022604ec00286f70e6a0a9c09b8f65121a057c7818ebf1db626fc00781a314f1057e001890d0e6a001415386f90dee057c5da8eb882bf095c001890d0dee2e6a0a1c64b0df21b8437b86fb01420a1453c8c6927f23b6209bc065000a064c0738f0d1e723b241299287239e1eda073c7370286039a091c00307a6044c09d873702463aa47aa842501ce04dc0a1c93918cd04ee37186e10592188c0b941238246046c1e9813b027f038c71581e1090d04ee09183d31d4e000c74d80051d3e1be437b8e95026e064c3db877b234603bc5e541379d36001474f8e95050a1cd415386f90df6485c37b8f65121a29e474b412387a63a9c1b9845700063a6c0028e9f0226104c21c8e95007a1dec3bb91a30fc64cfc5e583fd1d62181432587808237000c00286e30dc21b9c39a86e507b20f7c02281130236048c16481730c0a050c15382a101c6033409b872709c204ec296813e82933a6c2f88ea482870f64089811b02e61b8c37086e70dca07e489493f909c2171450986f90dee0a3c035413f8dee1b94509800902921eb209dc0051d5e3d8c79f8cfd1ed504de370874c82470f6437c86e30dc21bdc091411b87b21be437186e10dee046c091c6231ced046e1ec81130592259a089c6f90dc61b8437b802281d700147d480011e0a519479840d184a20dd2062c00501ae019479b87c109a6074476d40bb84a2371401e4065800a035c0688ebe808b031475280451d35000e070800301761be437186e10dee39dc8ad862501d60d040ed80ed03a6437402d835700c903ae37086e725f1000e00180050df21bdc37d873503f6088c8ad92a514260b140048e3102260764032405d800a093c1268e9e80071be437b8e77017603ac1e5811b02c61b8c37086250c0a001437c8e971db63b8476b8f9125420ab43b5876d23221de48cc82311db207bc001805d11e63b9494e8359117d000e0028edb04ee0a440018eb7253a104c4668ee48237001437c861f24223bac1118e971db63b8415886b904ee467a075c0eb00120ce409140ef8c0a39da075c6e30dc227147e3862881cf1be437d8379084a0eea070c059000a1be437d873504462e4c95183bb08720e0205dc6f904463a840028f3104ae038437b86f922b61b9c37b80bb235d0386002836a818b00e401b8f088137026c5c240578df21bdc37d81af0c3623dc10b809b1c5900160758004804718a473b40058046038437c86e30dc21bdc39a81b7000a52c4062822305ee2ed478580e71efa18a402b40c59fa2001607086f70df2031473b89c5036e001417286e713aa057c35740c5836e008c07740578dee1cd451f94451e49008e00480c501c21b8c39a80230a5a120c0f4805b29620be2011c6f90082008c1098ba106aa314409b86411cc1008e09f805707121bec0468d2f0df2010404d86e70dca008c0b784632246050c08d8ccd06ae06aa08dc13f0df6023469786f90082026c39588851032595c09f86fb011a34bc37c804101361cdc3728463224615c40a1857b0aa6061c58140238df61be4020809b011a34bc01140578df6023469786f90082026c39588851032046c02b80239bae37ec09d857b0045015e37d86f90082026c0468d2f0e56221440c811b0dce1b9402b91c7097233347098113035706ec56c413b8df6023437c80410dce1cd46eb8dfb197a47fc1aa86851852271436492f7196d031606280c31831046e37d86f900de446c70e40e18dc61cd407094b1023606ac43c8f5702761bdc37c8fd100d504ee09f86e10dce04dc1d59201027631cc516937482471bdc37c915b206a0d3c1448d9c8237046c371873501c23f4460d40e78672048c0e989d481c3016c37b80e101ce04dc0f4801681df04dc0f486f7002d039e07080eb01cd019637c86f700c9039e00282e504b9001637c86e30dc21bdc75182f7000a39da070c13f0e6a06dc07380ef01c2079c0e28fed06fe21dc1ea81a10df61bdc37c95eb22b609dc1ab8f5b23be2e1431e861a838b04fc39b86f90dee1cd422481c5026e48041118bb5145a3c3c7808e9b1e1a3ae4127841716ed071639b873508921bdc37c95eb04ee456c0e081cd038a3aac46a8eca839b1bdc81a41c58df21bdc2358ba70c7a398a0e0c6f90dee37220dbc1ab0dce295a0d1c2191465050e37c86f70f5a010433341238df21bdc1118122827f068c09f86e302863a8c0db8ff91eae0b0c4b241b78286068c09f81a51f86568a0adc4d10dca1ee428d815a8287050c09f86e5152a27520d2c6e31269068e0d281438dc241140d1813b026e04fc37392f70e6e1b8c39a847d142653544b2413b8dee0d0437c86fb04463c145da82150286023409d835b1e8506ae9488fe8834704fc37283cd067504fe09f81738df21bdc73b413f8346039c39b8735027e1dfc23e415b829e056c0a9413f826e463c10681a3027e1b8437386e502e64a0427b41a38346069637086e70dca2edc4a341a3834a068c09b86f90dee) (q (ReplayFast.packedGroup 6 0x1479880231e96036c00685ad00061be437b86bd00620f741f18f471e8a11440fa84710002204451491a31e0a04d42f8860500c239f2018c0051e62008c7a586bd001a000c39b85c701ca40941648001049a0a8a011c00d00061be437186e10dee0f6c01182c924950036240803080071b9c1a381f9001a000c00287350da21b2c2428baa801b00dc0b8800300661b94370800d09e600e4240803507da001437b86fb01c2186c02b82571e0500e6006803500be00147b88f3d1ea63d8406b82af037e117414e8472801b1b84372804509ee00cc0018481006a001437b86fb001a3ccc0298f52801b1b84372804509ee000c002803307a6120401a86f70df6003479a80531eb100360018033006a011402e86e10dca13dc23b8481000a1be437b86fb001a3bc479e84d5013603dc1c783af1bbd003601a8039000600cc022805d037e1b843a686e509ee001439a86cb08ee120435a87370df21bec06b8257055e4a848cf800d0ee609dc22c885901f6062c5028f0d0aa217c4333405d8dc21b9427b86fb0902001437b8f3f1ee2014e12b861a808b055c01bc003006600dc0ac8f4d038603b47a787370dc61b8437b86fb0e6a120423b814d064e054c26884d324263d1c1e98f45215a59c4258805b1fda3c7470740379e9e3bcc019803709aa13747a683d91e8d00de01a803300061b8c37086e70dca00dc27f8175090a11dc3e08ec1163e1dac3ca91a91df61f0c83184e12ce2299a01bc033006a00147a68f3107b20f7c7a38f4504ae45f201aceaf006a3a6401b8ead09aa074474b81631d4100de75780351d3206f401983d907be3a9c75284dd08ba494c3fa910b275a5a4c74b403582ae3a82019c0030063001496240038066000c00281730c0a00c401a80371d3e3c9c78b94e7065100de01a803102e618140198003000a1be439a806504464a940f7803729ce011478f8f2d28bd011635e82a2806f00d41518003014100d6019803504ae00da01ac0050066017478b40318006001437c8035044607f48eb8277254601640188f3b1d3e3afc0298f34806300c401a81fd2546016437c822304ee475c0198003008a092c78f8ebb1e36014e20d82b6808b00c4019803780ba3a72018c03523ae000c0fe92a300b2015401886f9044609dc0198005054600dc06980a10d7a3c7c76582ad00e2022c3b987cd05bd00de0028f3b1d3e3afc79a82cf040500d60b986050066000c00286f90dc61b8437b86fb0e6a011415180651e763a7c7818f17006e07c4314803504ee0a9c0d28c9d02fa0f2c3b5863b0be246447188b911e6a08c402983d5017a0eec79e84130a02224a032c033008a0a8c001806501431af4755406580660114151800300ca1af478f406582e600cc02282a300ca00dc302946523221dac9c5406580061af47874045808a019474d824b1e01019612882cc808b001474f8f03048e3c5a01ac1730c0a00cc00180050dc61b8431286291f1e0a8c01a86bd1d563c7c78794e705b2519201ac6f70df20a8c03580050e6e1bec39a8f03176a023430c863b0e4e110c02283d51e7900ce37c86f71cee000c00287370df21cd401a8f3b00ca07ec05d830704463cd42268ebf00664a92032c065000a00d474f8f0304aa0a8a032c005006a000c79d86b71e82187c1f78171000a3cc401ac605000600d403286b90d7a3dbc30f8f5f07d6028405dc0591829028612b800529ce1be437b87351e1e00dc3b38f671eaa3b2c153828514022ed2032c03504ae0a8a01ac0031d561af400287370df21cd415182531d3607ec60a8307044601642268e95254a3a94019ca13083600240e04003800a000c08d803307da00d474f8ead1d3605241298044806b046c01983ed0006001401a8f3d1e063cd412a85f1008b1be437b86fb1cee2ebc5be83cd1de900d608d803307da000c02286f90dee1bec06b825700e21dac8c8803500ca39dc30283cd0c3611d40508baf1c622ddc1c78f0928ca3c6a050c6f700120c641a080ea80cb00d40018033008a035c12b80710ee6216408d83ed0df21bdc37d81730c0a25e41e682a30d723c547ae85f10c8a026c23a81dd1219018637186fb0e6a0234004805b187e46f201ec62f05c100d60018033008a035c12b80710ee621643e6876b2322046c1f68f111eb217c401a8f69007a018403286b91ee63ddc954864b01423cba032c6f90dee39f410d800921b23cba030c60512f2190c35c8f72807b000c08d8f110df21bdc7908e770c0a519201ac00302363c440198f590be2011406b825700e21db43f386f90dc61bdc39a83f3207e0dc4766839701c6104c2438035019633d4030403583aa0332019c11b00060f4c089813b00663ab401e80351ed100f60028f3d1e221be437d873506f23d54212842f01ce16dc1538ecd121a050a01ac11b00663ab40028f3d00063c4401b83d301de3d82019c3d3022604ec0028123017600f4019813712ce031479f4033800600cc1e9811b1c5602ec0918035006e03bc0d4816903ba23da01ac3d31e1603bc01a81a91da900ce01e80bb0246000c1e98065026e03447858eb9006603ba068c735000a0a9c37c86fb242e1bdc01b80d10eda1de40778ec7050a1edc0c98f65121a29e477140ef8df21bdc0778cfc826f000c00286f90dee3cdc7818255006e03bc3b3403d8176048c00183d30226) (ReplayFast.packedGroup 6 0x234697872b110a206407e848906aa2f7a09ac6411c4504be02d86730bc25aa482e817b0cc24752092c39103f61602014d51d00510116022812f024a0c5a097c125003a298a092c12500b603562ed81f301a901160928045025e07cc02d412f824a0114078c05b0bb603560da81048153141c80a404581e216b402280a900261e0c5ec40a9808a2dcc09280a90142567c5278b7f2a3a0352054c0f1024a011433f850722be22144458819105e212c0548bd8808b049473c92b901e216b45ec801902360c94022411b8ac2061c08d4125824a01040978bb1003a3b0a097c12f01e201048af888b109604d400985b30ae215ec4638b8a826b04bc8af888b10964c54078412f81e20104283850516fa45445c54125808209e208dc7db246903c6020811b1682084ca4b812501e22f62092c04102462d0208dc11b008204945d081e304f104961ab8355024a2f640788b26824b091452a9497024706e402d411b80b6046c5318123166a0d5c6248a4c8247298c02d811b18922b1a08dc0411d85045e33b82a1032e0a92020c00909da016c08d81170081046e80683af159a159c02d863b01ae194a089ccf3021b0d3c6cb410b9a8a3504b128d1e820f33e46fa8faa818f060c13580c7020a19b404a85e109f503ee8b8874d0e9628fc2b8868520ad018e33e8062810302043ce40f7813e004a079c34f00d102ae3198d0280db58845664069992601a46ba80ab01ee0aac6b88b210cfa03cc6a58357154e018c0388fd5002635bc00883f5071e14dc6bd85751622576c27f922502d501a605580f7055635c4590867d01e6352c044816b0b96324c1ab8aa700c601c4036826b1faa004c0838d6f1af600442ba8707071e01a434287411132214418785f281ef03dc6b88d770c7a2d8a07bcb2101ee312454840f7952235d46bb8b2101e6352c05580f71ade03ec009962518d635ea07dca5f1186390207bcb210d02458405540f399260d541ab8bfd00662a9a055cd7925762d2c5fe8c931af20d5c1228aa68007000c05540ef80060822024c003009103b60018bc881d7000c18440e780060b4a072c0031981038e0018a9881c3000c47140dd8006418206dc00317d5035e001933281a7000c44740d18006395a067c00320e103160019408817b000cb1940bb8006518a059c00322d902be00186f4814300141d39067000a1494b1092830d062b32003c0031fa50016ac88005021a001c941867f0d0602840208a3c81434a0c3418d3c800b45742b483a70a4e131c37986eb24aa02cc00283c0800f000c6ed8569074e149c26386eb146a585400385bb014211dc8f3806b06724a3a050c0030a4e0e9cb0a85bb0ad2131c37986eb22d628d4ab396412366437c9fa409f80064512003c3b5000d022e001873a80c3157c009405f830e004a019c0032c51008e00194a6802b000c02f4013802a450c00a8c79002a00cc39680f3002635b40088709004635f42bd850100c23f740978e1911360e242318531104a019636b83e680c3005415580131b0a03cc342868b0d1236046c1959f0f8e562a011c013002a00cc01189fd28d900ce00a8c790142004c00a8531244a2d943198d80802700548a1834f1992018463f80f306b6004c66d80150e5a32e463585310066051c2d191930a02432a019c34f002a004c66d82ab19c20c0c0194061a0d6005202bc2b32a21014e34483c2807346dc4e695108027004c319819f2cba005602980610046005402b805b00ca09dc01c92de80cb0184029808b00ca56f2045c08b00c2015c02d80231892336a045c06100ae016c00a802300723112030c00300ae022c02d8015004638bc020405d8cfa027c100856d060a09fc825401580ba014c00a80610c82015a030c0af00a636140309612815f022c05080af0006015c33b8023185a0102057c05300d5028602981c88117002402b406580ae01940118b2503ee19046254071800630b2032c05700b60186624802280bf58cc30c405d80b6015e671834f1b0e014e0ed8022808b176c339924d06c60de4010814b015d00e62ed82da806f1a143458286806b000ca3b4031800643aa014c67910fe11dc774959f0752042c2ed8a0910ed008e011835706a63254536802919b6097c670819904be3384a1780310067562459e402980460d5c2768ce306a631e464a4023950e2aa40148aed067e2a1c554802300522bb401993b115cd00ce54d8a53067e0492018c681019e5882014ca6d09da2b940e58aeb0c82294a011ca87155250bc0048aec801b09ccb3b40058a460e84014801f0cea07540f386a701ba0332001c00302da003400180050df21bdc39a802307b600c2011c00d000a1cd43668035006613fc00187370df21bdc37d80231ea23cc47a28f4b03ba1aec0b08297064e544c2588620806b003400180050df21bdc39a83d700631b2c0184033801a001439a86cb00661bdc37c8e77001a3dcc0028f3d0d72000c37186e10c4a28a47888253054500ce019800d138a003400287350d9605ca019c3dd000500c64e28e76801b00340b68002801b000c0028f31001a008c1f283dd258a3d2c35e80051e62000c37c86e30dc21bdc73b82a30c52094c5148f048047001479880030dee1bec7a680230c36015c12683b31e09008e00180050df21b8437b87350dca13440ad81531cee053c6fb86d0801b)))) (q (q (ReplayFast.packedGroup 6 0x1a148e9829b00ee45c401d80490e9a0bf4741834904b2044200ac0270016000c33e86c90da225d494a82e305de1a148e9829b00ee19448b88015007601243a6801f05fa3a0c39783490082096407a40158016000c33e86d122e2009c4ba929505c60a2c328829b12b259aca2081c10682103494b800105e6023c02683d7073a04cc05c400b8016009c00187130536005a007d17118e5002e8b8801500361bcc01a802700060a6c00c800b044602bc33d80e7018a31ac007906f0211039e33d803e818b1d7c111801f0e5e070408381bf0c6606ec7fb40af804e000c14d84cd00061b4413d829b226a1d341788e82801f088c0df83411fee3e4c0e6800e8037006c001829b02ba0d12024c74d2502274200dc01b0e99007e1b083408037009c001829b00321d2c016801f068a03144c74015804e000c14d80190e3e4f2c9f3883d01dd000e8b880270036000c00a871f065e08a418283ff27960d1c00c883d015e152c0734015803645c400a827b04810056759801a8007006c33e82dd00061bac38f80488007000c33e82dd003645c434a874b002a1b1486c94a50541000e33e82dd0176006c8b880270ac22564001929526e218b2001c03b05c6000a088cc6b008203d60e0810701ea0a6408892e882133e3c0e4401ba866006a04bc09506a6052200dc0270a9e1a8413d91410dd21c7400d874f2ce2169402080970aba00fc05d892302121a843a7827b0e3a45041978027057e04c411181bf0682541c450410984f6009c00d86a1059609b41af40af8322437c08480ae81670e64213840c815f17ac05740358166090a013c03511ce009c0b081ad06aa05a20d6c8e7035903ee01d874c804f07444738027002601040ea803b0442044407d41d591ce307433e81e90335074634c81d100761d2a0e8c6711839073ea60884f1a5106b633e8071030f01440cb4103869e04ba031c67d19bd0146081804104d6061c081804101ae0bb412f867d243a47ec02881ad0472018c13441ad80a210cc94c88d8830f19f44a9410385da4f04506867d05da192c13086d105da19f40c385ab04c6040c3c241878116073c0d68a19274106162e68259272104fe4ac8367032d042e0c28012814f12640c380a680830104817813e8013002408541078012041a07dc00901f500de0048036839b00248d740f5801203d20e4c0092361005e0048016801f002400741c5801241e2042c009010902d600480b4811f002404741c380120c820e0c009147d06fe0048bb4837b002463141bb80122e6a0dcc0091d1506de004902c836b002473241b3801240d20d8c009207506ae00490488353002469e41a7801255220d2c0091c110446004811083470024742419f8012314a0cdc0092bd5066600495de832f0024a9f4193801238ea0c5c0091c4905f60048cd482eb00246c94173801236ba0b8c0091b7905be0048d1e82d3002460f4161801232ca0afc0091b85056e0048d5682b300246e741578012371a0a9c00914b9053e0048ac0829b002457b414b80122c4a0a4c0091941051e0048c8a82870024662413f801236aa09ec0091a3504ee0048ba6826f00245e24135801239c2097c0091b6504960048e92824700246e8411f801238fa08dc0091ce5045e0048d4681fb002470740f18012343a075c0091a8903960048b1681b700245bb40a980122f7204dc009165d02560048a92811b00245a4407380122dc2033c00915c1016e0048aa080a7002456840458012382a020c1db0012439458740158e3e4f2c41e9171060a0d1c03b80bb0a76047c0758190801b00246878053052d002602d800d01b6005402d80091cf2003462481a6802b016c0048e79001a312408d4009801a0054004805b01b60492014ca131da608fa00ac009001a00540148009801a016c135800900820bbc1a286f11886403a020c26b0cee4eeca23809500e609a2004c009175900a6020914c803b15d4037400d803a0034091805b229600760068041003a002402d872905760d5c1408afb0c6a2bfa00ec041005200740338cfa803b016c2ed801d03360032014c00900b6003439e80290cee072c16a402980120114020863919e50076006805b15120034009801d01e2003200ec0410142023465e803119f602a4109400d808228f4006832b003a04f402d401d959a0074014832b001b1904022400980b603f4006809b00121d4c09240098136003407e805b0012379409240098136003407e805b0e5200240728319121a01ac7e5869281cb003407e82228013003407e822301360234004805b121a039482e86970d26284c4cb91750635039604d800d01fa049204dc05b01b6003402080fd1479003607e804100b61ca4097843b04d61a14006811701422a240728fe12686026c333807f0ed23e9a072c05b0bc210ec3528117020a03f457492f725321bcc376830b12e203940d88b04822f016c2f0866104d6045c02080fd172637040398617014b17845c98dc104d6041433b8135254a02942a3808a826b3edc4ea411780b60c6408b400d80b61784004800d126a1784509823b0d4a250a097c05b0cee00242a241258e52186403540cf815e04141c1810504d6033a07ec00901fa016c2f0867302f60844acf945d13264bdc8ea80e306c503f602d959f0bc2066c02d86732b8204bca2e8125278a0e2402281350c82) (q (ReplayFast.packedGroup 6 0x4da00ec3f500920074aed40878d020704056821d010d02c6092846b023502b65e881c081331a04045927f00f600ec3a681cb0d02026405683890ae201c400b8c4900822f0c45c80ef07ea06cc0d89275106606ac404886c815b2f0c01f4099978600fc624804101ea2f0c0588681002e072c0568099012601c49e281c101ba032c4a5948f12360f244ee40ad81ea31245e180b10d0201c400b8041039602b407440f5978603c600b80ef869e056a074c3f501d102b62fc868100e20d04077830527ea20f41b68183015a523a077c341107a1b4ca4740e98bf21a048058dd526de121c9e2823d214a03a40008fb504960732073c07b265103762b88ab701ba1a1c1a7817281bb174c75a80f281b7041c06d915b06ae076c0da40dba2b6041c05cc0ef036502d60ac863701b502a60c28040814306d4083409b816a054a035c06b244e02a2035c3ad020e028405c80dd0c7a039c04d835900d6054a073c10701ba02a4050891701ce078c00680ef8c7a0732073c0a90142041c48b80b90182003206ec0b9018a0282035c1e300d5031614b81b306ae078c0a540a1817202846e940c186ae06d205cc37b030e06a2054c0b90152030400181b9075a041a060c0b9075a39da054c0b9038203041d681070c6602a473b809b06b2256458440a9875a02a405c81c1020e18cc03980511ced02a605c873d069e00341a880a88173030405c83df018a03741a98fd715be18cc56740ddac42037464d885b1faa54ea06ec63312b20374b1083a281bb588459a40c581720f7cb1082ab1fae185a05cc0c1075a02e418a80c507a60f8405083df1baa5094b1086b101ba39d46cd8e7f06b6090413a40ddac4250946ea8315054655e412086331f3e3a241ad8da28173037407391e7075a02e2073d1e7146203741558fd714fa2d343198d1281c72d4c3198d2681bb0f7cb108fd710b503162929621018a18f431791c4818b14941d680c50c6e588476140c5ac42044a060c3ad01820314064c0c901b333cc31b8b40819318f43178b42818b120467b82a30c6633fa060c4811cee067406095b1033a043431b9222818303041a7862f0c7a06745b540c1833a0d3c6d18633054502e605c86370c6634ea05cc2a30c5e2d5a05bc199023615cc08f40b3891a41f2058c5330819004e2a98012815f155c00940a7880a004a04fc18d0025025e2038012812b1674009408f831e004a046c4a50025020e253801280f7158400940798aba004a03bc55b0025017624f801280ab1c243d7404d8ce6036201ac34f1571009e02a834c804b000c8ed401f8c0a07b200dc73d0049005e00b809f0026006c006801f071a065a00fc033002d006e00d8143002e00c4109817d035e22a404a80c9108a272a00dc5bb002f003401380170d0a536a00bc00d00060a5c0b0801f0426005c020801b020e173401a879110ca202c4368389034e0e540be8565146a004a01ac00d004e1c6c0b0801700820fcc1fa8013007e05241a98095118624ac2b0811d0de6022c14a826701ba04845354027801a000c00d80b0803f006c00680030162003408c80270d5207840cb401b8036070400f8685004f536c006401f801a006c0e08681003e084c0388119012d007e006803f001a000c14b816108d616b400d81c10bb21a0400b8041033e1afc43988051032065c00f801329260e2450e401fad02029c0be80350285006e046800d000618dc14b400d801a0a5c00b801a801b4b0c078802703960a5c0268017001a005c02085d9052e0584340828d02fa007c07195fd0025007e0be868102f64cd4109801f08d6386400984ff035e2f04452404d80320232024c5d30e0e08cc1fa848d10c25614aa64035835e0af2013d497004d00be31b828d0381009e013829701e2084c00f921f0025009e277801a803f009c0208c49003d009eb12816125862f0c00fc01f0292005c02086b50e7a003429980271b96051a013c0270b5a0c54385808d0f6218dc0d787590381009eb1280a102c1007e1a98094803701440cb80510292000c078867d00e2084c09f81430036138c009801f06920d140bb830518aa051a00fc01b09c6004c0018051029219f4038813f0286084c0208129020e17340788259003e051c385835b016e59443b1401f8036138c009800300a2052433e8071027e050c10980410252041c2e680f127ea01740bb807902c1006e33e8071066a010409481070b9a000c07883f30342299c1c2837f0ae24becaed834706924fd40e086ed1296051c3cc870b1bc5005e1358017052e01440cb9609069205fc4ba86110126223200bc08d002e006631b81c0802f19dc13586b50036065c04180f1006e2fb40a3870b002e004c2f0810507e6006444c87410ae215d42c1821302fa0d240188721247e071c88a84fc8037312496140198d6a006407880c1010607040cb862f1892041a00cc82f002e004c135801904262b748924019905e005c009826b06ca050c56e92be802f005c0f981070bc200f200bc67704d60414a7d808a802b0564091857b1fba1d440de868508760102007c3e502da43fa005c3e501d244e41f083db017601ec376834525ee054413380b3070e00ba001c003001619f405d86d112ea003c2ae859f01f5003e00580030cfa1b444ba9295002a003c2938003001619f436486d112ea4a5401382e305de) (ReplayFast.packedGroup 6 0x114002856900164a5c68480068017000439c8569008a158cb108e4f054e38cc003d22518e5001600084c70e7224a477384cb27e23f24b1080050f9200240038e3307024ac41534007800200243e480790e720114001800b244a3734031940d0d8a44e49e686e91726005400b80070491005e00096210c66185a00ac0012c4248941f68fc50cd2471400080032c4255d400096210d3a0ae4b06893a801b43fc00040098e5a0002002c0010996059c87f4001804e00040048005004100260f48043001a0024000805d002a0d5c03a80a0802b010c028800d005a0d5c00a40018086005c021803d005e0d5c01d801501aa0154021802f007a0d5c01d80150cee0024072826b006e009c000805b0e1600fc0a68053013600642f0810507e6029497680a680ab010c017803d06ae00ec00a8009007e03e4083863d013500ee0048027008600f401d403f804e010c004803d007e00ee010803b071a03dc3a69433291d00fe0138043000200241ab805b007a053401786b5002a03941358677006e00fc1758153003210ec86e807f06920a940bb809f041e407c3e88312807f010c017803d002a002413586b500fe487201ec1e9004d00be013805d005b0a5c1ab80090295004e340801300822b540574027805a065a010c021007e066a010c03f00dd004e37780831c81001e0b585831cd50006a178001000e0004391942f0012434400993f5060a0ce434783310272305a000d42f00122fb496d826304ce4fd40288ebd06724e040008cd720820cb409c8c17002601e40138377171a540c4aa4001867250bc02892db04c62fb475e81a30d5600249fa938119ae0cb40008139182e004c1fc94c32056055403e809a800f01bc39192db000e099c9fa830500a2074c19c83310272305c010821f01b500864aa808d01d90056003814d00de014404280e5002a019c010868102a618dc0e095c1278a08bc029402180de041c003805103690056003806f00a20284003802f02a5004e0378013013e01441a380170de2001c02a81c5262e0052009c06f00a2001c00982e504c60a8400b8681010d004e00981e900dd004e037803d004227544c9801321620244066401380de00f407b89d50025010620580ae804301bc4ea8021007a001c03080f700270334a238041002e0ad4083801301be0a7a009c6f300de01440038259068602bc00983f30c2a4b04022835710ca052c0a6814f00e602fa030c061202e42c201ec06f00a2005c003805500de005c0288007007a2f44043c0c1020d00f601e8107266a50144c5808f068d01fe135834506160c342bc834900fe021c04f8093013a100a049c0a300422312043c26b068a0c34b048579069219dc0878c1709f6029c11c407f84d60d1418683490af2030c0488c17012e264a039c053071e053a037c007032d0176028804280ab0d5c0a54045828a4e54021c009035100b6003819a8013001c0ed819a800f001c0048033007d00260398107000e005c00180b8800f0774003805f05ae0d22003c009046a001c004802d00e6041c020804300a2005c7ea804507ea03ba022c017069209649fa85cd010e4b0409e81650021010e0208007008600240168135008a4fd407540458aea01cc08385cd0e16560c0224043800e00b40048073020e010c020868900aa055c1fa95fd0f22062c430915110a6206c0d2806f298254f4188801680ab010403981070b9a15d4b12834904b217549fa816e808708d4004c009027601cc03f8009026a005631e8106801301fc0bb802d00e6041c00a8017008601042e68007008215d4004870b05fe0114b12868915e60c0444c815f105e45449b28170808b05641fa927900aa12340c991510089010e00b8015005a15d40bf81770cee09ac2bc960907e61a148928835069e227c3a080430e16070409e8c25021d00560398107002a01744198863012600b403f83050366589497b804081274b6c5f680a880bb005403f8177005a449402e83f3008219dc0634015805a15d403f817701264544003815f002a46fc8a9409380fe05dc0168073020e001c182857502e24d94419883510c6227c0de8723012601042f080ce81270564979883e80ff05dc028803301e201440168073020e021c0ba807f0082173402e88311066218c9c88259068a005c7ea8305036204b409e407f8aea19842bc9609142207041f98685008639b4892405d87ea4494add968b03164544037402d815a02640588093000e02d44fb807b2af6077c02e807f27ea02bc0098fed0d5e102c01685e3161a59ba02ec05d012a004a058c093000e048c0588073020e02cc02085cd07ea4fd408b801705fe02dc8a880fd036e1234a49880710a6206c25b94c0816f02dc08f81c30f6902ce11a8093800e02d4039817f00be02cc13585e10cee043c3378093118a2e4c3ce40b380be05dc0038123016204940398107008202cc8a880b7023e2cc41e340b3824603f40db80b2816b01cc34f80ad80a202660978087869e005a039cc491786072c00b8099010e039c03988b90206005c02080ad0382068c00e80ee815b005c077804103620fd414680b703664bac694407381ce02640e58087189201045e1801701de03141a7812f00e657f40178068810f021c0734095812a0332043c8b9010e31240e580990c0a068c0f18041178602d400e81250c6e))) (q (q (ReplayFast.packedGroup 6 0xbf4b228140803b014c007868100e6087c99a8039069e3124060809b014600040a0801d0092045a00ec07b0216004a00ac01d01e5003e00780ff01e6008400a801d978602ca00ac0530042003c07980ff002a00e40168cf7078632c45e89317173233fc80986ef0bba0072016c0530042003c07980ff002a00e4022834f17a24c5c5cc80a30182026c37785dd0002007600e807b0081008600782a3004200a61a7863300e6026a010c00f054618cc0398cfe801f016c31e80210072003c1a7802d07861a2402d803700662f44014809f0d5900ce007834f00e60362016c00f006a00b400a8020805b18f402d400f80b618f4010800f005a047443f801e805b0084007805b005a00cc05f402d97a22f0c31b80c28043044401094cd0b9d003e02d800f023a2f4431b80f4801f016c0168637001e036c5e8810e801f03f45cc8637001d00b6235803900b600b431b806b80da03c404e402d80a60044a028389005a020a02dc03900c200bc02d8081069e0334a668bc317320284062806b012502065a094cd17862e641e18b37042601aeb12807b00be004a02dc05b00e618bc048405b869e18bc03680f1168500f63428689022900ee642835b015d00e601c8063004e343431b80731a0500e6031802700e60d3c040863700f1005e029803d198d00360068cd2801701cc000800f000200ec01c800b00021a1400b80f5017a02ecb04807124fe01ec02d835b069e0f0c656821304fa32fa02dc0af019e030c06d8011042e15d40e740398002043200bc67d0219002e000807301320d3c6424005a7b60252000c0370072047c002868d0c0a1a14028860b0c1201b4000805b16b618cc69c4001823e038c302800b0c6634e433886c9288a45640008017212e34d42808d2280172d6c33886c9288a456400080170016425a02dc67100a22814a1c80fa807300dc002868b27b600e200bc05b002e01aa01cc037000a1a2c3028685020a025433880fb0dd259c404240058072001434580ad023e029c31980a8810b5824090403986a20014346868b0d0a0d6c1e180352c1203fc08f8671017a01c493f811101ee084c5e6803900a22f3a002c60b069e023c2e582ff0e0e001418f87d510f6014c008848b01070144034405380b6014a002c609011e18cc1aa85cb05fe1a3434587070d0a1cfc042808d0022016c00280bb01ae020a046c05100d2122c43d882309be1404046867d22b2024a042c0a32c120212047c3550d1a1a2c342834f0c0a1cf4047811f01460134042408f81aa58240474053800a014c07c400d820e003205ac0d10019027e0b6800c80a7058c006402d8a0204aa00cc0190022031c05a80b70c6600b406980fd01b900b605a80b701ea014c04f820700d200b40784053811218f40794019869e02e400c8a4915022a2c1ad8053042603f43198a8c80a700e40294067801a03bc0338107279901ae03583ec825f0d3c066400d80da0032020c05f008104b603d80ba82573f8c88d412986ae0d3c06f412787860d3c06740f9899203e4267406180c22b1405441138006009a059ccf7008b0d3c0594017800a01141e892310936131a007c017022500060078000824b239c0004123802e291a090c01702f100d600b803481130224000411f8556000208ec0170c2d046e00b86568233005c2664117802e4812088c0172299043e00b8846821b005c52c4109895a0002083c017114d041600b8d16820729c400040fd8606000207dd55f000103e625d800081ef005c53040f5802e216a079c0171d1d03c6912800081df14bc00040eda2720002075c717000103a638a800081cf005c6ac40e5802e2d3206fc017152d037600b8aaa81b7005c6c640d5802e3662069c017155d033e00b8da0819b005c5b44069802e01a2008c0170021032e00b8d4e818f005c55140c5802e2d7a061c0171aa5030600b8d54817f005c6a840b9802e29fa05bc017149902d600b8aac8167005c6cd40b1802e362a057c017193502b600b8c9e8153005c59a40a7802e3262052c0171b1d028e00b8da88143005c5b6409f802e2ac204ec0171b2d026e00b8da28133005c68a4097802e344a04ac0171a31024e00b8b668123005c5b5408f802e300a046c0171639021e00b8c04810b005c6044083802e301a040c0171b6101fe00b8d9e80fb005c6d64079802e369a03ac0171b2901ceb2e800080df2a7c641406d8a620002033c33d0001018e635800080c3005c1a783a280bb005c079405b8a52000202ac017024d014e0009143150901468a18000809f005c22d8b348087286c0ca403f8ec6017a01ec01700220d6c63d401980322a0a01dc017238900de8358000805f005c531402d8a3a0002013c0172579008600b8acc803f005c15c401b802e18cc64d4019802e0d4c008401798f2000200ac677010209ac3ce9609288e0d2416880d30255002e5a98b550a022d42004c50102d5001e00d801f1771001600091390dda1bac2b58739000e002c002800f0da2002412d8344800b000489c86eb0016001400382ab1f921bb42b580151a12018c0c48008802b000489c8715008a31ca003c00122721bac2b5800700d9002e000856b00d9002600385690e7200147e480091a12582c3684009800a001c1ce8739054e15a47e48caf000a13144ba826710e9001e7e48009000e013c11340078002) (ReplayFast.packedGroup 5 0x380c000801b9c3215ec7ee82c708c6226c1c4882500da019200cc00b00a613fc004800501da047c0758cbd199a140410980230239002e0048019001e2f52004c00500e6002400a86331fe1002603980150cfa002424081dd006a0092004c073000602ac07d86fd006e084c0288073001618cc0298009197d002e2f6800b00e61ec4096863301e900661a88014802f022408c40158152003c05380a900da03c400d400f823e004a006c6b5000b01cc0024007806e0d3c072400580a6001400c80150072003c01b8063002e001c030801d1726007c5aa8b5916a21c1c006401f80a61c2c1a78011001a024a00ec00f000a01845bc8005005d005e0028063002e01340174017801e018c111867704d6582427d88fa800b014c00e8037001e005c0098b930032005401c80050c6e0d3c07a80110132036c385800c803b005c00780130446001401c868500021a24b048126802f003c0098223002a001401c834f002e1a14344843b0c7a035200bc019002a00141a78013002e18f4058401780a600540078039000a00741a780110e16004c5c98017001b003402f81770aea39b49c6401d802a0d3c01b8013000a18f404b401380e6014c00c801500720014031801f003a0d541a786370022021c06d804d019e0d5c06980211786030cb12807b0025007600e802a803f00dc014802d023600dc00c8015001e087c1ab801f01bd00b61a780148057005401b834f013100a600c80150072003c1ad8355003a021c10f835701a6007e0c08042803b18dc00240198032159c08180e9000a03d431b80608033014c00e80150072003c107803703ba00c49948357003204a200ec00f020603a48bb8047009601640334015802a084c08180e9000a03240298039000a0054109810301d2448401483c3202603a400e8351292e007c340802f0c6e2f5a00fc08b00e201dc00f804901e900a600280150426040c074801d0ce601c401a401d815218dc0574015800a0054030863700e603d200bc63d023900562d6800f002a088c8bb81191c02016402140158072001401b8063003a013c00b801502ee017c9c68575106a227cabe803b007a1d043859607051a18f46414015801e0054006401d800a00dc00e8b330c6e01cc642401d80a600140078039003a00340c180210c3a048c31e8b38801b4464006401d801e00560158b930bba3902006c9c300960164028807300da4f32002c037000a00741098015001900860bb803e803b0774079401580a600dc0028c89007202b44588cc2800b03fc00280290545001601b8005002a03cc059800f007200dc3409335043e01cc00e80ad19fe04041ad80010e86)) (q (ReplayFast.packedGroup 4 0x241a78073000203d4070800d000a000c039800101e9000e029805100d2000c003806300220004007867d025a004c00a80c301b6015c03c401580a60144034801101e2022427f911b102e20644168015019601d4afc80a4802b2be486b80e707ea01f2009c05300060044000838f00e6030a007c007002e000408640078002002407e809b000e008c1aa8086800f0004004835701a5000e0358001806e005400180130002001c00c800f00a602c400885010105003e01180048007001c00c800f002a00040098097045a1814002806d000619f409681dd00a201fc14580b11b9a15d484d40198032004e08f8013001d0066000811c802b0d3c004400f80020024002811f025d001e0178001001e0442000c053001201543198009000e00043198014800318cc2e5800900a20004245805c80030144000870f05fe0d5c43d8019016e226403481dd1fba024a00cc0010506174200ac1130009002e08f80048013002400a80050006009c0398b430002002c1a981dd1491002e0298009000a000c013805116761c2459c82130a02006a004c0090016003c0398cf28017007410980ef001a007410981250c0a00640048015001e33ec67b81090206002c641806f0dd6495c1ad80b5212100760298605003200240078cbd000a000c0288cfb199a) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41445 : (runProg 6 (evenMask 217) (s41445,get4 s41445 0) p41445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h80 h84 h90 h93 h95 h100 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,Z6967,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4639,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z5240,Z1902,Z1902⟩,⟨Z2611,Z5781,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z4941 u90 90),Z1082,Z1082⟩,⟨(R u100 Z2073 100),(R Z5320 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2816 126),Z5862,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4171 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),Z5045,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,(R Z5410 u90 90),Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z6350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4351,Z629,Z629⟩,⟨(R u65 Z1700 65),(R Z5154 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z5627,Z2412,Z2412⟩,⟨Z3384,Z6734,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3716,Z7065,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4675,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5267,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2659,Z5798,Z2659,Z2659⟩⟩,⟨⟨(R Z294 u69 69),Z3899,Z7663,(R Z294 u69 69)⟩,⟨(R Z1124 u94 94),Z4964,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5350 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2860,(R Z5990 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z477 76),Z4227,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R Z5063 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z5466,Z2280,Z2280⟩,⟨(R u121 Z3058 121),Z6434,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4451,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1743,(R Z5172 u84 84),Z1743,Z1743⟩,⟨Z2446,Z5643,Z2446,Z2446⟩,⟨Z3441,Z6811,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,Z7224,(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z4722,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1969,Z5283,Z1969,Z1969⟩,⟨(R u52 Z2684 52),Z5817,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4083,(R Z7763 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R Z5378 u90 90),Z2175,Z2175⟩,⟨Z2907,(R Z6062 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u76 Z529 76),(R Z4271 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,Z5504,Z2323,Z2323⟩,⟨(R (R Z3232 u61 61) u64 64),Z6530,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4558,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1788 u36 36),(R Z5190 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u80 Z2493 80),Z5720,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z7498,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4921 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z5300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2757,Z5840,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4127 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,Z5027,Z1205,Z1205⟩,⟨Z2212,(R Z5394 u90 90),Z2212,Z2212⟩,⟨(R u121 Z2949 121),Z6138,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4302 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1577 u29 29),(R Z5117 u84 84),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 Z2384 126),Z5611,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3327,Z6638,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z799 80),Z4598,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1857 100),Z5209,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2544 121),Z5760,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3613,(R Z6907 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3675,Z6987,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5244,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u52 Z2619 52),Z5785,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z267,Z3861,(R Z7593 u28 28),Z267⟩,⟨(R u30 Z1093 30),(R Z4945 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,(R Z5324 u90 90),Z2083,Z2083⟩,⟨Z2827,Z5867,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z430 65),(R Z4187 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5049,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5414 u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u57 Z3030 57),Z6370,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4367,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1712,(R Z5158 u84 84),Z1712,Z1712⟩,⟨Z2418,Z5631,Z2418,Z2418⟩,⟨Z3390,Z6751,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R Z7097 u28 28),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z4686,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1953,Z5271,Z1953,Z1953⟩,⟨(R Z2663 u116 116),Z5802,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4050 u84 84),(R Z7693 u28 28),(R Z298 u69 69)⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨Z2131,(R Z5365 u90 90),Z2131,Z2131⟩,⟨Z2869,Z6006,Z2869,Z2869⟩⟩,⟨⟨(R Z491 u90 90),Z4235,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R u76 Z2284 76),Z5476,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3071,Z6462,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z689 80),Z4462,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1750 100),(R Z5177 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2452 u103 103),Z5647,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3447,(R Z6829 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7254 u28 28),(R u65 Z63 65)⟩,⟨(R u52 Z974 52),(R (R Z4905 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1974,Z5288,Z1974,Z1974⟩,⟨(R u52 (R Z2692 u36 36) 52),Z5826,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4098,(R Z7781 u95 95),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z5382 u90 90),Z2185,Z2185⟩,⟨(R (R Z2925 u116 116) u128 128),Z6078,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z538,(R Z4279 u90 90),Z538,Z538⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5086 u84 84) u90 90),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2332,Z5598,Z2332,Z2332⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6546 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4567,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),(R Z5195 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2507,Z5741,Z2507,Z2507⟩,⟨Z3545,Z6889,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R Z7512 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z4927,Z1056,Z1056⟩,⟨Z2038,Z5305,Z2038,Z2038⟩,⟨(R Z2766 u125 125),Z5845,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4147 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,Z5032,Z1217,Z1217⟩,⟨Z2224,(R Z5398 u90 90),Z2224,Z2224⟩,⟨(R u121 Z2955 121),Z6158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4307 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u80 Z1649 80),(R Z5121 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2391 126),Z5615,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,Z6658,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4607,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u100 Z1866 100),Z5214,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2551 121),Z5768,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3635,Z6925,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7003 u95 95),(R u1 Z14 1)⟩,⟨Z866,Z4654,Z866,Z866⟩,⟨(R (R Z1923 u69 69) u103 103),Z5259,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2632,Z5789,Z2632,Z2632⟩⟩,⟨⟨Z285,Z3868,(R Z7601 u95 95),Z285⟩,⟨Z1108,(R Z4949 u90 90),Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R Z5342 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2848,Z5871,Z2848,Z2848⟩⟩,⟨⟨Z450,Z4203,Z450,Z450⟩,⟨(R u30 Z1305 30),Z5053,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2269,Z5434,Z2269,Z2269⟩,⟨(R u57 Z3034 57),Z6386,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z647 u69 69),Z4435,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1730,(R Z5163 u84 84),Z1730,Z1730⟩,⟨Z2430,Z5635,Z2430,Z2430⟩,⟨Z3417,Z6795,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7178 u28 28),Z35⟩,⟨Z940,Z4699,Z940,Z940⟩,⟨Z1957,Z5275,Z1957,Z1957⟩,⟨(R u52 Z2668 52),Z5808,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4058 u90 90),(R Z7742 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4987,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z5370 u90 90),Z2151,Z2151⟩,⟨(R Z2876 u103 103),Z6026,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R Z515 u12 12),Z4246,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1390 u95 95),(R Z5072 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5482,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R Z3120 u128 128),(R Z6494 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4523,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),(R Z5182 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5651,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,Z6836,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7337,(R u65 Z67 65)⟩,⟨Z982,(R Z4912 u84 84),Z982,Z982⟩,⟨(R u7 Z1984 7),Z5292,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z5831,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4107,Z7837,(R u7 Z335 7)⟩,⟨Z1193,Z5019,Z1193,Z1193⟩,⟨Z2189,(R Z5386 u90 90),Z2189,Z2189⟩,⟨(R (R Z2930 u116 116) u128 128),Z6098,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4286 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5092 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2342 u125 125),Z5602,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,(R Z6566 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z788 80),Z4578,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1817 u103 103),(R Z5200 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2516 57),Z5752,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3825,Z7549,(R Z162 u12 12)⟩,⟨(R u93 Z1064 93),Z4931,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2055 u36 36),Z5310,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2800 126),Z5850,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,(R Z4155 u84 84),Z387,Z387⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨Z2233,(R Z5402 u90 90),Z2233,Z2233⟩,⟨(R u121 Z2962 121),Z6190,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4318,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5125 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z5619,Z2401,Z2401⟩,⟨Z3355,Z6690,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4615,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5218,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u52 Z2576 52),Z5772,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3644,Z6929,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z7024,(R u1 Z18 1)⟩,⟨Z882,Z4666,Z882,Z882⟩,⟨Z1931,Z5263,Z1931,Z1931⟩,⟨Z2655,Z5794,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3882,Z7615,Z290⟩,⟨Z1115,Z4955,Z1115,Z1115⟩,⟨(R u121 Z2115 121),(R Z5346 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2853,Z5962,Z2853,Z2853⟩⟩,⟨⟨(R Z462 u12 12),Z4215,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1353,(R (R Z5057 u84 84) u90 90),Z1353,Z1353⟩,⟨(R u100 Z2273 100),Z5440,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3048 121),(R Z6410 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4443,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1736 u36 36),(R Z5167 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2437,Z5639,Z2437,Z2437⟩,⟨Z3425,Z6805,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R Z7217 u28 28),(R u1 Z39 1)⟩,⟨Z961,Z4707,Z961,Z961⟩,⟨Z1963,Z5279,Z1963,Z1963⟩,⟨(R u52 Z2675 52),Z5812,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4070,(R Z7753 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5003,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5374 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u52 Z2885 52),Z6046,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4254 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R (R Z5078 u84 84) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5495,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z6510,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4543,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5186 u84 84),Z1758,Z1758⟩,⟨(R u80 Z2484 80),Z5712,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3506,(R Z6847 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,Z7490,(R u65 Z71 65)⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5296,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5835,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z5023,Z1198,Z1198⟩,⟨Z2200,(R Z5390 u90 90),Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z6122,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4294 u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5097 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2347 u125 125),Z5607,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3323,Z6614,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4587,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u100 Z1849 100),(R Z5204 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2535 121),Z5756,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,Z6897,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3833,Z7581,(R (R Z166 u12 12) u36 36)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨(R u100 Z2069 100),(R Z5316 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z2809 126),Z5856,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4163 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),Z5041,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2239,(R Z5406 u90 90),Z2239,Z2239⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6238,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4338,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5148 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2406,Z5623,Z2406,Z2406⟩,⟨Z3373,Z6715,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),Z4627,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,Z5236,Z1888,Z1888⟩,⟨Z2605,Z5777,Z2605,Z2605⟩,⟨Z3651,Z6953,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z6976,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4641,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5241,Z1903,Z1903⟩,⟨(R Z2612 u116 116),Z5782,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7590 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1084 30),(R Z4942 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2074 100),(R Z5321 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z2818 126),Z5863,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4178 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),Z5046,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2245,(R Z5411 u90 90),Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z6358,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4359,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1703 65),(R Z5155 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,Z5628,Z2413,Z2413⟩,⟨Z3385,Z6735,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z7082,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4679,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5268,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2660 u116 116),Z5799,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z295 u69 69),(R Z3911 u90 90),(R Z7690 u28 28),(R Z295 u69 69)⟩,⟨(R Z1126 u94 94),Z4980,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5351 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2862,(R Z5994 u95 95),Z2862,Z2862⟩⟩,⟨⟨(R u76 Z479 76),Z4230,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),(R Z5064 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z5467,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3059 121),Z6438,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z682 80),Z4455,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1744,(R Z5173 u84 84),Z1744,Z1744⟩,⟨(R Z2448 u103 103),Z5644,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3443,Z6814,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7226,(R u1 Z44 1)⟩,⟨Z969,Z4727,Z969,Z969⟩,⟨Z1971,Z5285,Z1971,Z1971⟩,⟨(R u52 (R Z2689 u36 36) 52),Z5821,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4086,(R Z7765 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5011,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z5379 u90 90),Z2177,Z2177⟩,⟨Z2908,(R Z6066 u95 95),Z2908,Z2908⟩⟩,⟨⟨Z531,(R Z4274 u90 90),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2325,Z5505,Z2325,Z2325⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6534 u28 28) u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4562,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1789 u36 36),(R Z5191 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u80 Z2495 80),Z5723,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3525,Z6885,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z7500,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z4922,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2030,Z5301,Z2030,Z2030⟩,⟨Z2758,Z5841,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z364 71),(R Z4130 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1207,Z5029,Z1207,Z1207⟩,⟨Z2213,(R Z5395 u90 90),Z2213,Z2213⟩,⟨(R u121 Z2951 121),Z6142,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4303 u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1578,(R Z5118 u84 84),Z1578,Z1578⟩,⟨(R u126 Z2386 126),Z5612,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3335,Z6642,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z800 80),Z4602,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1859 100),Z5211,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2547 121),Z5761,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6913,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z6993 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),Z4647,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5245,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u52 Z2620 52),Z5786,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z268,Z3863,(R Z7594 u28 28),Z268⟩,⟨(R Z1099 u54 54),(R Z4946 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2086 57),(R Z5325 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z5868,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z431 65),(R Z4189 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5050,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5415 u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u57 Z3031 57),Z6374,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z638,Z4430,Z638,Z638⟩,⟨Z1717,(R Z5159 u84 84),Z1717,Z1717⟩,⟨Z2423,Z5632,Z2423,Z2423⟩,⟨Z3412,(R Z6754 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R Z7136 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4691,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,Z5272,Z1954,Z1954⟩,⟨(R Z2664 u116 116),Z5804,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4051 u84 84),(R Z7696 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z4984,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5366 u90 90),Z2136,Z2136⟩,⟨(R Z2872 u103 103),Z6010,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z493,Z4237,Z493,Z493⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨(R u100 Z2285 100),Z5478,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6470,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z691 80),Z4463,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1751 100),(R Z5178 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2453 u103 103),Z5648,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3452,(R Z6830 u95 95),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,Z7275,(R u65 Z64 65)⟩,⟨Z976,(R Z4906 u84 84),Z976,Z976⟩,⟨Z1975,Z5289,Z1975,Z1975⟩,⟨Z2719,Z5827,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z4099,(R Z7791 u95 95),(R u71 Z330 71)⟩,⟨(R Z1177 u95 95),Z5015,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2186,(R Z5383 u90 90),Z2186,Z2186⟩,⟨(R (R Z2926 u116 116) u128 128),Z6082,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z545,(R Z4281 u90 90),Z545,Z545⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5087 u84 84) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2334,Z5599,Z2334,Z2334⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z6550 u28 28),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4570,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1794 100),(R Z5197 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2509 57),Z5744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R Z7525 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),Z4928,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2044,Z5307,Z2044,Z2044⟩,⟨(R Z2767 u125 125),Z5846,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4150 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,Z5033,Z1222,Z1222⟩,⟨Z2226,(R Z5399 u90 90),Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z6166,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4309 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5122 u84 84),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u126 Z2393 126),Z5616,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z6662,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z804 80),Z4610,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5215,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2556,Z5769,Z2556,Z2556⟩,⟨Z3637,Z6926,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R Z7005 u95 95),(R u1 Z15 1)⟩,⟨Z875,Z4655,Z875,Z875⟩,⟨Z1924,Z5260,Z1924,Z1924⟩,⟨Z2639,Z5790,Z2639,Z2639⟩⟩,⟨⟨Z287,Z3875,(R Z7602 u95 95),Z287⟩,⟨Z1109,(R Z4950 u90 90),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R Z5343 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2849,Z5872,Z2849,Z2849⟩⟩,⟨⟨Z459,Z4209,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z5054,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u100 Z2270 100),Z5437,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3045 121),Z6390,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨Z1732,(R Z5164 u84 84),Z1732,Z1732⟩,⟨Z2431,Z5636,Z2431,Z2431⟩,⟨Z3420,(R Z6796 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7202,(R u1 Z36 1)⟩,⟨Z942,Z4702,Z942,Z942⟩,⟨Z1959,Z5276,Z1959,Z1959⟩,⟨(R u52 Z2670 52),Z5809,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4059 u90 90),(R Z7743 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5371 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2877 u103 103),Z6030,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R Z518 u12 12),Z4247,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,(R (R Z5073 u84 84) u90 90),Z1391,Z1391⟩,⟨Z2295,Z5486,Z2295,Z2295⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6498 u95 95),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z705,Z4531,Z705,Z705⟩,⟨Z1755,(R Z5183 u84 84),Z1755,Z1755⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5652,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3501,(R Z6841 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7358 u28 28),(R u65 Z68 65)⟩,⟨(R u52 Z983 52),(R Z4913 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1986 7),Z5293,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2738,Z5832,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),Z4111,Z7843,(R u7 Z337 7)⟩,⟨Z1194,Z5020,Z1194,Z1194⟩,⟨Z2194,(R Z5387 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z6106,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4287 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5093 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2344 u125 125),Z5603,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,(R Z6586 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4579,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u100 Z1845 100),(R Z5201 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2518 57),Z5753,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6894,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3827,(R Z7568 u28 28),(R (R Z163 u12 12) u36 36)⟩,⟨(R u93 Z1067 93),Z4932,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2056 u36 36),Z5311,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2803 126),Z5852,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4158 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),Z5038,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2236,(R Z5403 u90 90),Z2236,Z2236⟩,⟨(R u121 Z2963 121),(R Z6194 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4330,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1672 1),(R Z5126 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z5620,Z2402,Z2402⟩,⟨Z3357,Z6698,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),Z4618,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5219,Z1871,Z1871⟩,⟨(R (R Z2585 u54 54) u58 58),Z5773,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z6931,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7026,(R u65 Z19 65)⟩,⟨Z887,Z4667,Z887,Z887⟩,⟨Z1937,Z5264,Z1937,Z1937⟩,⟨Z2656,Z5795,Z2656,Z2656⟩⟩,⟨⟨Z291,Z3883,Z7627,Z291⟩,⟨Z1118,Z4958,Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z5347 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2855,Z5974,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z467 76),Z4222,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z5058 u84 84),Z1358,Z1358⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5441,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u121 Z3055 121),Z6418,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4446,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1739 100),(R Z5169 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2439,Z5640,Z2439,Z2439⟩,⟨Z3427,Z6807,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R Z7218 u95 95),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4711,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,Z5280,Z1965,Z1965⟩,⟨(R u52 Z2677 52),Z5814,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4071,(R Z7754 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5006,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z5375 u90 90),Z2164,Z2164⟩,⟨Z2888,Z6050,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z523 76),(R Z4262 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1427,(R (R Z5079 u84 84) u90 90),Z1427,Z1427⟩,⟨(R (R Z2319 u46 46) u61 61),Z5496,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6514,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4546,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5187 u84 84),Z1763,Z1763⟩,⟨Z2485,Z5714,Z2485,Z2485⟩,⟨Z3517,Z6865,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3800,(R Z7491 u28 28),Z87⟩,⟨(R Z1044 u29 29),(R Z4918 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z5297,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5836,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4119,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,Z5024,Z1200,Z1200⟩,⟨Z2204,(R Z5391 u90 90),Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z6126,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4295 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1560,(R Z5098 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5608,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3324,Z6618,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4590,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u100 Z1851 100),(R Z5205 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2538 121),Z5757,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,Z6898,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3835,Z7584,(R u100 (R u76 Z182 76) 100)⟩,⟨(R u30 Z1078 30),Z4936,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2070,(R Z5317 u90 90),Z2070,Z2070⟩,⟨(R u126 Z2812 126),Z5858,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4166 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),Z5042,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2240,(R Z5407 u90 90),Z2240,Z2240⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6254 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,Z4342,Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5150 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z5624,Z2407,Z2407⟩,⟨Z3375,Z6718,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),Z4630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5237,Z1893,Z1893⟩,⟨(R Z2607 u116 116),Z5778,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,Z6955,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,Z6978,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4642,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5242,Z1905,Z1905⟩,⟨Z2613,Z5783,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4943 u90 90),Z1088,Z1088⟩,⟨(R u100 Z2075 100),(R Z5322 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2825,Z5864,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5047,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2248,(R Z5412 u90 90),Z2248,Z2248⟩,⟨(R u57 Z3022 57),(R Z6362 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,Z4362,Z632,Z632⟩,⟨(R u65 Z1704 65),(R Z5156 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2415,Z5629,Z2415,Z2415⟩,⟨Z3386,Z6737,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7084,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z4682,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,Z5269,Z1951,Z1951⟩,⟨(R Z2661 u116 116),Z5800,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z7691 u28 28),(R Z296 u69 69)⟩,⟨(R Z1127 u94 94),Z4981,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),(R Z5363 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,Z5998,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z481 76),Z4231,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1366 u28 28),(R Z5065 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2282 100),Z5471,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z3060 121),Z6446,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4458,Z683,Z683⟩,⟨Z1746,(R Z5175 u84 84),Z1746,Z1746⟩,⟨(R Z2449 u103 103),Z5645,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3445,Z6815,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7243,(R u1 Z45 1)⟩,⟨Z971,Z4730,Z971,Z971⟩,⟨Z1972,Z5286,Z1972,Z1972⟩,⟨(R u52 (R Z2690 u36 36) 52),Z5823,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4094,(R Z7778 u95 95),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5012,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5380 u90 90),Z2180,Z2180⟩,⟨Z2914,Z6070,Z2914,Z2914⟩⟩,⟨⟨Z532,(R Z4275 u90 90),Z532,Z532⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5084 u84 84) u90 90),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2326,Z5506,Z2326,Z2326⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6538 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4563,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1790 u36 36),(R Z5192 u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u80 Z2498 80),Z5731,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3528,Z6887,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,(R Z7502 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z4924,Z1053,Z1053⟩,⟨Z2032,Z5302,Z2032,Z2032⟩,⟨Z2761,Z5842,Z2761,Z2761⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4131 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1210,Z5030,Z1210,Z1210⟩,⟨Z2220,(R Z5396 u90 90),Z2220,Z2220⟩,⟨(R u121 Z2952 121),Z6146,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4305 u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1579 u29 29),(R Z5119 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2388 126),Z5613,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3337,Z6650,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4603,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u100 Z1862 100),Z5212,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2548 121),Z5766,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z6920,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z6995 u28 28),(R u1 Z12 1)⟩,⟨Z859,Z4650,Z859,Z859⟩,⟨(R (R Z1921 u69 69) u103 103),Z5246,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u52 Z2623 52),Z5787,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z269,Z3864,(R Z7596 u28 28),Z269⟩,⟨Z1103,(R Z4947 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5326 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2836,Z5869,Z2836,Z2836⟩⟩,⟨⟨Z436,(R Z4190 u90 90),Z436,Z436⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5051,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5416 u90 90),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u57 Z3032 57),Z6378,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4431,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1720,(R Z5160 u84 84),Z1720,Z1720⟩,⟨Z2426,Z5633,Z2426,Z2426⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z7155,(R u65 Z33 65)⟩,⟨Z926,Z4694,Z926,Z926⟩,⟨Z1955,Z5273,Z1955,Z1955⟩,⟨Z2665,Z5805,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),Z4054,Z7714,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4985,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z5368 u90 90),Z2140,Z2140⟩,⟨(R Z2874 u103 103),Z6014,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z509,Z4239,Z509,Z509⟩,⟨(R Z1388 u95 95),(R Z5070 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5479,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6474,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z693 80),Z4466,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1752 100),(R Z5180 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2454,Z5649,Z2454,Z2454⟩,⟨Z3495,Z6832,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7287,(R u65 Z65 65)⟩,⟨(R u52 Z977 52),(R Z4908 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1976,Z5290,Z1976,Z1976⟩,⟨Z2731,Z5829,Z2731,Z2731⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4102,Z7804,(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1182,Z5017,Z1182,Z1182⟩,⟨Z2187,(R Z5384 u90 90),Z2187,Z2187⟩,⟨(R Z2928 u128 128),Z6086,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4282 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5089 u84 84),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2336,Z5600,Z2336,Z2336⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z6554 u28 28),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4571,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u100 Z1799 100),(R Z5198 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2512 57),Z5745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R Z7527 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1060 93),Z4929,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2052 u36 36),Z5308,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2769 u125 125),Z5847,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4151 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1223,Z5034,Z1223,Z1223⟩,⟨Z2230,(R Z5400 u90 90),Z2230,Z2230⟩,⟨(R u121 Z2957 121),Z6178,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4310 u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1659,(R Z5123 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z5617,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3352,Z6670,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z808 80),Z4611,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5216,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2560,Z5770,Z2560,Z2560⟩,⟨Z3641,Z6927,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,Z7012,(R u1 Z16 1)⟩,⟨Z877,Z4659,Z877,Z877⟩,⟨Z1925,Z5261,Z1925,Z1925⟩,⟨Z2651,Z5791,Z2651,Z2651⟩⟩,⟨⟨Z288,Z3880,(R Z7604 u95 95),Z288⟩,⟨Z1112,(R Z4951 u90 90),Z1112,Z1112⟩,⟨(R u57 Z2099 57),(R Z5344 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2850,Z5954,Z2850,Z2850⟩⟩,⟨⟨Z460,Z4211,Z460,Z460⟩,⟨Z1341,Z5055,Z1341,Z1341⟩,⟨Z2271,Z5438,Z2271,Z2271⟩,⟨(R u121 Z3046 121),Z6398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,Z4439,Z657,Z657⟩,⟨(R Z1734 u36 36),(R Z5165 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2433,Z5637,Z2433,Z2433⟩,⟨Z3422,Z6802,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7212,(R u1 Z37 1)⟩,⟨Z943,Z4703,Z943,Z943⟩,⟨Z1960,Z5277,Z1960,Z1960⟩,⟨(R u52 Z2671 52),Z5810,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4062,(R Z7744 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5372 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2878,Z6034,Z2878,Z2878⟩⟩,⟨⟨Z519,Z4249,Z519,Z519⟩,⟨(R Z1392 u95 95),(R (R Z5075 u84 84) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2310,Z5488,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z6502,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4535,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z5184 u84 84),Z1756,Z1756⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5708,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3503,(R Z6842 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,Z7373,(R u65 Z69 65)⟩,⟨(R u52 Z986 52),(R Z4914 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1987 7),Z5294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5833,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,Z7850,(R u7 Z338 7)⟩,⟨Z1195,Z5021,Z1195,Z1195⟩,⟨Z2196,(R Z5388 u90 90),Z2196,Z2196⟩,⟨(R u57 Z2940 57),Z6114,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4290 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5095 u84 84),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2345 u125 125),Z5605,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,Z6602,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4582,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u100 Z1846 100),(R Z5202 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2524 57),Z5754,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,Z6895,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z7578 u28 28),(R Z164 u36 36)⟩,⟨(R Z1072 u69 69),Z4933,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2067 100),Z5312,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2806 126),Z5854,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4159 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),Z5039,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2237,(R Z5404 u90 90),Z2237,Z2237⟩,⟨(R (R u121 Z2964 121) u125 125),Z6202,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z596 76),Z4334,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1675 1),(R Z5139 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2404,Z5621,Z2404,Z2404⟩,⟨Z3359,Z6706,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),Z4619,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5220,Z1879,Z1879⟩,⟨Z2592,Z5774,Z2592,Z2592⟩,⟨Z3647,Z6946,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7031,(R u65 Z21 65)⟩,⟨Z897,Z4670,Z897,Z897⟩,⟨(R (R Z1945 u46 46) u54 54),Z5265,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2657,Z5796,Z2657,Z2657⟩⟩,⟨⟨Z292,Z3884,Z7629,Z292⟩,⟨Z1121,Z4960,Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R Z5348 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2856,Z5978,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z470 76),Z4223,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1362 u28 28),(R Z5060 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2278 76),Z5456,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z3056 121),Z6422,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4447,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u100 Z1740 100),(R Z5170 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2440,Z5641,Z2440,Z2440⟩,⟨Z3428,(R Z6808 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7220,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z4715,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z5281,Z1966,Z1966⟩,⟨(R u52 Z2679 52),Z5815,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4079,(R Z7755 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5007,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,(R Z5376 u90 90),Z2167,Z2167⟩,⟨(R u52 Z2897 52),Z6054,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4263 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1430 76),(R (R Z5080 u84 84) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5501,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3211,Z6518,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),Z4551,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5188 u84 84),Z1765,Z1765⟩,⟨(R u80 Z2487 80),Z5715,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3519,Z6866,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3801,Z7494,Z88⟩,⟨Z1046,(R Z4919 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5298,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2745 u61 61),Z5837,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4123 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1201,Z5025,Z1201,Z1201⟩,⟨Z2207,(R Z5392 u90 90),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z6130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4298 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1571,(R Z5100 u84 84),Z1571,Z1571⟩,⟨(R u126 Z2380 126),Z5609,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,Z6626,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4594,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u100 Z1853 100),(R Z5206 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2541 121),Z5758,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6900,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3837,Z7585,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1079,(R Z4937 u90 90),Z1079,Z1079⟩,⟨Z2071,(R Z5318 u90 90),Z2071,Z2071⟩,⟨(R u126 Z2813 126),Z5860,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4167 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5043,Z1235,Z1235⟩,⟨Z2241,(R Z5408 u90 90),Z2241,Z2241⟩,⟨Z3018,Z6262,Z3018,Z3018⟩⟩,⟨⟨(R Z625 u29 29),Z4343,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1695 65),(R Z5151 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z5625,Z2408,Z2408⟩,⟨Z3380,Z6720,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),Z4631,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5238,Z1894,Z1894⟩,⟨(R Z2608 u116 116),Z5779,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z6960,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R Z6982 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4643,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5243,Z1914,Z1914⟩,⟨(R u52 Z2616 52),Z5784,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z247,Z3860,(R Z7592 u28 28),Z247⟩,⟨(R u30 Z1090 30),(R Z4944 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2080 u103 103),(R Z5323 u90 90),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2826,Z5866,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),(R Z4186 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,(R Z5413 u90 90),Z2254,Z2254⟩,⟨(R u57 Z3029 57),(R Z6366 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4366,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1706,(R Z5157 u84 84),Z1706,Z1706⟩,⟨Z2417,Z5630,Z2417,Z2417⟩,⟨Z3388,Z6750,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z7096,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4683,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1952,Z5270,Z1952,Z1952⟩,⟨(R Z2662 u116 116),Z5801,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3967,(R Z7692 u28 28),(R Z297 u69 69)⟩,⟨(R Z1128 u94 94),Z4982,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5364 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2866,Z6002,Z2866,Z2866⟩⟩,⟨⟨Z484,Z4234,Z484,Z484⟩,⟨Z1369,(R Z5066 u84 84),Z1369,Z1369⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5475,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3069,Z6450,Z3069,Z3069⟩⟩,⟨⟨Z687,Z4459,Z687,Z687⟩,⟨(R u100 Z1749 100),(R Z5176 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2451 u103 103),Z5646,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7244,(R u65 Z62 65)⟩,⟨Z973,(R Z4904 u84 84),Z973,Z973⟩,⟨Z1973,Z5287,Z1973,Z1973⟩,⟨(R u52 (R Z2691 u36 36) 52),Z5825,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4095,(R Z7779 u95 95),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5013,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,(R Z5381 u90 90),Z2183,Z2183⟩,⟨Z2920,Z6074,Z2920,Z2920⟩⟩,⟨⟨Z535,(R Z4278 u90 90),Z535,Z535⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5085 u84 84) u90 90),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2330,Z5508,Z2330,Z2330⟩,⟨Z3254,(R Z6542 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z742 71),Z4566,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R Z5193 u90 90),Z1791,Z1791⟩,⟨(R Z2501 u128 128),Z5736,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3534,Z6888,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,Z7506,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1054 93),Z4926,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2033,Z5304,Z2033,Z2033⟩,⟨Z2764,Z5844,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),(R Z4138 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5031,Z1212,Z1212⟩,⟨Z2222,(R Z5397 u90 90),Z2222,Z2222⟩,⟨(R u121 Z2953 121),Z6150,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4306 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R Z5120 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z5614,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3339,Z6654,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4606,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5213,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2550 121),Z5767,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z6921,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,(R Z6996 u28 28),(R u1 Z13 1)⟩,⟨Z864,Z4651,Z864,Z864⟩,⟨(R Z1922 u69 69),Z5258,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2629,Z5788,Z2629,Z2629⟩⟩,⟨⟨Z270,Z3866,(R Z7598 u95 95),Z270⟩,⟨Z1105,(R Z4948 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R Z5341 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2839,Z5870,Z2839,Z2839⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z440,Z440⟩,⟨Z1296,Z5052,Z1296,Z1296⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5417 u90 90),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u57 Z3033 57),Z6382,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4434,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R Z5162 u84 84),Z1729,Z1729⟩,⟨Z2428,Z5634,Z2428,Z2428⟩,⟨Z3415,Z6793,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3735,Z7167,(R (R u65 Z34 65) u69 69)⟩,⟨Z938,Z4695,Z938,Z938⟩,⟨Z1956,Z5274,Z1956,Z1956⟩,⟨(R u52 Z2667 52),Z5806,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4055,(R (R Z7737 u28 28) u95 95),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z4986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z5369 u90 90),Z2145,Z2145⟩,⟨(R Z2875 u103 103),Z6018,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R Z514 u12 12),Z4243,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1389 u95 95),(R Z5071 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u76 Z2287 76),Z5480,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6478,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z696,Z4467,Z696,Z696⟩,⟨(R u100 Z1753 100),(R Z5181 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2459,Z5650,Z2459,Z2459⟩,⟨Z3498,Z6835,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7322 u28 28),(R u65 Z66 65)⟩,⟨(R u52 Z980 52),(R Z4911 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1981 7),Z5291,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2732,Z5830,Z2732,Z2732⟩⟩,⟨⟨Z334,Z4103,Z7827,Z334⟩,⟨Z1183,Z5018,Z1183,Z1183⟩,⟨Z2188,(R Z5385 u90 90),Z2188,Z2188⟩,⟨(R (R Z2929 u116 116) u128 128),Z6090,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4283 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5091 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2339,Z5601,Z2339,Z2339⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z6558 u28 28),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u80 Z787 80),Z4575,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1805,(R Z5199 u90 90),Z1805,Z1805⟩,⟨(R u57 Z2515 57),Z5750,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3551,(R Z6892 u95 95),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3824,(R Z7530 u28 28),Z141⟩,⟨Z1062,Z4930,Z1062,Z1062⟩,⟨(R Z2053 u36 36),Z5309,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2770 u125 125),Z5848,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4154 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z5036,Z1224,Z1224⟩,⟨Z2232,(R Z5401 u90 90),Z2232,Z2232⟩,⟨(R u121 Z2961 121),Z6182,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4311 u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5124 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,Z5618,Z2396,Z2396⟩,⟨Z3353,Z6686,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4614,Z811,Z811⟩,⟨(R (R u100 Z1869 100) u116 116),Z5217,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u52 Z2563 52),Z5771,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3642,Z6928,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,Z7023,(R u1 Z17 1)⟩,⟨Z879,Z4662,Z879,Z879⟩,⟨Z1928,Z5262,Z1928,Z1928⟩,⟨Z2652,Z5793,Z2652,Z2652⟩⟩,⟨⟨Z289,Z3881,Z7614,Z289⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5345 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2852,Z5958,Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),Z4214,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1352,Z5056,Z1352,Z1352⟩,⟨(R u76 Z2272 76),Z5439,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3047 121),Z6406,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4442,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1735 u36 36),(R Z5166 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2434,Z5638,Z2434,Z2434⟩,⟨Z3424,Z6803,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z7216,(R u1 Z38 1)⟩,⟨Z958,Z4706,Z958,Z958⟩,⟨Z1962,Z5278,Z1962,Z1962⟩,⟨(R u52 Z2673 52),Z5811,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z310 7),Z4063,(R Z7751 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z4990,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5373 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u52 Z2884 52),Z6038,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z520 76),Z4251,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1393 u95 95),(R (R Z5077 u84 84) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5492,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z6506,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4539,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R Z5185 u84 84),Z1757,Z1757⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5710,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3505,(R Z6844 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z7392,(R u65 Z70 65)⟩,⟨(R u52 Z989 52),(R Z4915 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1990 7),Z5295,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5834,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z5022,Z1197,Z1197⟩,⟨Z2198,(R Z5389 u90 90),Z2198,Z2198⟩,⟨(R u57 Z2941 57),Z6118,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4291 u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5096 u84 84),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2346 u125 125),Z5606,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,Z6610,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z794 80),Z4586,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1848 100),(R Z5203 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2525 57),Z5755,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3575,Z6896,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3830,(R Z7579 u95 95),(R (R Z165 u12 12) u36 36)⟩,⟨Z1076,Z4934,Z1076,Z1076⟩,⟨(R u100 Z2068 100),(R Z5314 u90 90),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2807 126),Z5855,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4162 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1231 u84 84),Z5040,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2238,(R Z5405 u90 90),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6218,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4335,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5146 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2405,Z5622,Z2405,Z2405⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),Z4623,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,Z5221,Z1885,Z1885⟩,⟨Z2596,Z5776,Z2596,Z2596⟩,⟨Z3649,(R Z6949 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7050,(R u65 Z22 65)⟩,⟨Z909,Z4671,Z909,Z909⟩,⟨(R (R Z1948 u46 46) u54 54),Z5266,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2658,Z5797,Z2658,Z2658⟩⟩,⟨⟨Z293,Z3885,(R Z7649 u28 28),Z293⟩,⟨(R Z1123 u94 94),Z4963,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5349 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2858,Z5986,Z2858,Z2858⟩⟩,⟨⟨Z473,Z4226,Z473,Z473⟩,⟨(R Z1363 u28 28),(R Z5062 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2279 100),Z5462,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3057 121),Z6430,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u80 Z679 80),Z4450,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1741 100),(R Z5171 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2443,Z5642,Z2443,Z2443⟩,⟨Z3430,(R Z6809 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7223,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z4719,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5282,Z1968,Z1968⟩,⟨(R u52 Z2681 52),Z5816,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R Z7759 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5008,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R Z5377 u90 90),Z2171,Z2171⟩,⟨(R (R Z2902 u54 54) u64 64),Z6058,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4270 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1439 76),(R (R Z5081 u84 84) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2321 u61 61),Z5502,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3231,Z6522,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),Z4554,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u36 36),(R Z5189 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u80 Z2489 80),Z5718,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3521,Z6878,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7497,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),(R Z4920 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1996 7),Z5299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2748,Z5838,Z2748,Z2748⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4126 u84 84) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1203,Z5026,Z1203,Z1203⟩,⟨Z2210,(R Z5393 u90 90),Z2210,Z2210⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6134 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4299 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1574 u29 29),(R Z5116 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2382 126),Z5610,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z6634,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z798 80),Z4595,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1855 100),(R Z5207 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2542 121),Z5759,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z6901,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R (R Z7588 u28 28) u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),(R Z4939 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2072,(R Z5319 u90 90),Z2072,Z2072⟩,⟨(R u126 Z2815 126),Z5861,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5044,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z5409 u90 90),Z2242,Z2242⟩,⟨(R u57 Z3019 57),Z6278,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z628 93),Z4350,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1698 65),(R Z5152 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2411,Z5626,Z2411,Z2411⟩,⟨Z3382,Z6726,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),Z4635,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5239,Z1897,Z1897⟩,⟨(R Z2610 u116 116),Z5780,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,(R Z6961 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41445 ok41445)
