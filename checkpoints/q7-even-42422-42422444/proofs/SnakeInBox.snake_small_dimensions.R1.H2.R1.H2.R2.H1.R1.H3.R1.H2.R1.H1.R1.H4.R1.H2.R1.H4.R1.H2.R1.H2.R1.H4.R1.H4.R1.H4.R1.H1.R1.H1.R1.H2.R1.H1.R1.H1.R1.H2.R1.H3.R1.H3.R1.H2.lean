import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 972888582535184458) (lf 57349)) (node (lf 88858040197222780681601030) (lf 102265050841116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 8265060184905422045248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 909801896888844296) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1116994970222805032) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 1080976068271833164) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090831) (lf 972878683977744396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 8633941012189639344172) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 8855491115348650704982) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130777) (lf 972859988789952534) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888187405) (lf 1008923970718318603) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 1080963973643927606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843421) (lf 7453115184498247565320) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 999903577189629984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335429) (lf 3244383) (lf 891820483728162884) (lf 1335429)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 117660629778496) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16644964552) (lf 666609716033650700) (lf 16644964552) (lf 16644964552))) (node (node (lf 112710479126669) (lf 918820094950866972) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416572945) (lf 112156897542184) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 1080976068271964236) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 828744804740546580) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85771907383428) (lf 105559827677195) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 963864884029325356) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061472918) (lf 9150666047623862812768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020074998952721350716) (lf 999900282413105174) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302559) (lf 131950724382820) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 7010438362724686807048) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 9150548916650155622428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094859710474) (lf 918844280784126024) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1062978719843958954) (lf 7231817308207136849932) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 102258474024971) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 123152013983784) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901283135817486237712) (lf 1080981565829988436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 891794094777696276) (lf 679987) (lf 679987))) (node (node (lf 2214780949) (lf 109960223293512) (lf 2214780949) (lf 2214780949)) (node (lf 104466155454634) (lf 1116987273641754668) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 136355146301546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 855768595756744730) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 16643981323) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 999873890375434248) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391803) (lf 7969849217236121141290) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 11879686285) (lf 864785690750451752) (lf 11879686285) (lf 11879686285)) (node (lf 59928820162629) (lf 9150593976835685220424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177933) (lf 828755799320117260) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 12416606357) (lf 16643981352) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 1117019159478976596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 7969849205141493235732) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404098780955983101962) (lf 13691314252) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576148527) (lf 7527136373262611120182) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967005387) (lf 101166881873968) (lf 14967005387) (lf 14967005387)) (node (lf 3211535) (lf 101166210138144) (lf 3211535) (lf 3211535))) (node (node (lf 1859747) (lf 8633850931400998748188) (lf 1859747) (lf 1859747)) (node (lf 112163609419908) (lf 123157785346106) (lf 112163609419908) (lf 112163609419908)) (node (lf 1053968771877191842) (lf 891813890416492552) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3227973) (lf 891817192172601406) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548869) (lf 3260753) (lf 130854232637520) (lf 548869)) (node (lf 88859811120685952352403462) (lf 864776897073512476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 112163071557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 8781650052977196253192) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1008911876090232872) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 963882477154910284) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796814) (lf 7453376395475658784780) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403111059) (lf 12214255627) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 900814489111822380) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 136353804124246) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 7969741119849947774998) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280076) (lf 14362001419) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702560) (lf 117659958689846) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304989) (lf 6493920521460625080328) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 108857020432416) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3408225) (lf 972886377069412422) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8855355975473992138780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 123158187999296) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 5682272791614206427148) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112711552835717) (lf 1008892087766876188) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494582086001678942224) (lf 117653516222504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071978770998051014) (lf 8855473095452583051340) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177905) (lf 675621313334919188) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 12886007872) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399003) (lf 1080958476085788716) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 15435874404) (lf 66526426882133) (lf 66526426882133)) (node (lf 17181802716) (lf 7453367393773962166294) (lf 17181802716) (lf 17181802716))) (node (node (lf 6375612447) (lf 1138788) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 864793388674187322) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 7969669054559328321544) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 972878685722574886) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 8634085118581622439964) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 112163608428616) (lf 13758980291) (lf 13758980291)) (node (lf 7315742821) (lf 747674506507845644) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 112155286634503) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 1035951066443415636) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 5972959255) (lf 1080973870792310856) (lf 5972959255) (lf 5972959255)) (node (lf 4362575931) (lf 9150638997438796218412) (lf 4362575931) (lf 4362575931)) (node (lf 123709622509769) (lf 666609718919331852) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7010528444612839030810) (lf 3514795) (lf 3514795))) (node (node (lf 6509830173) (lf 918820090991149084) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 1035930175722389562) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589652184) (lf 7010510420318724866056) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162431) (lf 891813893100847152) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1053936877918584872) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 13422592072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 8191120057635816423436) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 11543085067) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 15704342612) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 7969885233938512265236) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671595675) (lf 117657073008724) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 105565330604086) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556353738) (lf 972874284790382640) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326223) (lf 1071950177184858144) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 126456320278586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603345246266892356) (lf 1071957875511640072) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3260743) (lf 999903583229689918) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7969876249829001691198) (lf 548875)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 1035933474257272896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081639) (lf 6124985642184786214924) (lf 16712081639) (lf 16712081639))) (node (node (lf 42334217805837) (lf 109960223064075) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 918844280247222312) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 1008918473428697164) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 8191264172823892541452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161240211) (lf 1080966172666970123) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 7896125292435443646508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 15033204832) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 828759098526138390) (lf 1007675) (lf 1007675))) (node (node (lf 121506572230805) (lf 1053965465221332999) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744825) (lf 8855446061760190873654) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393488019486) (lf 7305577260705321746440) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211559) (lf 118753162035232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3539297) (lf 999917870841004112) (lf 1597579)) (node (lf 129204227498147) (lf 85768618541084) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564270277) (lf 1116998268758032448) (lf 14564270277) (lf 14564270277)) (node (lf 130307900137643) (lf 7231799293808627335180) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7527046280383705464964) (lf 1053928084040663068) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 128649974677544) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 128656551526476) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007735) (lf 6272586620770541846548) (lf 1007735) (lf 1007735))) (node (node (lf 100615985488019) (lf 918844284475113544) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124558541550665770) (lf 963864884968865836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401673) (lf 1117024657037197412) (lf 5973401673) (lf 5973401673)) (node (lf 17248952545) (lf 7969885235038023893014) (lf 17248952545) (lf 17248952545))) (node (node (lf 4228112407) (lf 1080992562758418538) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 105565599039546) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 792708304429383688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 7969876236634862157862) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1080949679992897564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246211) (lf 1053952271081701448) (lf 15772246211) (lf 15772246211)) (node (lf 7584194637) (lf 855760899175350284) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 9060515880) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 131948912345128) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 15033172052) (lf 14430134419) (lf 14430134419)) (node (lf 135255098540210) (lf 828755799856988180) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972860937) (lf 963882479503720524) (lf 5972860937) (lf 5972860937)) (node (lf 4362575901) (lf 136350985551916) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570696) (lf 792714906532446228) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227913) (lf 909828290133966874) (lf 3227913) (lf 3227913))) (node (node (lf 6510092321) (lf 1053928081825529884) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 12482936890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778806339) (lf 8191102041038283653128) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 1071957878195994672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 100061195714600) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 9150666034429723279432) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856897071) (lf 7305703363693911605260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 8633913990591875072044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1008923970986836054) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577650871) (lf 693636808134836246) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579283) (lf 126452897726548) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 918834385179476022) (lf 106115691372703) (lf 106115691372703)) (node (lf 122059885199514) (lf 107760394567748) (lf 122059885199514) (lf 122059885199514)) (node (lf 3424537) (lf 107764488110112) (lf 3424537) (lf 3424537))) (node (node (lf 11544051844) (lf 8486322014807327686684) (lf 11544051844) (lf 11544051844)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 7969849198544423469064) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457353) (lf 107764488208452) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 972881979022901310) (lf 77978150488493595035746308)) (node (lf 162730942472230) (lf 900805694092541980) (lf 162730942472230) (lf 162730942472230)) (node (lf 48933703852101) (lf 12885590080) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644964582) (lf 7010429357724455305228) (lf 16644964582) (lf 16644964582))) (node (node (lf 81000834017453136398098442) (lf 819740903148535836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 109957874253864) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 9150593979034708475980) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171728) (lf 8781650055176219508748) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5704491029) (lf 900825487650652224) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 8633995055385167888428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 126458870415456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958557) (lf 882806692101259286) (lf 958557) (lf 958557))) (node (node (lf 120956816408724) (lf 126452897726564) (lf 120956816408724) (lf 120956816408724)) (node (lf 1153027620231119024) (lf 12214632502) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321431) (lf 675614713043927048) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022243) (lf 1116978477548601372) (lf 129205167022243) (lf 129205167022243)) (node (lf 972888033719779464) (lf 128655746220096) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 129207851638955) (lf 6125012663782550487052) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 10470088732) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 1008923970718318632) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 1008923970718318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007715) (lf 792714901499150356) (lf 1007715) (lf 1007715))) (node (node (lf 963857191810515078) (lf 963880277192015879) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276715) (lf 9150593961442522431532) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 131956831289446) (lf 6510288981) (lf 6510288981)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 16107044875) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 918836585276473402) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 891787497707929608) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408183) (lf 828759099868315690) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 128653330300956) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162635) (lf 8634040106774604464200) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 7453232280287582666764) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581133446) (lf 1105960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1117021358502264872) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 136347495727188) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 101165002522644) (lf 2023543) (lf 2023543))) (node (node (lf 1261056276323024904) (lf 1053954470104891403) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356244527) (lf 837769592960401462) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117015867454570696) (lf 12349038624) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260685) (lf 891797393983979546) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 7527046286976412385308) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 8486511182484352008250) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007363) (lf 7010555456314998652936) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 7969849220534656024624) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 102260219002920) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 1008918473160163404) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666798638) (lf 855785093665898508) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1543675923) (lf 963870384875814966) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1080981565830103126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161204) (lf 101165136347158) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1286173) (lf 1106004) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 112162400469046) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510321693) (lf 630578716770140168) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 122058139484192) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 8264979100320919928860) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 900825485301841984) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007367) (lf 882780299124572168) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 972886383511928902) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 1071967774337515594) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7527136358968959959068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 918839883811356736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 972852292208951304) (lf 16577781959) (lf 16577781959))) (node (node (lf 352267) (lf 3441021) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 12482723880) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 1117004865827668044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 7453340366678639755276) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 1080963975187660854) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 128657222615126) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130745) (lf 999881586956828694) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129505521677) (lf 1035945571099918422) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 1116992771199762486) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 630578719991365640) (lf 1810637) (lf 1810637)) (node (lf 3391773) (lf 891820483057057824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597573) (lf 3277151) (lf 7969885260326791331908) (lf 1597573)) (node (lf 58827831877675) (lf 918820092602056732) (lf 58827831877675) (lf 58827831877675)) (node (lf 12101460473106039078920) (lf 1008911876358930496) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925227) (lf 7969660049559096819724) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 918820095219302428) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446953) (lf 1053954470104891432) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972615) (lf 1117004865827799116) (lf 14966972615) (lf 14966972615)) (node (lf 17248952559) (lf 7010438369321756573716) (lf 17248952559) (lf 17248952559))) (node (node (lf 1237015) (lf 105562445217856) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1008900880974118956) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 131956428636256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105581) (lf 1071957876451164182) (lf 2105581) (lf 2105581))) (node (node (lf 2214846491) (lf 819207) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 136351656640566) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 7231799291609604079624) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 891813892429758502) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 117658213859356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328513094792527882) (lf 8265060189303468556360) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071985919098699946) (lf 7453178237092054122508) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 102263909990440) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 1035951066443415592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298454544) (lf 1117010363385823316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 81369229426708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675913) (lf 109960491728968) (lf 1543675913) (lf 1543675913)) (node (lf 104466155454618) (lf 11543543852) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288969) (lf 136355548954736) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 84667764310042) (lf 3350935) (lf 3350935))) (node (node (lf 4362346527) (lf 16644137080) (lf 4362346527) (lf 4362346527)) (node (lf 55531042021443) (lf 963872580610719802) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564942040) (lf 1071931485487104008) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440955) (lf 7969903260431649685546) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 15906250925) (lf 94563637493800) (lf 15906250925) (lf 15906250925)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 7010528436916257636364) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 1080958476085460999) (lf 2214731785) (lf 2214731785)) (node (lf 1466517) (lf 6863008545114027376684) (lf 1466517) (lf 1466517)) (node (lf 102762974708232082422267924) (lf 15435874388) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798647) (lf 7305793440084505690132) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404224882845061103626) (lf 13690830859) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 864791189650931766) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967005339) (lf 101166881923120) (lf 14967005339) (lf 14967005339)) (node (lf 3244303) (lf 972868784883023904) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 8855211860285916020764) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1053944574500438074) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 101164197216264) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162439) (lf 909831590682116158) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 1071975470918910040) (lf 548871)) (node (lf 100617059360931) (lf 8486367050803601473564) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 963875879145603136) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 5534689831825006821388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 105559827677224) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 8634040108973627719756) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796782) (lf 8191246158425383026700) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 12214951990) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8265042159511796252716) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 1035951066443448416) (lf 135804250415255) (lf 135804250415255)) (node (lf 16711884985) (lf 8191102048734865047574) (lf 16711884985) (lf 16711884985))) (node (node (lf 85837127663780156267462668) (lf 123154362826848) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047604256) (lf 1008906378800791606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832738461) (lf 828743704423596040) (lf 14832738461) (lf 14832738461)) (node (lf 3178785) (lf 972886377069330464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3440993) (lf 999907975236288582) (lf 1597575)) (node (lf 102816082665643) (lf 112160655638556) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 1035933474257403968) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261609002) (lf 675616912067182604) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552966797) (lf 85770967482396) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494649641645491191824) (lf 123151745450024) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843434573) (lf 126457528238156) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248952497) (lf 7969669061156398088212) (lf 17248952497) (lf 17248952497))) (node (node (lf 5838725143) (lf 12885426187) (lf 5838725143) (lf 5838725143)) (node (lf 33539064422427) (lf 1116987273641623596) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973401685) (lf 1080992560946430052) (lf 5973401685) (lf 5973401685)) (node (lf 17249018097) (lf 882787995705966614) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080595991) (lf 1080990363466727526) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 864793389747929146) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 8191029983444245594120) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440941) (lf 999900283486847014) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 9150593952646429409308) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206375243971) (lf 963880277192114248) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 765688905285763084) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 9060384808) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 15033172008) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1053965465221333076) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 7010510426915794632724) (lf 1859795) (lf 1859795))) (node (node (lf 5972877321) (lf 13422878792) (lf 5972877321) (lf 5972877321)) (node (lf 4094124077) (lf 128654404042796) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930391) (lf 747674512212148236) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 765696604417376282) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 85767544438812) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1053944574500307002) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 7453232278088559411208) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 101166881570864) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1116987273641295912) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947084) (lf 126457259802696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929895) (lf 828759097855049740) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 11543863340) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1117024657037197396) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 909808493958610964) (lf 16712130743) (lf 16712130743))) (node (node (lf 102814874558611) (lf 123154362794068) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 900819986669961270) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060556353690) (lf 104465953628222) (lf 122060556353690) (lf 122060556353690)) (node (lf 3227927) (lf 101166881308704) (lf 3227927) (lf 3227927))) (node (node (lf 15235113123) (lf 819740899725983772) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 128655343566906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 7231979435594699227144) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 1071961177267748926) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7969885257028256448574) (lf 286739)) (node (lf 1035927981061849222) (lf 7527172387765978988572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 1053947873035190336) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175128777) (lf 6272559594774731063308) (lf 16175128777) (lf 16175128777))) (node (node (lf 80999653353768227677749252) (lf 1105931) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 109956800512040) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 8781559983183671934988) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8634112177562782056544) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007725) (lf 7010555464011580047382) (lf 1007725) (lf 1007725))) (node (node (lf 121506572230797) (lf 1053965465221333003) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 1576312652513787934) (lf 666607517010395144) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3227943) (lf 130849266335776) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1071975465952673872) (lf 1335443)) (node (lf 129205167038635) (lf 1035913683047972892) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502109321) (lf 12885721152) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411962059) (lf 7453160222693544607756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 1080949681536499740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 131948912214056) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 9150666036628746534988) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 7010456383720266088468) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 109960223162440) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 16107044964) (lf 8120901719) (lf 8120901719)) (node (lf 17248952513) (lf 909809593470238742) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375596055) (lf 15704342539) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 109963645616186) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 101164196823048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 7969885243834116915238) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3260783) (lf 1220741) (lf 1220741)) (node (lf 11068532865973856059404) (lf 10469802012) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8634004080183119200394) (lf 1117002666804412488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194605) (lf 909804095509102604) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 819240) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 126450683117652) (lf 1728707) (lf 1728707)) (node (lf 991349) (lf 828759098391920660) (lf 991349) (lf 991349))) (node (node (lf 5972959241) (lf 1008918476045942860) (lf 5972959241) (lf 5972959241)) (node (lf 4094009373) (lf 7084387493895012302902) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 792716006044074006) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178765) (lf 101165405175834) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 1116978477548240924) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342723) (lf 9150548933142830039098) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806307) (lf 8781397851398063046664) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 7231979457584931782704) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3473785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1008906378532012072) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 131954818023496) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 918834388870463542) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 9150422824656682041388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 9150593984532266614870) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117028512710705334) (lf 828747003898052630) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12550660251) (lf 128649974677515) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 8265060179407863906358) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 972885279906660420) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 108863999754272) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 900825484228100160) (lf 113812943986883) (lf 113812943986883)) (node (lf 13208400242012121219110) (lf 8191210127429340741640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 1071964475802632260) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 999903577189777470) (lf 1106053)) (node (lf 162730472685576) (lf 9150485866255372320796) (lf 162730472685576) (lf 162730472685576)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108011720) (lf 7231790286609372577804) (lf 16108011720) (lf 16108011720))) (node (node (lf 86321394720901) (lf 819740903416971292) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605737) (lf 13422362664) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 123158993305676) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662171696) (lf 5682272796012252938260) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46731190509573) (lf 900825483422728203) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 8855355984270085161004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 8855491120846208843872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 893021) (lf 891813891356016662) (lf 893021) (lf 893021))) (node (node (lf 120956816408716) (lf 128649974808583) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441922744) (lf 126456051843126) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101321423) (lf 6124994647185017716744) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 828759099599880230) (lf 3408169) (lf 3408169)))) (node (node (node (lf 872488965) (lf 3506533) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 10469670940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 6272586616372495335436) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 1080981565829988392) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 117654455763028) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007699) (lf 101165002129428) (lf 1007699) (lf 1007699))) (node (node (lf 963870385950048390) (lf 963880280480464968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 123156845821996) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 136354877866086) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 747682203089240090) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 16107266160) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8633995063081749282874) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 909801896485847048) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 891813892698193962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 11611234445) (lf 9150666010240467468316) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 7969741114352389636108) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 327691) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 15704342568) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 819284) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 7231979442191768993812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056276323008520) (lf 1053954472319729740) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 35738356244511) (lf 9150422830154240180278) (lf 35738356244511) (lf 35738356244511)) (node (lf 136354476007624) (lf 104461456883744) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 972862187813601306) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 774704903452196892) (lf 1368227) (lf 1368227)) (node (lf 918844288368394372) (lf 8634085135074296856634) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504007331) (lf 7969786148149640167432) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 972874282441506864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109960827576452) (lf 3219847) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 1008908577555300392) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 112156897607756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143398363182) (lf 882806691430170636) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 864785692092792876) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110882003) (lf 14362116182) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 855766396733489174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143888236565) (lf 688139) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 1008906378532257846) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 6493884492663606050824) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 130854232637472) (lf 3277083) (lf 3277083))) (node (node (lf 56628003282983) (lf 837755299309240348) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007335) (lf 7969876220142187741192) (lf 15504007335) (lf 15504007335)) (node (lf 3375437) (lf 999907981276201030) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 118759604551760) (lf 155653)) (node (lf 88859811120682653817520134) (lf 864776895999770652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 8633995066380284166208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 8191327221019652587528) (lf 16577781927) (lf 16577781927))) (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 900825483422728232) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097415308) (lf 13690896460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411994831) (lf 855760900383555596) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013707411) (lf 1080963975456096310) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 9150449846254446313516) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 9150666042126304673878) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018073) (lf 828753600967917590) (lf 17249018073) (lf 17249018073))) (node (node (lf 33537050976269) (lf 1117010364392734806) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356162593) (lf 12214501430) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810589) (lf 5534689829625983565832) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 107757508788256) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138823) (lf 3318163) (lf 972885277557784644) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 8486421093999130017820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 8634085138372831739968) (lf 119310502125765) (lf 119310502125765)) (node (lf 59930564976683) (lf 8191020978444014092300) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 95118293049477) (lf 85770967351324) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695639569) (lf 1117004865827602472) (lf 62125695639569) (lf 62125695639569)) (node (lf 16040714439) (lf 13691027532) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 7231799298206673846292) (lf 16175194289) (lf 16175194289))) (node (node (lf 3691175955) (lf 1035933476472012864) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261814) (lf 94564711563308) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7969849206241004863510) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 1106020) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 7379562422871689527354) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 7305586267904576503816) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 909828290939273254) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1008892085149630492) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 8486421118188385828936) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 693631313797922828) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 105562176487464) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 1053965465221333032) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728595) (lf 14362001492) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 972858889278324756) (lf 2023651) (lf 2023651))) (node (node (lf 5972877333) (lf 1035937874518523976) (lf 5972877333) (lf 5972877333)) (node (lf 104466155389082) (lf 126455380754476) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967257) (lf 972852294557827080) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 6509830175) (lf 774704900767809564) (lf 6509830175) (lf 6509830175)) (node (lf 46734412161093) (lf 1008908577555513402) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668572) (lf 6494001586253917896712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473723) (lf 855785096081817648) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 963864884028997672) (lf 15906218125) (lf 15906218125)) (node (lf 51132727140365) (lf 1035937872303915080) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 7305676342096147333132) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 11543085063) (lf 3288473609) (lf 3288473609)) (node (lf 1515669) (lf 7084369473998944649260) (lf 1515669) (lf 1515669)) (node (lf 102762974726246480931749908) (lf 1080992560946430036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 7453367392674450538516) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421711769747) (lf 13691347020) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893935505438) (lf 8486367065097252634678) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14966939803) (lf 855780694075883568) (lf 14966939803) (lf 14966939803)) (node (lf 3260687) (lf 999890383049900064) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 9150359765465805717532) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1080966172667314234) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603345246266892386) (lf 972878683709308936) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211591) (lf 104465953325118) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 1071978769453793374) (lf 155659)) (node (lf 127005875298467) (lf 8633941003393546321948) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 1008911876090396736) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 5682263784414951669772) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1116998268757737512) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 909804095912099852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 102263910334522) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 109962706092076) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 1053965465221365856) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315055288) (lf 7453250300183650320406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736230924) (lf 123154631262304) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187618913386528) (lf 8486511180285328752694) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 7010429355525432049672) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 972888576092618784) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3490145) (lf 972888576092667978) (lf 1204363)) (node (lf 129204361732267) (lf 963856087936303132) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125705) (lf 1053947873035321408) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288167125515646877738) (lf 6272568601973985820684) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 6346382602072256233604) (lf 85771235917852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491159056) (lf 6711574568) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53331750412361) (lf 8855491109851092566092) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731837104) (lf 8191029990041315360788) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838921751) (lf 12886040640) (lf 5838921751) (lf 5838921751)) (node (lf 34638576050203) (lf 11543412780) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 1117021358502264932) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 7969876227838769135638) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8633941019886220738618) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 7969687068957837836296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 1071957877524906022) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865974057410602) (lf 123155772080156) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15772262603) (lf 1008916274136907848) (lf 15772262603) (lf 15772262603)) (node (lf 7315742765) (lf 792710503452639244) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 117656804573224) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 126450683117608) (lf 1499315) (lf 1499315)) (node (lf 1761491) (lf 1080987063388209236) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 747678907372978196) (lf 1859763) (lf 1859763))) (node (node (lf 2214764553) (lf 13422911560) (lf 2214764553) (lf 2214764553)) (node (lf 4094124061) (lf 9150666019036560490540) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043081) (lf 792710508485935116) (lf 136903762043081) (lf 136903762043081)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707))) (node (node (lf 4362346513) (lf 1008892084880736284) (lf 4362346513) (lf 4362346513)) (node (lf 55531042021381) (lf 1080966172667183162) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 747672310303211528) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537157) (lf 3408249) (lf 2751537157) (lf 2751537157)) (node (lf 3288719399) (lf 11543085096) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939107644646129676) (lf 8855491107652069310536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929871) (lf 7010555458514021908492) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 837764094328520748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775720983) (lf 16107044948) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 972858889278717972) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 123154631229524) (lf 10537361555) (lf 10537361555)) (node (lf 106115691405471) (lf 9150485880549023481910) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060556288154) (lf 108864000188486) (lf 122060556288154) (lf 122060556288154)) (node (lf 3277079) (lf 972874282441244704) (lf 3277079) (lf 3277079))) (node (node (lf 1417379) (lf 8264961085922410414108) (lf 1417379) (lf 1417379)) (node (lf 98531217821732469624815622) (lf 9150666026733141884986) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 56631493189671) (lf 7305766411889671651336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 909831583702794302) (lf 548883)) (node (lf 1035927981531652230) (lf 900805693018800156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453641) (lf 1080969471202066496) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999689) (lf 6493920523659648335884) (lf 16711999689) (lf 16711999689))) (node (node (lf 81000833945388945089052676) (lf 85770966990876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 963880277192015912) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731147) (lf 8634085144969901506636) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 999876089399083020) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 12482723851) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 918828888695078956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 8855473106447699329120) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007709) (lf 7969786155846221561878) (lf 1007709) (lf 1007709))) (node (node (lf 121506572181645) (lf 15033491552) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695665) (lf 123157516910646) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393488019486) (lf 7969660047360073564168) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 999917870841004064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 1053928081825890332) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490495625) (lf 126456722931776) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962027) (lf 675616915288408076) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 1080949681804935196) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 136347495596072) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 131955086458956) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 747678904554356756) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 109956800512011) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550600218) (lf 117659287601196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287332425) (lf 16643981412) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 972859988790345750) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 15704612970) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 918836584202731578) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 855758700152094728) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 972868784883367974) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057410572) (lf 126454307012636) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1679437) (lf 13422461000) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1071933684510359564) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 131950455947304) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 15435874344) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 128649974808660) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 7010555462912068419604) (lf 958565) (lf 958565))) (node (node (lf 1261056276323024916) (lf 112159514984524) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1564735) (lf 837769591886659638) (lf 1564735) (lf 1564735)) (node (lf 136354476007638) (lf 765696606900404250) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195149) (lf 7453340374375221149722) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 10469310492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 117660227125306) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 8781415865796572561416) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 7305766433879904206896) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 12214255656) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 136352864600136) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666995246) (lf 792710505600253964) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96766755176584) (lf 100064618512438) (lf 96766755176584) (lf 96766755176584)) (node (lf 11437512784544503480342) (lf 102266124582956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 123159664394326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 747680004065984534) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 128652189450324) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 918834386253217846) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 5460866824533992112136) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 12348686368) (lf 3522841) (lf 3522841))) (node (node (lf 30239321546787) (lf 7379535384781250838556) (lf 30239321546787) (lf 30239321546787)) (node (lf 118210990497987) (lf 7896107289032050409536) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400238163494748198) (lf 7305793433487435923464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 909835988728627270) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 8191327250706466537534) (lf 1138821)) (node (lf 1333091880732508168) (lf 109961632350236) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933166948361) (lf 963875880085143616) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644882632) (lf 7305577262904345001996) (lf 16644882632) (lf 16644882632))) (node (node (lf 112709673787525) (lf 837755301926486044) (lf 112709673787525) (lf 112709673787525)) (node (lf 62125695672361) (lf 112155823800360) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893198023) (lf 1035940071327170636) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792527724592) (lf 675621310113693716) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10537312403) (lf 963875882433953856) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9150503889449974857772) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 9150639026026098540640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 892989) (lf 101165136740374) (lf 892989) (lf 892989))) (node (node (lf 990878240020267148) (lf 128649974808587) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922736) (lf 8855491097756464660534) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101321375) (lf 6493929528659879837704) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 7969786164642314584102) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 963856088875843612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175202411205714526218) (lf 131954281152576) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1071986469458690218) (lf 6493947545257412608012) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 10470121500) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1117010363385823272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192721) (lf 1035945568885194836) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 855765297221861396) (lf 811091) (lf 811091))) (node (node (lf 963870386419851398) (lf 1008916274136809479) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911211163) (lf 1053936877919043628) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 9150666053121420951658) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 765696601867157530) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 8855355991966666555450) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490649) (lf 74772159660040) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522871) (lf 101166478917674) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 131951865233436) (lf 15906218155) (lf 15906218155)) (node (lf 42336231399437) (lf 117661166649416) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 8191102043237306908684) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731789) (lf 837764098019508268) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1117024657037197352) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1053968763756265556) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 7305766418486741418004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1117004866834595916) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 102266795671606) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967087307) (lf 118755510911008) (lf 14967087307) (lf 14967087307)) (node (lf 3326221) (lf 999883785980477466) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 774704904525938716) (lf 1400995) (lf 1400995)) (node (lf 109964384813188) (lf 8855446063959214129210) (lf 109964384813188) (lf 109964384813188)) (node (lf 15772442819) (lf 855785093397463048) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 8191327243009885143088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 102261292744744) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 1035940071327039564) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 909828289194442764) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 100064618643510) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 864785693166534700) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 9150621006130030886998) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307144792) (lf 891795194289324054) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143888236557) (lf 1138772) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 100062269702198) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820701) (lf 7231754255613330292744) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 104458973855776) (lf 3293467) (lf 3293467))) (node (node (lf 56628540153895) (lf 8633913981795782049820) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023044291) (lf 109964048269376) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577847527) (lf 891787498379329544) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 1071965575314260038) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 122058139484240) (lf 286725)) (node (lf 88859811120685952419553286) (lf 8265006121918684200988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489772093574) (lf 9150503900445091135552) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15503777959) (lf 8781623031379431981064) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 918839882200645672) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7969849200743446724620) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161191059) (lf 12214919222) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 105564659515436) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 131955757547606) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018041) (lf 747680006884605974) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280084) (lf 14362402902) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702576) (lf 963870382527004726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 666607513789169672) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 972885277557686304) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3342687) (lf 8781560015069509140550) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 8633995046589074866204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 85771235786780) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446929) (lf 13690830888) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 8634112166567665778764) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 7305586274501646270484) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5838659603) (lf 1080969471201902603) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 1053936877918912556) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1080990361923141732) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 819211) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 7527136375461634375738) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 675614716265152520) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326251) (lf 101166210482214) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 8486511165991677591580) (lf 33538393350187) (lf 33538393350187)) (node (lf 129206509478091) (lf 8633995070778330677320) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 8191048000041778364428) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 1080969475564863632) (lf 1080987063388209192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839167571) (lf 123152013983828) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 999880487445200916) (lf 2023635) (lf 2023635))) (node (node (lf 2214780937) (lf 1053952273296474184) (lf 2214780937) (lf 2214780937)) (node (lf 102816283967642) (lf 8855491092258906521644) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901705) (lf 666609718516678668) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 828755800259641370) (lf 3482023) (lf 3482023))) (node (node (lf 4362346525) (lf 864776894657396764) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 102261292957754) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668568) (lf 828753600028393480) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522875) (lf 882806693846089776) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 94564711235624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132458639373) (lf 1053952271081832520) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218401956012) (lf 7453250294686092181516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957257) (lf 11543830572) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 9150404810258172526636) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400518164) (lf 1117021358502264916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130791) (lf 882786896194338836) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008792731) (lf 117656804573268) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8855301946572114755638) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14161633435) (lf 96765278289968) (lf 14161633435) (lf 14161633435)) (node (lf 3293455) (lf 909820588183601184) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 12483067962) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603345245797105732) (lf 999900281473581064) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227975) (lf 972881985465417790) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 7305793463174249873470) (lf 286731)) (node (lf 819750800901554310) (lf 9150449837458353291292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 105559827841088) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 666609712812425228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 100064618266635) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 12885426216) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 117661435084876) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913600174) (lf 7969903243938975268876) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013756563) (lf 1053944576715079738) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 918828887621337132) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1080987063388242016) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 8781415873493153955862) (lf 1007723) (lf 1007723))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 8634085132875273601078) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690001951) (lf 7231790284410349322248) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 999910174259494944) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8191327257303536304202) (lf 1335435)) (node (lf 102815948431523) (lf 1008892084881096732) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512009) (lf 1080969471202197568) (lf 13490512009) (lf 13490512009)) (node (lf 131407546245347) (lf 828744804203675660) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7526974222789667537028) (lf 1035913685262712860) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 126450682986536) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 9150639015030982262860) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 6125012668180596998164) (lf 958515) (lf 958515))) (node (node (lf 84023517546408279781031942) (lf 918844280247222283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 8265105209906579554348) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288983) (lf 15704342628) (lf 6510288983) (lf 6510288983)) (node (lf 17249018049) (lf 891795194960723990) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 15435874315) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 747672307484590088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7969849215037097885734) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3211631) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 1053928081826021404) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15772278987) (lf 1035937872303784008) (lf 15772278987) (lf 15772278987)) (node (lf 7584194661) (lf 101164465258508) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 123154362794024) (lf 1433735) (lf 1433735)) (node (lf 1532083) (lf 128649974808616) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 1117015860944044116) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8191102047635353419796) (lf 1728691) (lf 1728691))) (node (node (lf 5972959253) (lf 112159246417996) (lf 5972959253) (lf 5972959253)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930377) (lf 882782501033508876) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 8191147086930162090010) (lf 3178761) (lf 3178761))) (node (node (lf 6509830161) (lf 85768618180636) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 1116994970223018042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 7969741112153366380552) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 999900284157935664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2751602697) (lf 3424633) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 900819985864507432) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939109294114897932) (lf 128656283091016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929839) (lf 7231916387398939181068) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 864791193073483830) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 837764095402262572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 16643981396) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 8191327227616722354196) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 9328951380) (lf 12550643867) (lf 12550643867)) (node (lf 106115691372719) (lf 109963377180726) (lf 106115691372719) (lf 106115691372719)) (node (lf 120960373571738) (lf 130854232744046) (lf 120960373571738) (lf 120960373571738)) (node (lf 3408153) (lf 104465953177632) (lf 3408153) (lf 3408153))) (node (node (lf 1417349) (lf 819740900799725596) (lf 1417349) (lf 1417349)) (node (lf 98531217821735768226848774) (lf 131953878499386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 855758701360300040) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 909834889216999492) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 7969903271426765963326) (lf 548899)) (node (lf 26940786663433) (lf 7896107269240841109532) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 1116998268757901376) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081609) (lf 828743704692031500) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000834017446539126980612) (lf 85764591550475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 1008916274136809512) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989319) (lf 8855446073854818779212) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 1071933684510752780) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704425491) (lf 12483387450) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 8486421102795223040044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9150621011627589025888) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007677) (lf 855785094336987158) (lf 1007677) (lf 1007677))) (node (node (lf 86321998758028) (lf 15033171979) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 1080963973644058678) (lf 106115624272048) (lf 106115624272048)) (node (lf 1576312102153994270) (lf 8191020976244990836744) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3309863) (lf 1071975465952673824) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 1080949679992766492) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270217) (lf 9150639008433912496192) (lf 14564270217) (lf 14564270217)) (node (lf 131407411765419) (lf 693631310576697356) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 688168) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418129) (lf 136353133035596) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 765693303332274196) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 109960491597896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178115550791936065562) (lf 1008900881242652716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 128658296356966) (lf 66526963769429) (lf 66526963769429)) (node (lf 1157561459784024256) (lf 999881586957221910) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8265060181606887161914) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 882780298318970888) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 8855491083462813499420) (lf 11879686315) (lf 11879686315)) (node (lf 44535388921925) (lf 8265105225299742343240) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 828753600296828940) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 327687) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 1080992560946429992) (lf 12282388643) (lf 12282388643)) (node (lf 51132995625029) (lf 131948912345172) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 855785094202769428) (lf 958549) (lf 958549))) (node (node (lf 1261056275651919880) (lf 1035940073541779532) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006221000) (lf 96765278027808) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244301) (lf 7969849208440028119066) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 112163609419970) (lf 1008908577824047162) (lf 112163609419970) (lf 112163609419970)) (node (lf 15772475619) (lf 828759097586614280) (lf 15772475619) (lf 15772475619)) (node (lf 3506497) (lf 855780691592855600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900799099506311300) (lf 3539321) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 900822184887795752) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 963882476215369804) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 8191147079233580695564) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 100064886947894) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 7379562415175108132908) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 1053959967663226966) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 792716001010778134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6862900449933387776138) (lf 136348502523988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084410014100092207262) (lf 9150503894947532996662) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321741) (lf 5682227753418909384712) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 118759604551712) (lf 3162395) (lf 3162395))) (node (node (lf 56627600613411) (lf 837755298235498524) (lf 56627600613411) (lf 56627600613411)) (node (lf 127007083520195) (lf 8265042170506912530496) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911075) (lf 7453367386077380771848) (lf 16040911075) (lf 16040911075)) (node (lf 3244363) (lf 108863999836230) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 8781623061066245931070) (lf 1204357)) (node (lf 162730942472200) (lf 918820091528314908) (lf 162730942472200) (lf 162730942472200)) (node (lf 48933703852041) (lf 9150548936441364922432) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549855944) (lf 7453151215494289850380) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 95118293082253) (lf 900805696441352220) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 1008918473160097832) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 1053954470105088076) (lf 14966972619) (lf 14966972619)) (node (lf 16175194349) (lf 6493929535256949604372) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312389) (lf 105559827677191) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 112161729380396) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 128657893703776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 761917) (lf 972878684648833046) (lf 761917) (lf 761917))) (node (node (lf 120956816359564) (lf 128652189450340) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750441873584) (lf 128655075131446) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025162959) (lf 828744803935240200) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522857) (lf 855785095410728998) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 8855401011470265925660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 136352327729216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 7010456379322219577356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 100064618266664) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880044) (lf 14362001448) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553310987325458780586000) (lf 1053959967663112276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 882786895388737556) (lf 811059) (lf 811059))) (node (node (lf 7896026205551422750854) (lf 1008916276754251848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 102816351084699) (lf 1080958476085919788) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 131957099724906) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 101165404782618) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 9150503897146556252218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564942040) (lf 972852292208558088) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 1071957877793341482) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 136349911810076) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132727140421) (lf 8486511190180933402696) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726061) (lf 6494019602851450667020) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 900814488306286603) (lf 3288473613) (lf 3288473613)) (node (lf 1515699) (lf 16107044904) (lf 1515699) (lf 1515699)) (node (lf 102762974726248130400632900) (lf 1080990361923141716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 855765298430066708) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 13690830855) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 7379562420672666271798) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967087259) (lf 792724802137096230) (lf 14967087259) (lf 14967087259)) (node (lf 3162383) (lf 8781650062872800903194) (lf 3162383) (lf 3162383))) (node (node (lf 1466531) (lf 8486276978811053899804) (lf 1466531) (lf 1466531)) (node (lf 112163408068740) (lf 9150593969139103825978) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772442787) (lf 882806691161735176) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 882809992917844030) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1053944574500093992) (lf 11879702699) (lf 11879702699)) (node (lf 1062962225558880396) (lf 1053954470104957004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090855) (lf 101164465651724) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570224147) (lf 100064887078966) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 8486367059599694495788) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 126458199326806) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018103) (lf 82468741054486) (lf 17249018103) (lf 17249018103))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1053942375477051446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 7305541231908302716936) (lf 6241755165) (lf 6241755165)) (node (lf 3326235) (lf 972881979022753824) (lf 3326235) (lf 3326235))) (node (node (lf 56628540137507) (lf 9150422815860589019164) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023109831) (lf 918839882737614912) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 111063023091786) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p34992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ee045823a847b022c11e423f811608fa826c08b209909060458240880701a4201413780ca04da09ec065027904fe032813e815f021c05740ad810e02b209dc065027504e6032813880ef018c03b4177811205da202c0690809101e0348406880301a4200506b876a41aa82dc04920b51e560328794a2f3177401c47ad90c61eb28bbc735208545d639a90448ef702043bd440980d210223bdc1630ef608a28b9c5a722e313342b751238cbe099a3bdd1230ef51fe63e687f88eef21e43bb516f806a0f7a8b6c1db051e458e0339162a2d7076c0f847a18f4208a2827c08b209d45a614586928ecb018c024807681771d9405d4075808a018c03a50cf81820334867507f809241fa8b3c42f00ed1d0e3a1809680f7012c03d5135850a44d28b2c6970981458e3008210a2c319ac56f515f8fc61d3a8aec05b010a1d048a3486590ca1f6c3ec838ca2b70e9c8a14207840e02ea869c27321a541462bf9050a2b31f943fac87b0fe9455e045827f01b11d7e02d80bb0ebe21e43a78073000e1e5a8aac2b901b1454e2a485c8a2a3019c14080d8a29f106c25f514d835a020407e82eb0ed5452e06282c4a28f122402d83a7228d452602d9147882a0faa3b1c7630175451640184c08ec71d8c3a880728ed31da405d51438c4e110a82bc5af20ad450614e829f151d43663af80ba8f2f4364101475b8eb61e5a4c0c5af130144fe1c282ac8f1f16bc26142078f1e081a3e5c8550f9544f612282bca2770a0c88550e3803202ec871873ca273040417347a5904a1e9289bc065037e141409c47e190d21f823f6c7cd0fd944d635282c48e871d0c05d47618ec202ea872c32d017643940af50578176130c82b875ea267445c1c6513181e20af2112c32d044921860338860a25f06e4896c28306f944ae0418224a2530864893c79d10e544961a7829b07191f0644087c0a24721543d15121851a0df288fc31d0629447640687cd0eb9446e3d2875b904a1d6a88cc0f104c20af2880c08701e20984880511790de1f4a88ac281041d444e37c91118e4221b4440887e8f3b218c3ce510f8182033487b47498e92205a430c28110c14436151838690df21c443747678ece02ea408c11505cd1efe44088108e9b0e1c3a687bea21706e41c050d18182031c86850db80ca06f486d47a18176438c3d05109809241f2883c1d90bde08223c9c8690f251d464348750a20b1a5c33c407581de01d23b5c05d01761dac097510391161efa87cc0d507010aa63d090f905511d5643d8754a0a31b0c390905110cd440602780aca1f7020c02f81d921f6089c87ac79121e321ec3d0478fa1ea1e4a3a1c75f10f21d4a3a0c7ed01761d0c3b4473b8f1e1e5c39d87410e9e1fac87850ff8ec602ea878d0f100e543f605d83eb0ec61f9e43487e6a1f7076410150f3a1e602ea87cc87b0f6543de02380748ed71dac87ac8690ec543ce3b382ab0f6b1d043da50f180120faa877c8550ef5437e86f878ea1db0a3418b50eb90f21e3a874c05320fd1de643d87788fc721e43f150e7817643963bc90e390f61d82870c0c105791e5608081368edb1db442a8794a1bf21e43a750dd8e821e5a423c881108d436e17e8136a1b31e5c05d87410ecd435e00f803303e143562198078a1a7076410050d1809a02b2867c04900e9433606080c30701432e033828d10c3076c107407980c601e23a3c067051a076c108437b8e8e21821bcc37b01a60de23dec0d506f91d2e3a587bca19307940f386d08e931d2443a50c78af207242da50c581421212861c6db0ded429685287be8e8b21bc3a287d3070d42ce16682e6a15f0704859837c8b6f1c842db90af10fd4306375831f0e1942fe375872f06421c3285ec71f07111f3e83680388e9b1d343e750bb8b6a1b5c263882b1026138285cc2a3167d42de0ee804f03e142d63e787b791161eda859c0d70b4d42c60e0837ea15f220441450ad8b061ca2855c12d05e142a63c2881390e2204a3b9c7490ee5429e02981f0a14b222c43550a3901e206e445881aa1430d0c1a282db0479427e84c86d0a13b0aec15980d8a1371a7c3945099806600d42f050958b16425284bc1eb051608f284ac0a10335424e372852f212304b427b508f851208ea153c72111061d1441b85e4839b0a9c0e6838ca11b0a1c11e508b8cba42262c1844d08f5421e37b85b3210b21bc438882a83bf077c0ee8346a1070d0c1a3808b03ba0a2411e50818a261434089507f80c603cc03a507d80c610dc03c507b8e5a1cc431047c984de0aac1b287b110f21f2283cc06908061bb42005077880641d62fc86030da141ce06580d1007141c636a85e920df1c8441b8871110541b60ef81e10da141ae034849d080141a625380d8a0cf161c24050658d8a1b2c28e506380c601d240fc879103d41860808120a0bf161c242505d8cca1ca282dc06301e601da82cc063086a01da82bc8791005148614286908a371484363851aa0ab1c841c3887f11021f4237dc6df0a8a1bea829c58b0e514146445887ca09f0a2c11f504d83c608ea825c6d30df21794824c86d106b220441a5047849a1c843d688631109411633290438b0e1ca2820c6cf0d8e06dc0dc8314a07f1b4c36e85330df540f636986df0df540ee329829f0d3940e638882cb06ae0d241985037853e194c126503583fa086237bc6d30ded) (ReplayFast.packedGroup 6 0x189c33c528d81160a2406c528b8cba18f2944c05700714a1e2ec86ef0da14a1606280c30d1d4a0e0db8109027d4a06280927f8946101a931c49d24c549f61be833b237d0b1e07880b0857f0b1c06182bea4f70da416a8340a4f3162c055819ea4ef0a0c1c05275894e14824fbc9f706a22ea285dc71f0a4e42ea939c5cd0bc949c6263852709c149be3978728a4db13342b5526b820605da934c28906fd499e32d8728a4cb129c3485263876a100a424c83710910f86395872887af0f5c01183e0a4c3219c1bd869ca4bf205c441525d8e5a1ca292dc44d23d14836324920ca4b305bc8c452578f7e20d42f186bd09bd49562bd83cb08d9494e1e0908aa4a31bc4291524f8de20c52926c7350b7d492e39885c8a493219c425862ca48f08cc1a35239a4721382922c7350735490e1aa8342a483160c2268568a47f161491d523d8f0e220a91dc16f0ad548e640b88750ded48de40984e0a46b0a241be52338fbe2012918c7330e5148be414882b0f7e48b643784e10d6a1bda915c1d10b7111ae25a865108d5484e2bc9212a45314dc26f83c1090945561589154a22f445c1c45227853e0942912c7ad0f89488e119863ca443444437b521f84660d0290ec23324370b3c1a0521983ba08f290ac08500fe4852906c0850106483290bc86f1091485625a846aa427020403f921186a2483e0e58188a41b173c316520b8e6a1ca2904c289067a442a903c05f0fd61f9c86e90ff001e080a902c5830add480e1d68425080148063aa87e4a3ff0fac8af8072a3fb0604049436384de0e141b151fb8bae18ea8fcc0df08ba01043a151f78b12067a749ce930bde3a228fac5a3099a15a28f9c1b7021205da2e3c665090517062e387250b8147c614182bd05820e4c8e051ef821e0b3c0bb505981e641628f6c4ff0ad147ae0db8136a3d313342c085990ad1479e0f882d105cd468e1d6851323454796070804108c6025a8f1c177022215a28f0c049086e01da8bcc1c10b4d18362ef91788c13182430686d0a3bf178436851dd85f20c141dcc3b9076e1b428edc7ed07d14396041827521c91e860418275065a1e8286fd0df04050e561ca8728a3b30b048ebc733073547561938380a3a7128c20451d1884e100a8e7c48d105d473603281bd01b1472e0df8136a393197432051c7a16a0e1a8e2c64111610dde0de8283071e0bf41bb51c3850a1a9416051c18cc21ca28dfc37d06fe46f616a8346a3770db406c51b98cc2414a834c1c120d146de348868f236b175c32051b38b6212fa8d8c3a307d146be34080d8a35b040409f51ab87620f728d4c57b0e41463e253918ea34f0c3418486d0a0d30a4483451a58cb619028d1c4a30801468634a861aa33f118c04a519d886a01e28cdc70b0649466606180c106f9465e1328728a32b440c43e5191905e1da43a787ed2321464e83681f0a32301cc00483e8a28b20bc8a2518f85221a428c6c78b03a9462e1d68408a3130b3c1a351878a1e22228c2c75100e5460e25283ad080546060249062a2ff0e8c1f5517d837a1e528bdc7d90e410aa613582a9044d459e327884ca2bb0eb421383dca2b7200c25f514f8cba1ca28a6d06f0bc545261d683dca2871e94113513f8e421f641c443b187660ec43685107835e20ba87dc29106fd43de0239062a1b310bc3b25077863204e281bc5090856101a445c70b0c3d0c66378831286230c4436483188e8701fc3a1479780be1e5a103c05f040d22260349076910f12448ae473b80c21cea112c08304492216073914e8f1f12343c7488184de44fa43fc085228521ee042915a90f309e48a6487180c2441a434c06922cd218e245914890b309cc87d407380b601ca316c70f0c5918ae387862a8c531c3c31445e78daa179a0afc08102bd080602f8200812f01fc04b42278106089a0b0c08102c1058e040816287db01841f643eb80c20faa049c07f012510fe042843e87d301841f443f180c20fc21f7c06107dd081602f82048413017c104420380be080a097c05d025d10f6042843c88830214220409580fe025204cc07f0131138e36b84e289cf1b5c27344e58dae1392270c6d709c108a604182288887021422146f98da61be2198c71106610cde3888336866b1c4419a43338e220cca37ec6d30df9137e36b84de90af0d3c81b45e98daa17a22f1c6d50bc5179636a85e490ab019487b47bb90e21eea3b8c8710ee120de4388836909b220443f47fd91021ff23d4c8810f511e0e4408782803321a400c482f90f2436239cc8790e711fce43c884c8fb721e43f947d98fb61f623e3c7db0f8d1ebe3ed87ae8f3f1f6c3cf47898fb61e223bac7db0ee920b6417882c902f20bc40b4801905e20023c3c82f0f0d212e431884a9083218c42047ff90c61ffa3f8c8630fe120e643188388d87222c36148459116211241fc88b107d1f363e68858904f1f34413480d8f9a2032412c82510ad208e42a88228f1b21543c6473d90f61cf23efc87b0fbd1c8644487209107221c390487f90fe1c8243ec87d0e41219e44287208e7f220c39046c390ce1b0a00cc73f00311cf639e80188e731ce400c50d380be434a88ac0672229425e0459096a11b022c846508f8116423a82cc05720b102ce04380b28163021c058420f80ce083a229c08d08a5084e03382128423019c108421580ce0852121c08b0485)) (q (ReplayFast.packedGroup 6 0x74448e531b84ae0af298cc5850e514c5e034806500c63c6c6f081471ee54c56466812d117d4c4e0338065059a0c5a988c06500c63c746f181471ee94c3e10b8fc886c7069c1b1473b8e76080a85ad0b507114c36121930b85aa0d0a984c1b7260f142409c53058b0a067a981c3a3081e0fa297ec27b0405461625f9185100d46d602291b4a1ab012c86a511b894a100a3acc0c501861a4a0afc0fb02fe0582002c32d04921d640af80050026446a3acc77d21de1e943ac8225000e024a88dc26b22354bde02e81b30ecd4b8e2679291877a1b42935c273041148b60c7926aa38b160c22291f4a36b03bc03b519583a245be88b86fca227019c108802f01b1444643688350bc5437e37886d09d5f195475750ab808e01e2768c3c925393ace2c485c49d5f0f1c2f144d98d7a13642f14e9b8336066402680b09c9711342414e35900220ea718c6f10a3138a633585d50c51355633280ab04cd263600f916e92fb195c1a7829b04a925be046808b236925b6482861a92d3371c7d084111f45217e41b885e92b7437c03949179e223e6c1758fc49137226c48b4955903613da4a9c57d02324bd2486c5870e6a453a44dc8f31136270a485c4b30d3124162a692de91ff023404485850ad923de47b8e3508ae38c247bc45b08ba3caa479c72f065203240638381073522f694885b49163152c96f489b921623ac19488b1117a226c4be82230c9a0b2c1a58087005a0074045857d1aaa39840bf81211da1226e4be89b511d622c444d88bd0afa1b7c1a586d30e2223cc322911291e7023404580890c821b2c2b748a9811a021c32e8480913723ac44d88b10b02160c19488a912a602444b68087006200744c683df079639ea46ec81709bd228e71f92fe913723ac451889b0da6023404488bd11ba15cc2ba86fb25c215b42b7886b12d21634262881b212523762d4834b0e2223cc29b88dc91e74bdc32b896e91bb0d2c3698711011a021c81e886d109a191432c90ab116b162c240489b913622c604380890b0a066a451c8a311ee228c2bc896f0da623ac1a587110cae4442456c6410c86196c34848a38af223ac1a586d30e2214dc45186df0dee21b442686571351228e97181192459227623184e686534b7419189c325fa2274475890b11ba22d4064802f041e0e3c149930311fe1914332865f06524bcc47943298dbe1c440468087011222b445188b10df2173c4368873106a0dec2f1869d08be118c7c78eb1065238a247fc6df011a022c17286f910da20d447988ad0c9e179497585cb238922d6064802f041e243c482890f071e0b940438089032e22d4479ce4b1d660cb475748dd810e022c13386450e4e199432f87110da6465446e86b30dbe23cc47f889b0bca0d342bf906e91bb1c4437c886d106a2434975895511ba22b2486c7111162256c46ec34d2601230e2e786df2095227619189c311da1b7c44e886d0df1227697e88dd05ca4b7419189c311da4c0c44e86df0192021c045802f011220d410788c30df221cc3ce890d04ce0a4c1c782191d663abc1758e9b02f605fc715490f810e022c15b92f0921b191432f890f25d62432981c2e5010e02240cb52f98e4e099a71fc08701124be271cc67b104a1d9a714ce291c720bac71f4eaf810e02247578eb2a60315fc75852ff8196031c046808925c2169c2b652fd848a4bee00e8eb7805e07c2758c6d32225392e0458eb11c9605f40bf8eb69c973ac4043808b1c2605ec72552f98b12066a916c5750da614dc441873f102e48b297bc6d311ee25b4888d1110df542ae32b89549d373a6c705817d1d391b9637290aaa5eb131c29584e0a14715f4372812d0a56046427b90a309c14bce016801d02414656043808905ca0672778c72703353abe75782eb1d363bc40c08e289e7717dc3684eaf810e022479d8eaf030238e26aac7110116022419b8d5523294bc63318266a5df212c3e24eb1810e022c0448e3b1e7a060475852ed909618aa496c92d12154b9e13380c925cd4bae2e785e4a5cf02f416242f185e24b9437c51b7a36e18fa4d8d2e70c9e19244d852e7933e191c4d04eb3810e0224728ce511d654b4e36f92e69e833b840bf8e869ca34b4c75e817f1ca124b61ab892c9d673acc7a052e984c60b02973c2f10dee4b963a58876a5c7195c47f52e1811a02248b852df8dd21c3296ec02d018e04da96dc37b10cd48de91b873ea5b3497c26f52d78da61bdc43692d5906a213435c85e49d673acc0c08e3ea5a705ec0be8e18a5a30a1c0f18210a59f0a049624a93955a2a741e38a92a59b128c44441e983d207ac36852cb8da207ac1a352c9905216d2963c08304d61d9a962c1db042147461d691d0a58712541d385ef07e14b062f783eea57f114c95ec58324d94aee0428493105d4ae613c81b521fd4ade1848136a05f16ac2ca4f8f88ae118c7414f8d9f1e40bc2d78f8c9f1f16ac2d88f8ea56b06e419e8176a567129420352ad84fe4ab2958c75323ca4abe12281f0a55b095c955c1dd04754aa601a8120a54f193c93952a58bd24a8e82486f8a5430fd401c529f899a48ea94ec5cf0bc54a6e02b91aaa533116c22b8e1aa52f0d3c14f9054a42f485c31552958d361ade1bd887285eb388c0a58e0a85db0bb435b82f4a237092488d47a78f9a1e9a949c26d21cd446e049911b22554a464168882a51f) (q (ReplayFast.packedGroup 6 0x33439a837e91df07643cb4893912643fa1ecc58707b12356331872891a7033c05f82c491a3380422e8d82919b05bc98548c780d20194463841b08223cbc0a38f889197102c79c48c7881601a4015801b03f60f748188ff083f70b940fd48c59f0610547c241fb83f6018c0348d9100ca3a9c0a38ec083f707ec20a80651d523b0a0fdc0630816364c79c81fa917f173c32485e491231b2c362851e90f317342f147419e32051c7b844ad88223fc2092c4ad083e102c092855b11f5156603480651dfa050c7604551889a18ea256c54300c612b40348125112237fa25dc66501561212256c4b9136e1054209840b024a03440668063095a169c2ac8e04895b12ec25884ad082a1d0439986a30d56154443c806700ca018c02c8dd11b36374c6e2856504e2372c04283a7087a1fe43b481a51b5d21e626688bf0aca21e245fc0cf019a01a403280631c12148c2f786f10dda0dfc6f9890090f313a403188791b8636ec1d392c322b210f243cc1d11251154620584bb095a104c20a87410e4a1ccc09280630aa2156c06680d10b4e13a4067806700ca018c6d48dcf1e6e36b4378887906fe37c22a8ce0524da15423a0c1250e82018c2068415082637ec448c40b0ab520761d3843c8e8300ac00d840b07b242b41e1c02b003619841ed43218cc2196c2294125864223343858125081601a4031802b00361d041e18de08e83102c031802b0036105420683dd1bbd1ce68188de0824b40ac09280bf119a1c2c06787390a9a185c30a82c50e824c7c45f88ef1ed51d0603380650e8224744628925025a203e0fe8f048e83019c0328741263a0744096893b1e091d0603380651ec23be409693348e73033409288cd0e160c84034806700ca018c02c8891123223c47b98f611b663be424582eb01ce04a40968f6f21f63dec13d874125811b862ba85b489eb005c00391fe897b195c2f444af856e0e7a1e1c41508360f747f64125a05604920fdc06903f6105420d8ee283f701a403181f79b2210346c7412780ca018c75d4125919a1c2c031802b003636ac27a812707ba049449f896b03ee262a092c8cd024e154c274802b00360c841ee870b024a231c03188cb03ee2342092c1fb0bd6184409288f10972240a092c02b00360f74034806500c601640fa8d9f1bbe3784092848b074610341f78891126625043f283cd0e7907ee015801b07ba01a403188fd12fe07ec0fe8ddf1bc210344a241fb80c623c40fbc3c91bbd049e19088cd0e16153430b861508624cd447e88d5127612f425786e112fe1ce4447890103f607dc032806300b2367c6ef812b024e0f341e190e28e730194031812d1b3d1b860328063262a367a27ac3211b562334385872f0a4a016407389490aa6102c30b8615266a23f426388d5127615d440784b5007a13d444688bf11a2234c0399093078607fc3a7881d0e721efc08b927089eb2354263897f042e193c4ab89010dc24a9c41988351036217427a85ef0d35255e26380cf017e019409690a303fa3c4445789570582098c82948d59332235247ec98f1195203e263857509be205440788391036424c48092a711f925261908dab119a1c2c292802b003613a42a683dd265224fc499894111e2224407380cf017e01a40328059003600a446381fd03f207d40368217128a18444a484af0c9e4b241e193311e363c441f782c10fc609849588e2ea66304a409290e2a59315d478c9257028e4b22994c0692063105420d8fec9f6f1d3c3f183e89e7300ac00d83dc9b572334385806700c636ac6e34f318c9e22f26d5c8cd00ce1c2c0328f0500ce051c7b048cda66636ac46680651e72051c7ca4dab919a018c9998e0491f701a403284151e62051c7c548cf898e137a466c06900ca23ec46793330a36233429388ca91f723ec1918ea091f73edc47d821702a6052c6d5502b8dd60c7c9894dab817e033c0328ef7058a185c6d548fb9f6e0c84034806500c640c418f902b1b4a366420985b11232185447d503180c64ccc6f3502b80c63a840a2814905ca361a7dbc06700ca018c7db8d9b029236ba7dbc06700ca052c0a98ef493570a8c1c64999920607f44d548ef91de0a8c481497f91fa07f44cc4321864225fc9948f3781a2033403480652662169a6d5cdab0a7a14e449f4dab92d6150c499498f92e207f447a48fb91f607f44c7497f81a2033437485a686434ca4818806506423cda49dc8fb131e07f4467432180d20c84277902a86434ca403183211c0a01940318dab02923702190d329266e3edc03280690a3625fc19088cd11f201c40fe893b0c2a260a4bfc065265201a428d897f123a4ce403281d11e054ce6032932900d2146c48e897f03a2052c7ca4fb780ca019c0318fb71ba2052c7855337a6524ccc8035335930623e40fe88cca6670344066806900ca169c3749331899a147a750c0651d424cc40a581531df14cc675080651e3e051c7bb4ea19d420194031932f9bca05246cf4ebb8eda3aec6c5806500c64cb60a08d9e9d7701943b68ea180c636ca3b6c76d028e0534750476d9d76050c77c412f84121db4097532b9b4e05046c953298e164c42993c1471ef14c9603280631b5637040a08d969be701940318dab05d637ca7fdcffb0bde4032991c585264305bc0cc531f91f607444774919927e074448c4ea9828e0534754531d92fe) (ReplayFast.packedGroup 6 0x15fc52253f79a2215dc652524382ba490a9fac29b20a94da63319368a5471924951929ca7e7195c42653f191ba4a729f7c4c707923b4446ec8dd107543162c590c4a7db083c3074c4787960f2462353eb8a6a0f2426f53e9906e1f4a9f3c05707b94f961e59256a7c71bc497153e195d204b459a53df8c9a2bf29eec5870b7d4ed69da883aa7b715ec43353d9907e21aa9ebc5cd0db6412a9eac2d527a71bbc18b53d18fb244929e7c5670da14b6636b92d8a79b20643ba815aa79704b440c877502a94f2637683fb0a314f1e0e39124a78b1b6c37c40b3809e02ca9e0d3c10e7d4d362c2934ca5230eec9484c658c22185c63253c38a5214dc6784a2f8c9228ba9e0c83725614efe16a8369068531e663c86570caa2c6263ccb3d0cb2327a517c64d0c962c5250fd3bf18f2287c2bb8a2e98f315e42bf8c78a77f15ec2ba857d14414ef602780aea7772ffc2bf8a04a773072c89f53b78c96192465153b5902e139a9d9c6dd18414ec61de85e0a75f128435653ad89aa05d42b553ab87964ea632a8558a4bf497c27353a7876a127422953a58e1e173c32482a6a7470a4435653a18152099a9cfc6e70c1d4e76376860ea7370724504539981aa0dfa842c5b5210a1bda9cbc12512954e5614481b906f9366e6cd838ca45314dc91486fca72705740cd5391899e00e2899d1330ded48a62c5886d0f7e48a29c7c54b0dd214629c6c4e52717205c41d538989421a3a9c3c84d270b21b437e5383902e13929c0c6e90a9a14627e7cfcb1ed616bc7e7537f80720b749bec4d10da14dee92b886ca6f3192461153778e6217129bad0850df94dce3358ce2a6e3153c2df536f80ae12129b6c3d509094dae88b903ca6d30adc79a52498e1e49229b3c64f0e414d963238d30a4c30a8c930536390da1bda44fc125113d42a685481869ddf1b5477753618396061a9afc1e3050e090a9adc6470c922942777c70f0c924d6a776cec51dda16bc777535d85d63eb29adc5cf249134f669e864f1a594d66145868ea30b039c8c2400584de00128cac545232943960d690e48f4306b43d052b980be4ae2817c48d205d221e0738886a563192495851ff8dba47fa463c05f118d262e02f898aa6af06bc0b14ed18c923b42725c5831c954b0624c92c0a33f03848cf51fd807e47f290ac6512429089613a82248f1f03ac3c7488181d2220243fc49510fd21ee248887a90e309dc438534f8b0a4d3a7c4c0571f113bf62448efc830300fc0c044bb8b1612ea257c733095d22a62c388a8a6ab192494e530982124c22714c6471c5149c62ba9270a53f161494f51eb821247aa37dc6d30df537162fd8dc491631cb445850978c6a425a826c28720994d4e318847504be4d2e9a580b10042008c11e80d708a54d462f784f4a69f05bc2b6534d82de15ac3678346a697030c062823d006e114a9a4c4a7268f0a2c06c5345894614049015343896a16ca9a0c33d073940fe3a4903ea67f21bc37c533d83b6083a99dc2d506254ce632b9272a66f0a0410a5333843649cc994c8350f354c7e0ed8212a63b20bc00883e8a62b193c2f152fd8d82137a964c69d0d6e1bf2961c6cf062d1cee167834287db0e8c1f6468d89420a2c31b868c89eb13d439d526b83b249aa4fbc9f706920d3450252b187964a72656d233195a19443278c9e995b48cc6958655195948ce323864b0c9232828ffc529098e13e27a0cf411ead456637886ef0809428e1a3825721052a461e583c91521424e63583c71955423642f869aa0f7011c8304f8984ae3e160ee81f09f071b441d88f398bb600e279bc5750a6e4b5a79ac7330d593bf61d2845708793b8e1a383809d7717fc88d4e0983c64232702c65d0bba112c31d4e01857a198c1624df38b12374e39888d49b970b34971468b837a0dfa344c68901ae1a2a6e2c6c50d96432414082109b8701440564dbb8832118c02080e109160e8c6dd93030fca1f9c3ef8807079e14e425f4dbb8832118c02080e10a5614bc1e79233097d06ae04080fd0356438a6c7c52b0a5e14cc667495781e647824a2c76500f20314465c0230801231632a85e28ab31b6c2e691110df10f6632a904a83f717bc97e412580ca1564462812503f6105c20a8f3483f701940318da90826369a092c06500c623142ac81251b3210540328efe824b07ec0a681248787162c0cf412580c6231403283c31b4e04944ca43c3918a363c2ac840b11961c2c1e18559118a232c20583d920f61ca2465c065128a104420a8f2a918b156403488cb12ae10446dd88c492af232c0fd814112ad36ee0a081fa9b6f193c34c43c3878618826d6c70b0c411d163a286fc9b5744ac3d292c69b3720b43eb4d918d8e1b3c18d4d8f83f6266608a812692d70a7c1a7838c8ab307ec4b58999022a15624ccc1fb029a25aa092c5a90249263e2c1848092ff1d5404941258b5e04920c0c18112fd262e04181d90e7925fe06e809487b300ac00d83d892d7018c03481fb00ca36940a08db892af01a403189499b6e36f42068db8918f01fc13680df0ed107ee46388cb00d2018c0fd8de11bbe10346f1494580ca018c6d18941881a369a49fc8730df924ee0328063035206cc6cc49338bde26b2480c9010ed124961119038923b1d2437e490380d2019436586c50a452406413859491fb1b3c364852291f71b7437b48f1819e)))) (q (q (ReplayFast.packedGroup 6 0x333c2bb8c82993315d42bd8c98aae350bc668857b19355536046954caadf07041a1556d82d604740ce556b8aea2adaab4d50f21bd559e2ba85b8aacb04740b6819ca9db05b4a76556384fe08fa86fc4cd21bd555e06b9556aac309fc142863caabf012c03c555d836e04e27edcfdb1ed9556e14d821ea1c3034c870555986922bd2aabc0c50579467e020919eaaab07741205553859e0b9aaa8c0711bf555361d780389d5755347628d95028e3aaaaa7c58524615536aa58da9029a3c02aa5c141028636faaa4c2890485551e3138226aa8b0c5c18981bd027150c61a79430aa8737947e682171f5155061468210aa7f04740b68198aa7b0a44349553b8946100a0b2c16503315476a8e8b50aa732fc41ab8ba2a70f1b4c9c35537859a437a83bc44908f5407683b83109fbb3e5480e83851fb954d62c5844b08f554ce2c284d502da54cca1e856eaa671614a7d856b08a605b4839553182d215aaa83d5071dc154be1a5834f176154b6377950f0da154ae1ab8beaaa53196412a5527875a545aa92c1d12249548e53a8a8306ae2a3aa90c3172a3f0434368551d9a82088c5f8551b8de24df2a8cc11d0071545e16882d30071543e16b950ea9e3019c06794f0aa2b0be436855138a1613fc3685511899a53eaa87c2d9007154361478210aa171ad426f54df9fca16c47b7543782da15baa17c5750aee3212613c35706924daa60fd4df183d305ea85853f286d2fee367831297ef2fdc5fd8c170a6a309a5fbd42f0a7614dc5fb550b98ea33bc29a8d24aa0f541c79255099fce3f341c28f76aa0f050c6f84c4b8a72312aa82c0ab1169540e5c28bd120723062a80c58502d215baa7fc349066d53f62c4925c820b041408386d08b8f162c2e354fb8b0a15a2a7cc58507c153de5d0835717dd53d6085851ea9e71c2c7f847a183b21e8268bcac903fa345aa78c065019a0df418854ef813e066aa76c4d50ad553ae3288eb0a3770dac8dd54e982ce0d12a73c65f29cb162490554e3813e0ad41334bf5a9c614f45fa54e3981614c45f94c1f983e305aa6fc53f29bd2fd62958bf4a9c3162429287350b91537e2998c0aa9bb33ac2958d04983f14ac60f54db8a7e2cb2a6cc5470a7e3152a6bc53f0a662c82795d4d71e555356a6a94d78a7a14ac62e54d598aa14c46624f2b998614c46294f27a432486a6d1cf2b1b46105479351cb8a3e472c28c54d382de15baa68c0c301820dfaa67c6df29214f06324857b2781533641a92b0a9971c3c67454c98b1a42462639090a4971524925529f8b324a7aa63c72d0a961722a62c5890b91170e2a585c2a143059c85054c3a8ea0952a60c7310b121ca2a5fc323073552f63fa8804a9771624a5cc72d0a9e1722a5bc52d197552d6399909d073d52ce37686d11e73176479c54b1a81e00e2a57c16f068552b636f94a8a95700dc0f854a98b9e1924825493f927e1792a53c52d0a6e2c824aac95510d552960b7929f0b4a49a2a48c6492921528e3308484a9431ea43e8549f899e17649ff549d87964ed4958549b899e4a1aa4cc6570c922d22a4bc7332371525688e84be8ea71f6c3a9493f907224faa47d48f0df936ae1358daaa7831b5438793c0a927195c3248b26a9231bdca47c86d25d720d4975548d87923122621c3cb0792310a3cfc83d0f3e40d2a45c071043d4fc632483c90a7a4fc2846c6490546423497543c3814e0f0aa44c837254d510ea218d22a90f0b74a0554858b1651eaa41c83925d552061e48c84a8ff014c8b5547d869e50e2a0ad4150c8e19343248b3ea8f719841f054798b9e18aa965d2cb28154a76387906f253951de12994758f5e20f2432c8650d3951ce096807102b216e4418c77510615186a308386a5db219c2e792ec968f0a8c5a354718baa1b8c335946f83fa17ca63cca2f18f151b65be812d19754e9636a93a4a8d74e2c2f4546987964fc2a33c1150a4a1382a32c4b308d1312e2a1852f1895315e29e852b18ad518e06285a6a88f05bca23546186f61f52a2fc35524355156a2a824ca8bb0a6c81a545b85464b22a2cc10d0275515e1aa94558442486a57bc2a315ed4f461a781d127a21c82a29c221049d514614e869aa89f133c368544d896a512e14e92c8a8930c7c8595447859e420a934c34724d20d0aa22c29f0d35216e41f885a992f15ec64b54438cd63462a20c4b5210d50fe3878d40a87b127c229543b8e1e2132a0dc1dd283550e60e8838ca42f485c37c543799a2150462a54358a8a3342a19c29d049950bea178c0ca8630a6c1c3542f8a822fca850c0c7214150b6222847aa857127c2d340258112009480d5429a83e0d02a13c6df0db62e6aa12c27f284703c4160501b86860d14045941e9f03022404583449efb3df480d85b11f013df62d685ab1ef93f6e2d78fdaa8433dfc80c85af2039507e16d82dd0071507606b80c50581506e13f823ca12f0d0484b86d0a143034c0e090a0a8331b3c8415415a82a194c3278b3ca82f1b7c5cf54159a56195c5a354138392061a9b0c57926c15046527865713c1503e37785db0da15036038815aa8131b2c3639408a8170d1c1a1828904795026106860ea4431b4c91054078d9a0d02a02d0490ded500e6138579141d500636d8caaa7ff1bb436853fd8c9219344ee53df8c924f7a9fdc2d506e60d029fcd3f90aee15e451153f99922) (ReplayFast.packedGroup 6 0x7244e349cd9512071c4e64a2da5fe0362087c10f02ed285eb4c8a2d0a7a285ab4cc5310a562852b4bcb8517a20d5c60c569597aa2e241ab8c2093eb2ff41a8834913e95a4e3888bb28307060c4be4d9b83a2366c2da56918afa15fc63e568f8f5a0942b46c08d01164692b45c4b50b715a26263852909c1429681e90a520715a1e043808b22455a16046808b01124bfc2b887270d961902496c725114523b649688ecad07160439456818cbe25bab3fc66520a54a5e3299296a5e3021c04592f0acfb3dbc0a38f16acf303240639678a37b022c04491bcacf7169c2c0856eacf346241be48ad81960324046808b115959de3f383eaaceb1fb4b175189811602248c45673899a15c2b38c66307c159be387864b0afe2132780cf010e163be2ac2c03509a64814a02d5850ad12816606857914094d56a029354acdb28e42ba8a4aacd759a41179428acd300e40ba901aaccf11142cd8568a6834d0413356658e1e191c9105663aaa6014ca3756618c9e1a6aa3ac65704aa51d42f1565fa0fe0e7ab2ec2910c79412682485e6a54b16642df4e35921e226a421c64f254911be32a846f1c6a17a23a5c74b1085596e33492228407005c10156598b9a453294ec6492539595e36f911689bb1514664404380861372b2ac6ef0635594e1118336aca34e741fd8620a8df08cc11c81f0a75f1b8ca3752178baa19ac90b5097867e158c84b4e298cd64ebc714564f854659361ab964b8e220d2482a54f5a9ea472ab24c50120d555e61a59578a9e753cc8125647a4ae4d8a183c6d10c1e43241835645845e0d1a183c28d060e083ab21c34f070d546ea8d8038ac8311349a7556f837655baad6c1fd2b5958f602d963cac7f039407480ed1b7958f602e80611b4958ee2d781d4ab0f0114ac353cfa79e0d1ab1cc6df0df158de32f8233068a0d0436685650c8158d6253932eaae7175cab956338206041c2b54cfd8cfe47ea670ccfd0a563382b18c449077d2fee3638bfaa6a312649a8562f834e03ac3b4562d8516090ab15c6e303fa5692b14d03906ae1d32b13c6d70afa2132b12c02300ed1ade35b869cac47189c4a3562185ca0e7a997c2910d1d3c569978153028e3c7a6cecd9d02a6051c78a4d9d9b3a05246ed561f83d208eab0ec1b9067a478a8b1c1e322c5586e0f4908eac331bd431056178bf61b42199c2cb066558568ab921aab0b06ec0bb4e9f837e04f26c4ce9f2b0a362271dc083010238eab09c1411c2d584632f94fca8431cb42e44f7d9efa5082b07c9ed139a07f4523560d83c60a1c107560b8202443c09b5609a67a0124b03c0c320c55706ae08215021a58160698136aabb0424aae5603893a0ed42045601a2d657fe166831d00a60b9a903d20707d6004400b8796abfb57f461481c9142157f60e881c714991486142914b0a4146ce20991b2abf70ebca1e55f98936123c2d955f7893619f2afac05d00be0bcaaf9c44d240957c6080813aabdf06f409e55ed8b3616faad3c53f2b4d1d263a488faabd7122426055e98af222f2af3c57d0232139a96bc64f0daa4b5c35986b1054d57968f58522abc74f3427355e18d9e1b2428e4b2b965614e459c55df8a8a14fc591526f8cba49ba9d7c4570d311a069d786810c7557761b88396abb70d540f98312abb311442b455d78cd24da2aeac4d10a3d574e18e90b2aba30d3442655cf856e5736399839ca41f0b2c2bc834d241e0d5c3c091030665572e02b954ca5db1b5497655c980ca406c0848038995f34b432a8caeab8f08dc1159446ab8b198433282bea2cb03b48b2476380b61d8aae1c73b0d4e1a8414586370942090c01b90ad08a557068648212ab7f181c8e85303892e4c0aadec48b09de4c0a11fc491074e0fa20f5c23f047607ac31d44dd8746103c26e83cea6b318dc9ac4e9f829a051c74f47ef8f7e1fbaaddcfa905d63f9aadcc0e500e54c961ac83869d8f175c9114ead80ca4c94adc8ec7028e3ab2adcc143029a3c0aadbd0dd041156d678b84f31fc156ce2bb884ca64f3c849938de6ab633fac2f78fe0ab5f10ec31d53438c6e114a07fc577268503e607f80f909c156b616582eea0df41bc46250858aea14dc84246b78d6e1be2ad5c06700ca56a636686c5062d569e2be92209bc3371c2f78de0ab4b0b2c1ab82eeab470b5490f55a190da1efc467559f8dde4c4aaced2230466501a911c65f24454d861a89360a6e3161c9b855658b0a5592ab9c65b2ae5171e05585c6a973161ca5c54d38b0a534aa3cc64928f147f639a8eb29c97197472540dd81ba47f290ac577242955de2c09576a9db1614a76533180ba4cc2798c2db068111fe36a8f3088fb11fc393847cab3701243e753f38daa4fca96ac6d525a9566615a82af01b1565e41a85e8ab2b1f3433e559385464152ac8c2d305cd445e88b86f8ab1f072c2bc85b4ab1b0224046856eab1704cc18b551baa1e546aac4c2ff0da146fe1ab8386804b022404580c7019246fc012558781de02c2002c0df000947d62c291f4ab0b05340a08d9cab071b343628314a3eb53ec2b791f503760362a9cd539187d560601c816b2035513e378944e9933067c0cd811d193155fe1669286aafb0c14368557b8d065584356557984460932abbc59924d94cb63b68db3265a362aabac7110e1e2faaab9c67f0c794df6376937c9933022401c4c839932)) (q (ReplayFast.packedGroup 6 0x3670781a11aea003470c81bd1c16214470e80c10292388c2168764801b3884b6e9625034235d470788511c3a0354060800d1c165bf4216850911950036b878e111c425b7413c88511c3a003427497110292388a0d0ce0f0342020470681b72e350686b878e112e3e0682445c80d097d06864288e1d0406389c2ff8e212dba5894b878e1103421d7c10b8e151c2e40dc352842b11155c962848e0aadbb03ac70756258bd6214470e96dd1aea10bcb12572184ae08f2b12c8511c3a0354060962508055b762f588511c3a3884b878e1100be068406a97212dba100c93183ad1c3e021494c9037228a1a54b945721ae1e3844b8fc2792e3e3862b6ed6dd206d5c368e88e1aadbb21442158e1c90a33884b878e1100be068406a80d309165c3470581bd036e06fc70c8e0d1c4a383c13c808101d643fc3f397211aea105482b86952dba5cac2758e232e5a389cb928850ae5b5c841018d74ae575c3c708970d1c1606f470c8279034206dc70680811c42383c07581bf1c4a017cb908d75082a415c34a96fd2e5336b470b57258bd61a42b6ed70f1c225c3470581bd1c3209e40d081b71c1a02047108e0f01d606fc712805f2e4235d420a90570d2a122c87f87e701aa034cb6e5721ae4a5c82b93c40d23615c96710848b2e1a382c0db8e0d01020684b878e1100be383c07581bd1c3209e487f87e7037e389406a80d30816415c34a84371c4613acb6ec3ef258217acb6e570d9c1e051cb868d74ae470524707572181821d92b8fc1bd2e3b383cb8dc1471c1558a61a49628ae2f090c1938162ae1f5c3cb8b8e0b2e1b0304b868e0eae33181c10857179c165c567079713828e35d2b88c0d5018210b4465c8cb00ed5c3e0698e1706024cf2b86c1490eca10dc71156fda06e433e8678d74a60713ac981859510461fa2101c203206f388c0a98e0e8407383c06981471c16385c1018e1106020854b7e820f0c0a13fc864420381aa5bbc0a38e0b1c2e1c2cb868e1d01c6068402d81bd1c3209f40db8e0d010243fc3c987e7206e080c274855708162146218885107d5080e96083f100e2080ab86c42b0a12155a81bc5eb0bde40dc70e570b89e60fbab84c6971c415c1e2f592ceae0b095c1605703894a1022b80c49f1c495bfe20a80e709160184140955d1c1a020496785eb0c020fac71387e72dfa0c2c70c827d035a43fab7ec20f006604eab7dc489074a10fa817d02f1c41214e1968162825f389c34b848f01da17ac13480d709d20fec4298e0b00ba06c40068e11050e384cb6692c6801b06c402e82eb001a43fc3b5879300260822006c00d001e04ba429c3fd10a55be603b8d74aa3f042ca8f56f7828e5bd609b8e0aade713a4279813eade3144c7125057891a415ab77c48f1c415bb60e086372cf55bae3118242add3018c07980d8adcf069c137882eadcb38341938176adbf020c13a90fea513385c1808e10a50b0ec4944407badb203ac1d380610912021403196df1c2a458c03d87f7100e43fc0d381a9034a068c70c8e251c16383408492852d4644dc71152858112122434a86971c4e41a494296e38c46110ab6fd6df1c4a416494c8e1b01e603ac244895720c6388c00f91b3100e1f9c11f95bd09d2382cb70c1bf02715b7e82c929901d612242d784bf100e1f9c11f84eb12ae388ab6ec6911c4d01ee3f3823f09d201ec0d281a31c165574706407ba2c60184042848901d620bc40183a70fce0fac2f5910901d6122471191b32d464a6434a8697086a01ec71396db81860314348516384d209ac13682711c2638448b18e26adb3103470d804b081601e2b6bc38f1c2d04fe09f8e0a90a30e8c70d458f81ce01ca123c46d1c22076c07687f3100621443f388250932018420a84c3048e17ac96892c51c260a349638e190362382c10983ab8602385a123c4150932218c8a383ef048e387c2c783ab1c491e9e13b82270f4e19da98dc27f26355b5617d8e16ada70e9c1d28e1d1c3610a403d48ef810623bab68ce2108db17bc24c80ed0d2e4d446ba91091c46383cb518413100e1f9c1f583ef074e091c2758e1f08da38929a8c0ed04f6085c20a9350ad9f122c7104dab81da38824adc8251015000e001800f12b511b60d185651c190eae2b296c6848f0044138869701da122c0308769228a20343e684c30cf215dc1d383a30756005c00880ed091601846a38d490c9611b43fd87ff108a219c316824721e60d246d556cd904a19eab65c1bd027a141471184131c415b268f596c79c1a5b160d18e0e90a709f42478401080613a428985090bd6389471181b50cf640bc4118852ad8717bc1d1849907e13cee2fe8f3aad83109c75d5025ad8237ec20a9024ad8310342088e02ad7f42ccb5ec05302415aee32b8655163d5ae629f8545198d5ade61a8be906ae2e6ab5acb9918660d5c5f356b38a0e13f436856b1960e2ba41ab8af49e073bfc2d58f02ad5f3ddc6d9814b1df15ab681e8b98abbf17342fa4e9d829605440a98e9c9657577c59556ab8a2e1b42b54d50f249d5a9e378851caa631614a9847418e82377a773d2991dcd3baeb538eeb08ba3882b53c46308ae387ab52c60f0c395a8e24585b10826130ab50c05707bd5a7e22b95eb0c4e5a7640287f5087d5a6e1748870abd7115caf5528f84ee4a3ab4cc34703720d02544c6cd0c6a3b8a4e6c9cd03a2) (q (ReplayFast.packedGroup 6 0x121c06283eb10c601da220c1091c1a020405a84870756384402f80bb21de1da43fc87a31c4e43fc3f380c501ee007c0198e1f0882090c19393571c4a128c70e8e210bde0e9c8a383eb00ef35d420580768883387c2438081016a017c3b487f90c46121c01a801f088611041d383a508aa387470d842707b51e8e24380f70066129425384a11c3a389470f9357074e585a3d0c3ab1c22017c0848e0d0102042c05a80f700660d540d687a323a64b0487787a1090e129425384a10ed238747128e1f0ff24d5c1d3832d205e110a3d0c7a3021a042c79d92c121de1e8c8e981091c1a06b41aa83ab1c22043408580f7006a00cc95f930d1c3e1e84b0988531c254c3601a87a32d564c3470e91d30212383404080b5035a0eac708805f0216043495f87690ff20e9cb718692ad571e8c8e981091c1a020405a81ad0756384402f80350216043495f87690ff24b04877835501ee00cc71296ab1c3e4d5c1968e132c2618d431186d108860e9c70e85172e055aae70687a12bef114c2c1856a8f43017c31186370f42384a95fd5f71c4a125c2498e1d1c3e5c0c95f96aaabef4c34b678e1ca61b144cb8152c18f46474c0848e0d035a0eac708805f0102043408580b501764b047128e210916122470e8e1f0a261824b0152c1891a38823d1c7a323a75b74710502f8c46584c70947a39c4e042470681ad0756384402f8081016a1e8c95780bb21fe208c3f391d309d240bc70e85ef2d864b041f88e1b0816005c3cb955f00e235d2817c4e9021238340d685130a1238948178e22a3a704247068081016a06b41d58e1100be4abc3b487f90ece209486e803523a6389498685ef1c3a580c2028e1f084e388477e8e1aa61b0d541d58e110216042405a8033001a57dc31196131c2649ac174813ca3a74abc01a91d31c3a3a7c1d58e110bde017c0848e0d010202d40d6876721ba0d5400f803305d249ac70996d1261a3854a3792aca55f042c084849b093212547128e1d1c3e4204b0147a3801a1e8c37686ef02791e8e0848e0d035a0d541d58e11021a042c00f80330da2175cb098e1303b20cb43d18225a55e08923d1c0f70f4643bc0b156138686090a1d5c3ab2c25585e22183272dd5083e006813d0dda585a05ac20f1c4e02d430080b504d200cc108420f816a09a4019820f04fa3864b6a80b4ac2700cc107423d882a5b646ba40b584d2009c0168033001a384413d826d04e6389c70a8e132c2602d411e91550d1d02d670882731c2609e470c96fd067a00d40168027003e507cb09827b1c4e00cc31a80b51c4a02e4268937f0a2a044a05cc4d52dd902d670882731c2609ec71386371c3e188c13c8e192dfa0cf4706832704da3854006802d04d2584cb748d751c1e388405c80b501ee16bc9ab877f0ff2209c22184410b220e9c94c84e91c3a480cb7fc1531c455bf6708826d1c2a003401682692c2609e470c802701b209cc7098033211e0ad491a56139c2209cc709826d1c2a09e470c827b1c4e09a4019800d2dfa0e041be824305b2383c1c786352a420c34b098e0aadfb09ec71384a11c3e129470e83a7094e389401382731c2609b470a82791c3202e407b8035003e00b4193941f067a38349ab877f0ff2110c31190a2a3ab47549ab52bf894218cc95f56f9836a5b2417e8e18a81f003409c41e780b601a42d58525091a5b74006882f1006551c17a808d076a127448084e90812079c09e85f9003e1354a9641e780b616acb6e800d120213b40f2c1391c15078ea0781e503ce5acc71181e3006e0084b7c8403085e35d426690c90a2e0bd2b4ec48f1c3e3bacaa38627074a5a72b7cce271c26031424e83f91c3e190c31396f92d37107c637540f806e1024b019703080a387c71384a31c4a121ca0756778352415aa07c42b085e109c7118d751c364a642d583a5110a20143fa843f03ba189c70954098d524ba216bc2d72812503ab24c48f04fa43fab12ce19034e383aadcc4990bde0faa981c2172b71262e2d781a91c3a122c21b93031c4510b670d8e1d0746122c030808d08165b74006849f1316389c707842d00c603ccb74915122ae0a0c7088e131c3217bc0d396772dbd10b6046898b1c4e383c70e8e1b081635d421c96250bd610b2b12c3a3091601841f581470fda385c70585052dfe3a7caae8e1105fa383413d8e19010258ba4c5c49f1c3a386c00682852dd210e470786a5001a127c14296e91aea262c0a38e0b00ca141489b8e9f003e00d408685f72a59262e01e83a309160184b6e868d231e384c70c8083034e09d43b081471c164b3c89b8e1101ee262aabec2d9021a55f2aa3d6dd1c3e3bac24484bea4eb49d4944c1a91c1d49d624c8277010649d4944842d8bde10b2944c08304ee126493a80612dba1d9c86e87690fda1054006970b07de382c27492cf1c225a6c09e527580c25b743b390dd0ed21fb420a800d0bd6218cb8583ef002e382c274813d05d2082494450cf85020b04245849f0406387c8a387eb104a095c70982771197189c33e485184ee551a101c5eb040610b69678e10840717ac2f792751c4d06fe25f81a1900a1fd477e400da19e003471088511c3a035420d8e1b23a217fc1018e26801b3884006848d1c4a06fc7058e0f2e26388400684891c3e123471288511c3a0684711842d2c910686710800d091a38940df97231c15) (ReplayFast.packedGroup 6 0x383c70f807b09e23872236c3631c2a11b41b18e1520b2386c0798e0f13161d92304c017281d13c61b18e1508db03cc86c4363802e00341b18e1d1c2e10bc3b28945026e01e4062850f05f2008c444436386c6386c1f8c04b23390d8e24591631c1e5b7400b840d07460fc489b8e250b5e0d8a1f8c3a3081a383c24591632dba388c2d883639c2e01847078017001a04e409b90db09d20ba470c83e9070a1fa43f3878d0f9643fc0ea8363010205e4b72423d891610348bf40739c3a384413680612dba121c0628017001a11b471384a1094e387c7128085074e08f49448767105e43fc86e874f0fce0fa4b7984eb05d2388c03991e11ae9078e0f1971887d70fac1f884a31c2a13c420485f18a260bd22f6d6dd051a0a1c1478e191c26389c0d880832c9113c61f88e23083e5b7401b83a1075a0ed470d8e1f09124b44a868e131c4e1a5cb4f43f188564a021f5d3370757383c1bbce1706025c6a05cc26d002e00343a8879301720bd41748136834b085c1368dab00b617ac00181a5105d0cbe09c813709fe142ca8a432b851e1804889423f875a5b02107c1a92575005e00b8e0b003e083c6ba8e0f029241f471142258c6e58b2107c0172e39081e8a38e1e83f738842468e24834b123c2ff8e26816b159470f4073816a01ca05cc217260602d6003820080ef0694707402d8a020bd200bc02d002e389c1478e110516384c0ec801f021238341488e19065a02e407b803302c61df43d28224802f02e401681091c1a0204086810b016a005c70a828100ee081c0fd90751c3907ee708805f093207ea103c02d002e38541408e1100be02e40848e0d010202d403b92af03f7474c3b040778212383401680171c2a0a0c70c827f1c260cb405c80f70ef2058a00bc0171c22385c085810d00660c041078212802f00b4061801f002e085cb688d7510d2387200bcdab005a01dc712849b002e35d4b688e1d0186436200bc0b900be04247068081016a43fc3f3876721ba003411f8e1d0bde07ec103801705d20fc4274813c847f02e40848e0d010202d401680d7021a042c01a823f0816222211fc75f0ec617ac01e970c80ef5bbc02f8dab017200b40848e0d0102043408580b5006a1d9c3da90dd00ee38647079709110101de06b82891c2607640fd80771c3902e608496c680ef144c83a8408805b383c05c8e272dde042470681a3047e02e4713832b005a009c006807701b2036c1d58e1100be020405a80f7006602ec3b390ef104a23bc33e8e130c465c5a11fc32f1c3a08fc70f807702123834040810b016a00d42f5960308061424840840b23a210bc7118e251c3638840f38d74865f08fc70f80b91c4e0cac0168027001a01dc06c80db0f4238641d58e1100be04247068081021a02d401a85ef0932383c0d1876707d62094afb86230cf90c364118596847f02e47138495005a009c006807701b2036c3d08e190756384402f81091c1a020408580b501ee08fc70e830d026642041c08e25064e06bc8739356861b08fc70e80b91c4e125421d832b005a009c006807701b2036c3d08e19075638440848e0d021a02d407b8035081217ac1bb967b1c4908fe05c8e27075638442f784f081730cac00687a11c320eac7088109021a042c01a85ed0be2387c30480b9257e1b4431a8a891c260ba409990d30f221fd419740b980ee18243488695001a042408587a11c3217b4195802d004e036406d8e0d016a03dc186823f07020dfc1938383213a385415687b30ef24d5c7128515017118260068109021604343d08e190bda17c470f85eb0c1213c470e45f18c6618dc11f86d08bdb01dc3d08e19021a042c79d953c89e30cac0168027001a01dc06c80db0f4238641d58e110212383405a80f709220ddc71296c507d70204103920705d25b2a1bbc05f010206bc10380bb05d243bc8ea432f8c46175c2219703074e3872195c02d004e003403b80d90f4238641d58e11021a042c01a832b1c3a22242178d75042e0cba195c02d004e003403b80d90f4238641d58e110656389cb68832f9c2a385c17e838f29a10cae1d58e1100ee04340858f3b0656384c34886930d4a18dc70a8e211c3e085c6ba807b1c1d0cae084810b0f423864110800d1dc60bf470b423f861a3b8a03bc7a11c320eac708805f02123834040810b016a03dc00f8d471a92121c8e983eb1c26189470e83771c4e129c2508e211c4a387c0d7823d074e02ec87f876921de1f9c3fc935702c201dc11f8443087a0cac19785ed0be213c21bbd6d11c2a385c1a383768c4b18941d58e1123a60fac70981d9090e03143d08e1900be04247068081016a03dc251849d094a389470f8e27035e189c3b4877b0ff20c9c43f96d31aea085c70b83771c291896084810d0c4a3874251849d0ae1189671083ab1c22474c1f58e1303b2121c02f81091c1a020405a80f71a8e35243d18e27094e12847128e1f035e08f41d380bb21fe1da43cb90ef0fce1fe42f685f126ae058411f8443087a0cac19784f189e2189482847a383b2121c0848e0d016a007c0fd85ef0f3223bc3f681af00ee38941d38441893e387a1f5c7a11c320fac70b82fd2d910fae24380c50f4238641d58e1100be04247068081016a02ec3b3876921de20943fc87a31c4e110424e8e1d0bde5b4470a83eb0c4619dc34a96d705890fae019972080ef))))) (q (q (q (ReplayFast.packedGroup 6 0x46443c984e9027e08020d8c48b00f635d420a820303c638441368217002e00340d88e0b03ce08043cc90eb0e9e4c0c004813909d2476a0f3c1b10be1078e101807b1aea078c134828f1c4e3884247869703ce3874123827f0bd619ea13fc07b057a35d20f3c1e71c42078c1438e13051e389c06b82031b5601ec6ba95bf0c0e386c931846d1c3d079e0f18269050e384c0ed8e210106032403380171c2e079c70e828104fe181410341e780f635d430381e707d63892140ce1b00f635d470b81e31c420f8c1d1843905020af61d5931e850301ec6ba805b002e00342f585fb10c60cbc3f385ed1c1509fe03380171c2e076c98f8303040f0b7c94241e39c42080c03d8d7503c6387424592c50bd6180471382710d2e091c33d41e38c0e078c303800d094a444a101ce15040e080c7088607259d080e7108e15040e01a400682810406123c2448e271c3e0a1404680d884070af4140827f1c2609cc041807b1aea385c71096dd1c2a081c034820300b6003487f879324d60ba41958e27050a44d406c8329071e3e02195ce15040609fc70982731c425b7403d8d7500b60af404190ff0f2649ac1748281040e01a400b800d0656387c04680d905060d8e70c82eb2de90cae70a820304fe384c1398e212dba01ec6ba805b057a020c3b487cd11950af6140827f1c26076470b8e15040e01a4101800d016e5894141838f01b244d416282bd011a389c34a82451c3e189c3d3428184fe384c0ec827300f635d470b8e212dba3854103820300b6035c24384a3093a12947128e1f1c4e0a04b7c81b31c150a0631380830ed21d9c3e687a50cee214434a8245058109fe03d8d751c2e3884b6e8e15040e01a402d800d22ae09fc98d8f89094612742528695071e386c7128e1f1c4e383c70c841b010a09ec0d39056840f081c70e820300f635d40068e212dba105424583631c3e451c3f388070502384c045915722a23844195875f0d2a13047c4929886570194705807b1aea01dc44382790c650a0670e820300f635d471083631c3e451c3f590dd05020cac708827324d6189444385f185d25b24705432b9c3a080c03d8d751c420d8c70f91470fca1fd4103800d065621ec713428184420d8c70f8e1d00f635d47108415040e00342f88e111b8a0a04889832b22a2190c16286132c46389a2f8c20300f635d48a387e521e207641398887226a389cb128851050644f21b1ce1d1c42122c03d8d75082a5b74103820300b6005c006808d22a238441b185f10ebe384c16291350506389c70c96252dbe1f9c3c983ef10e213a409fc2e905d604fa3afc00d11a6455a2f8c207001a02348a88e111c3a080c2f88e27050a03640328e0b0c4a4d647094625891601ec6ba96dd00b6385c1c78e192c4a0bacb6f879324d517c6245807b1aea5b7402d8017001a385c1c78e0f1c32069c13f8e132dbe1e4c43882e92ded09fe13f970486c7081c006808d1c3a0d8c2aec2b7213a1106014801b03e10d8e3528e271c421aa4355872900f635d498d8e1324ea157471242079c3a080c03d8d7501ae121c2f88207226a0b147138e210d2a0d8c70892cf0c26110470f849f1c4a49d498d8e12888301ec6ba84152dba451c3f388072bd6130470d845507ad0d8e122848700f635d412b8e1324ea076422042078be2121c101807b1aea18947088e0f01c638841b18e27094e12841038e251c3e1f9c04292b90c675b5c70c436380f635d413d8e1704ae0e3c709962524ea221c1b1420780f635d425082071c4118962f882b7259e18047138e2100f635d48678e2524ea384c1d5960c8be3080c06b91c30582389c71086952aae18942f88e108c4b01ec6ba8415090e09ec70b838f1c1e38640d388871c3e127c712878f2d9a202a2f8d60110c111063d38e250c4e11021b2c4150b1d080e710820326365b7410191351c4e5c1c70885ef1c3a17ac1b292631c3e1254042827b00f635d470981d90c4e11b470d83ad23a21014a9d80d72aae389470082450c7e2144b4d87a51c464bdcb92446d892a106c1d291a12d3d0d9620597071c22080c89a8e2704f60034034842b084e388470d846d22ae0d947098e250106079a1b2c00d00d2455c709807b1aea388c2f583650be2580a1b2c6251c41080eb838e110bd6003410186950d4a0acc15b8e271c4209ec2f78e1d00d20d94205842b084e388c70d846d22ae0364709808d0c4b5a742d88e0e88db128c24e8e251c3e02140f34365adba0034b77838300f635d402d846d24c6128c70f8e25010a5b5c70c81b501761da43e587cd06ca19e494783270c46558c7094203ae0e38442f582032386389c2f78e1d0c3601ec6ba842b206d080eb838e110bd601ec6ba805b001a0abc71096dd0c4a080c70e8069084e386c01e82571c26020c13981d903ce389425180d9011200c40468e0d0812387c2898489074a06ac70541e7884e386c2158e23081601ec6ba928903cd080eb838e111c4209142f585ef0916080c713863304ae384a319ce252dba01ec6ba805b010609cc0ec96d71c3206d434487670c46450a312c5eb0c3513c68b08ada88db01a406c8031080510b6864821086c75c0470f40b58fe61ec203dc07b1c165c8c8848e2280f738843048e0f06c606a40d18e251c1a144c70e807b01690d8e30483631c2a4164278846d1c4a144c216905a89e3) (ReplayFast.packedGroup 6 0x40a699c93e9224940762b1851e8cef194433b501583a214e43704fb7811e4e4a7c4c2cb0dc93ca639a94c492ab255437b4f15a52a1be2779c57b27c90d8e36b83629c630f24aa84e278b9a4eba712c3530ca61cfa711c3512b2538869c585e29c3f15f408c8e1da07e5a22143c28720510a3e399828e9c37194ca194e199a76350c3358d409c2f59f46ee4e159ef63c8c0a38de89c27407409b4e118c92195c5804c57899a1b422edc5d70bb6090a626c53f1989312e320863b05161a42298cc4b18ae31342988cb89c1f16642e04e0da9be3f9a705c51f0202472a702c315062e0a342164e0185060b0406092769bff3d8478281471b8d37deb06921b068e0a346e8c1b906fd37362e684f49b8b19748294dab839621926c7c4cd248135d63978323120935260d886cb2be5056602e805b02b123ee29688fa9a8f449453e4c0b8a4e081a54cd09d2b992a4e30691a495231414aae498b89ca0f2ca4648ef8e66499a469c16f07011a9e253918f0ef654f2350c6a70d421ca2465c72f297d2236b538e3102664a82440c353069a2bca43fc0692a4d21ee36b925e90e337e422d8df690a723dc794480b9016214c55048698772100242fc02100660482429ca9310160f1454c4851823e047479c482580aa46aa405ca9115251fce231845d20291f8e22685512116263c366805123551ed638895d08f670d5c5fe47b1892610f21b2c36509163eda3d3c053009e06723d2c73f0d72178a3a5c107272118aead6874b275d0cc631592ef06611e8e8b4953d06811e86166957f29611e5e32a864b1a5d1e4e02680ae8f1b0b4c09d477d877210123bdc73124cd1de6afe8f768ecf1674a9845518cba1542120c037047609041458e048ec714dc91047618bbe06c23afc04900f11d46a6185e48e9f1c441a692208cef12d434c46338cc21cc482146258c924bb2304cdd10b5e37322f8c357038e595a2f6c6f9054644a22cac67f1d8d163e34191ae89eb0f2c46244dd8d72412a24ec725090911b6166924f03de04cc01c4443838e45ba212c6fd02aa1dcc43a43eba8c21a6a1b1c57d06c50eae14f964286ef152428d4363823248da195cd8f065614fc2a28cb8865f14fc26e432b9b1e33cc181cd8f0a72330a17acd110c9e348a15ed50d0c790ab60698210851f0adc1cc4287a04a106c6ff42818bba513a13fc64f0b9a1a6442f85e284db14042519178848f3c54b57420185aa0802103c4c7079615ec26f4201a47e0804a6942038cc2113467e4201aade50aa0fdc34f27e5079e32f82330c81079617f839106fd078e2ef8239036311348e441afacda15f42bc8cce834b1974332944682c71c94391847a827f1994a82412f9de605f471740b98e4a067a03dc1b9032d01de07591ce80e71994016c5830909005e344869109421902007c447001b19748fd40038006382c03d97148007000c06d807b1aea016c00b800d0c1213a47108e0f001e1f8c01696f702a60ddc70b8e231c220bf42848e191c3a069c13c8415263900b6710860909161234b788e1c802716bc2ca400f9006383c03d8d751c2e5bfc0018e0f1c42182406d80c5017e02f403d8d75002e003428484ff0a161414385832f1c3a41b471284150916081c2d784bf0f1e386c22a86952a8e18641de85d708a5001e29685371815000e001800700ee382a003c6090006001c70e807b1aea003c70581b3005a3892007c0071c3a01ec6ba8509206d000e7108073000e3874034820303c63844136807b1aea085c6d58017001a04fc70980031c3600f420d80b70ec61d3c042800f21d6387c100849d05d24a341b14003827e384c0458e2100e6001c70e80690406078c708826d00f635d410b8dab00b600341d6801321fe021470f849d251a036470c828b017217ac0978003081641aa05cc0071c3a021470f849d23a1004e09f8e13011638840038e1d00d2080c00680b90026100c94680d908023864145812e80271e4c03d8d7500b6080c6d5807303c6384413680071c3a127470f80850ec21de410b84a31c4a4aec3d88e21094a389c34b82ad0706035c09f8e13001a069470c837f246a0ba4193833d040238340098162834b080c0f18e1104da36ac03d8d7500b6001c70e849d1c3e085c2518e2525761ec471084a51c4e1a5c4408e0e827f388403980071c3a080c0f18e1104da01ec6ba82171b56016c04188ef258e43fc2f588250ea202dc70d83ad0172498c88d8e1f1c4e189c88240b980f635d410181e31c22085c7108751016e386c0038e1d0816109405c40b7807a106c2c7407380f635d403982f503f6001c70e93450a02386c710807b1aea00f405b80071c3a080c0f18e11042e122420d858f1c3e1d3c0d2960280e7001c70e8017001a04e428981fa800f38841f1820303c63844136807b1aea085c6d5800d26a201cc20a848b1c4e04fc709808b051603640328e0b00ee223402d90ff0ec646443c98007025a080209fc1e31c2201ec6ba8203042e09b42458dab082a13d42f593511c4e0f8c0398017027e386414881b100ee382c8e68089011a383470f81af074e389489b953d0172188c3fb84428363078c70881d90106122c03d8d75082a080c13682171b56016c00b800d21fe46443c984e9040204b40f2413f83c638440ec8083091601ec6ba8415040609b410b8dab00b6005c00681b121fe)) (q (ReplayFast.packedGroup 6 0x45406880cf098a1384271857b07821dac347908b12c11dae36586c7262e019403380631bfe01a430789331c2909e62c680270036049c090806500ce37e491f94f081f3163407c806900ce01946fc925081f3018c494939700ca091c2a4899503a236cc2ba8525284a049c08a922f0b72039c77c81b309d24c5c24b80671bfe033c066837f1c2e09e4175888f0dfa1dac43687bf01f1509648b89bea81f14fc4bc474180ca018c3a04917a056245c9cb540d8dce1c3248bc0cf0c2e02fc1628929019a019c032837f136e241c46c82a3122d5016a37921aa7d71cc435652eb8c924baa9f2c5510d9649029eec529119d4ee60338065064a0b34b2a53a38d9e3ccc9d0c239068d43ee1199247068a1b3416a81c121f6488a19fc6d1067e587a47cc6dd0dbe23e29c9c0d70701216ea38885b0d35242e328890aa5cb15f408c9688965f0d5cad692e527892c8ea538b2f0a522c8a9c8c7af22ad390e03f80851c854d2631d9348a6f70224817420f8b5e083a9bccb4f053630f2302d6090092418c06192c50dde02f430281db00c617ec171902e92b74d0c33dc95b0cf54dc624c83ee8cf7123c13886970cf54c76378851f11221b3c9af460583b6181498e517f85360a8c5a64cd98daa1b5c66c511d8dba45fa04bc48908b612fc88e8096a6c3020c03f80851ccd4d6637a832aa1fb0e8c87e4605a6b201240ed80630c0a17ec16f9063017a40ba9afd44f2a354d6617382cd2c114d5e80890131d0e456c80c50fd80c2126487e535189d63c6a9a4d35f04cd4d1e39185c8a05f1b44799c4d5268d1f2607686970f9123de8178f6a87770eecabf485391ee214c7998e32a68f134c01c4f3388c63cca9a2c66520bd2ae629485371571409e245848f0912409a98ec04926392a3656e8a6b053e2a324bfc97f0fc94d0e247869709854c76b038210a21f04048878138a61b491c85152a58b021cb495245c38e5a170a90bc6db242d4bde0f384a124454bbe3888bf0844f07641398226a58f197c2ef82310c7949b60a58f62a40308cc89151e58b0217128ecc4a12685456e89e920123c9441e045934886770204883420f891203ac107915a821f06e419d810e993b311463e83c91939473e8e78a009f9705c42d2926c9f7b133428e4ed989aa04820bfccef0a72349207dc379283e49a206ed50f2b110066065844f0ada15bc83486cb0c85001676c92ef2aa64c348f98f5301f6020485982e725ba0b4c0028fcb22024ab44308e7f1f7a3e9c0ec805f003204dc01fc0d3018206f48ec90e0803300fc032824503de545c1d080190eae03747ba400585ce0b4c98690b3000a3f940de8136800b0b9c16990b31db24bbcaa9930d23e63d4c96392f71cfe05fc0028fbd2c0a4aaa963c2e705a642cc9868ed903de04dc0609063258d4bde977804f25ee02b2986ced91e3a05047ba52efa5de01d498252ef9eea4bbc76c5303aaa642cc1bc52f79db203bc96352ef829a378a976c3d320454b1e6f1814d1ee94b0e041826b21fd3996041807f1cc948f69b0857924794b062bd83cb276a13d26e1c4811b8611ea58ecb1d194619645a04b1d8cae195458e4d2da9322d043268d2ca57f21a430752bb8cd2154295cc6d50c9e1ed2957c357238e58aa94ec6d525394a862a1940ca53312d434e5163949a14dc51d491d923a458a3a1c0e10e854a566c6814b1d454a3e74e814f1b0b05246c2528986fa0a0c9d152818ca2193c6525275845a18fa92fc133022548deb1c8b68a4231a1c8fd50ed8192543c876515d80ae45728e7d1cf142143b637890ed2d511d0e22d84890e85481e2bc93b8a3eb0d5c89f51e18af21ed28edcd4315c20a8c61f51d586ae0cca8e9ca3b0af233428e7c35713e5281e3668e04940b28142be8575140d470e67685751a4530969bc8c24a35f34fc3248d32a33b3b5c7b781411e2d427684e8c25038e292248cc12512314646a02856ea2ff1b7c5c450518ca65112779c6551de537166e29050a2d3125cb85516581d65a8a8b1c57527d545862249584a2af1934abc51518db6577a8a3c5812bd9433e24791648d03196c340481d8066433a0d6c579242100160d680048923124440e514388ae5bea89ec48b2e4d44d633290ac84b30964a1250b784b642da889c5812ccd0076018801ca20b1cb49b84cfd8cb633f271dc07f1c75372e3788dcaa1d7018cacd50e7899a47d286ec2d92a410c8619094f8a1b31924a3450d38cb251320d5c05d0355433e00f9532a0ef15eca4e50258ca6512a012c1452a95007600e8024a047160c83b50218cb655ea795d4d91e5538e62c3915288d715dc23547cf8b563f92249c63b0c8212949a3433980a61f3a144c49308ae16bc77e94bd11090a06032808b03ba040402980390512423c0de921906721e5414081389bfb06e4946439387261ca2145c28b0c6e48626fcc6c7258537d60da8e38850f0a1c81284170826103c6fc4287850e37d420e84191bf937d6810841f1be90a1e14390228e731ce47fb50c98e624f72146c28d042938862e685291c4142760e481d1141942062bb83cb0a6e591a83ec54526ea431a82cd37b0df9415e2bb968aa0a359fca2350438dc656b281fc665067e4e84a0f4ebb88563aea710ce21119d13de26386dd0a6e15d437b908510da21ac3df881b2d12050427b5037813e03d2817c6971ef5) (q (ReplayFast.packedGroup 6 0x6c46c40279ff23ea42f7900a80374e5c4df837d005215cc0688995017e009c00d89070a8a1bec43688750f7e20b44bc85830b0a02bc4b081211172072408c85b9113a000a02cd59710d900a606880290aaa0344014832b00b2019403180270036048475540699b66379c2d78de28053016406889950816009c00d84e9039e04840d583a905ce0fb4067802900d2019403181411b4d01a60318dbc8053009c00d812100c60e546e0848d127600a444c811911e900a603380631b5e01946cc80691b7200ac00d802905d607f46da83ef07220e3c3f687291b62231c6bc826503e10e562d78eac819f0fb40a683ed088201640e780650056009c00d812107520b9c1f680bf019e085c0a183951ded1106033806502863bd21f6c059039e0194013801b02420ea417380d1132a019c03183ed0882085c75685f50b5e3aa22fac02b019e02fc75c8395a8120e52220cecf1d6a16bc76643ed9b0e365c2d78d92875301a403288fc8357240c0d541cf8b1a01640688995117241f44df41ab8056019c032831d1bf254da093c1152ba5033609481b525a501661be8907019a0344220855509d20162037d267288d0166032806700c637fc0fa81fd03f24c5c0bc80d1132a102c02c84310e824c441d183ed09161f943f38755233e01bc0e781c5112501be093806500c63be46d98e4f00de01b40c781ab1e7d0336068837d088215542748525132a102c034806700ca033448189bf120e25e481e86df0aea21b4439886b10ea1efc42087b7105a229433495f9273a26b40fe88b70bea182477a8f650b7204a41d4830d0fd11826033806311ce051c30448e780ce019478585af1e0d229681e886b0f6e21cc420879d10da15d436f806900ca22940fe89ad0dda133429148a58f7e01a403288b7275e26b43768523098a229427048b780ce018c35e86bf09c20bcc0a081431b5d229603380650436050c0a68ef489f7197c31e40cd81a226541be84410a4a15542c684fb114a03344df48af85ca3622066c0cd120d229601582cf02de534c1a3827903364d4c2ddc3910e51033636f89790aea421481e8875105a00ac06780cd00ca018c1c089130b7648c41ca89b701fe0b944b08d8924f20a7447345bb8e2200ac322872324420e741a588e7056e59fc4db80ff12c10d8616581f906c20bba1d4d13d20de0ea426f444180ca018c12380d1132a16ec2a2853912ed0df6068802b00ca018c18e93130de2155412340d180561cd41be844111aa00ac3099369056e034406780cd017e009c00d85890b0e048405795d32b9e0e04900869286fb00ac1be831d06fa567c30c48a185ca465c8fb437d86fa241a44fc53f02324b0244ac735073d1ade14e86b689c715cc3da437d89c616341be85250a9226fc36f903d10d6206c4c3909112f10df61be940f137d0df61be85bb80ca018c91744e380561cd48f2437d819e02fc033806500c63a842a484e306fa26140968f051b3e085c78882c104c210c49a28e2f1e3a3c64231895c89c700ac39a80cf017e16ec1cf92e90e510df6292903d10da1efc2a4840b0056033c05f806700ca018c1be812d1e0a367c10b84311e2247f478e8f19058209849a28e2f08c6253a1bec8750ee621b43df806512ce2664271837d262d138e0948f21035205521bec5a900ca018c993849709c503e629588ce805703e4499870b137e03e4499870b11424ee41aa8525024a24a437e88770fb200ac1c5894b1252236415188a10c2626da015c01b005207c449481c7019e02fc0328063004e006c44f82c5005622540908d88805700ac499889f114a10c425d80d1114203e429286fd10e60dec45785d708a61b2c38593b9019e0334a69837c915f24a4499889f114203e438588d9064a1bbc03480670c1e19a44db89a511570a8cb3048a581f236b4499489f9142184c44f48a181f224cc385892924a211044a881c703a226546f98633114a22dc45788ab275622824a8c0f912661c2c4a889be92e316043bd49519266149449490bd251e45bc07c89330e160c94166806700ca0d5418d86f10a4a1bf443687bf24a225c42aa8633129e19544d2494f929e254497288a092e303e4499870b064a0b34033806506aa0c6c37885250dfa21b43df93dd115e260c9728970a7bb4f5c4d2528f92521c741a888af27ae22aa85ec0f912661c2c0339251088237cc4ca85250dfa21dc3ec8875105a0c94166892900ca1554378831b06aa42f42da858d1206437a48cc7250d59227e49481c7123237cc44f525181f224cc3858618926703e40328063126648be1728eaa926703e4032806305ca4a3c49950819b623bdc0a58f6ca0df122c1f444e38b2220843f391b107d213242714e15838e4daa499c06500c63a7448bcd99028a361a47cc65f0e5122ce36d86470cd63c5244ac895054622ca478c65521011d2629487490afa4f72447c6550b9a41ba3b5c34923a91a9e2aa8f768d1f56ec78f40f992f2018c03280f9264e009c00d81270242091c98b80671bfe245c49480cf019a1a3c70b837f1bf256acacf9537135a15542f785890d4e3852347c06700ca0d541888355120e0d5c4898279859e52ba07cc929284a009c00d8127024201940318247122e163407c85550b124ddc759827911e2385c347890706ae48fc489468f80ca018c123852511f21bdc43687bf024e) (ReplayFast.packedGroup 6 0x294c5a1809119492a7e2ba857b153d331e06094628f2f1e5c652452da96e331a1bacaa90a5a2aaa1b9c37306ea0362954c02325514d8e97296bea6bf557439d5335a8fe0b9a89cc2cd05fa44e409c53278b4e06ec2b7409d8b06263c2b4809d1d69254616a895106854c8605f819ea1530d440e390a8989b14cc62650ed8e2243b298ec5d721bd3c1eb5f885f02663c1a98bc4c706c54c4e2c085c88f433ad43d053118e1e34ba974c70f17c54b960808316a5af4374aa252bf86e20362947c3512c4d4a363a593fea50b133c6fc526f82060482928c835254d48fe16781ef248e05ac4a751e3879617a28eac16f059e09e41ca91bb838249a28dccba518e942f60f78038982f16049054ba596de18845d290bd1766287463486df0e6631542be91b9182e1d3c3228655215a31228dccc5518d214fc50e8c550dbe4d8c2be87bf0232139c1e586331891463e0ae95f29c2b1cc48aa4ba596de385485e89f5176631545fe8c170a5231748c791d50f8621bc5d2518f82ba55da70ad0bd1c2a2dba8aac5870b9138564fa87b3143a38545fe5111912a491493b81c123f9441e3249482a1db0d2c9f950bda17a18845b786df18d2315429f8733120623c462450e788a218ea85ecb6f0f66188436f81ab176631a462a8bfd069242f460b8c63207a15d443692210f824fcc32a8333161a31240ae90c38156162c0cd50bd8b121cc41a481ab24ce31bc324889d0af646e462450b58e6e414a84bc73507392e9637c86df16dd1a1e342868701b11ece84b8b5f212e1ecc5d2509797660d5c5b750919e4a37c40a38f7e926724cc8fd50858daa4532834c3b9111140fe32b93d08f3f1e7c99c502f894621a2815c5791d61406e1aa91949fdf20cc422947891ef23dc7ba4e7f83de39ee0f680389933059c64c48d19cfe234422d84571cf523467f784631cf900ae01588d108ae118c6c04e7f9cfe3ffc22e8ff09f130d5c0e890b51f11402e11196289ff306f42914f83aaba06627b2d1eb03313cfe032831a9e731b2c36792be9e674ce414d879e9e17071c814401b8036441a783c01b26393b3e00d937a9d9b006c8174eb580363cca756c01b26bd0ce600d83388033006c00c40dd80360372750c01b21d903ee00d80fa8927006c2494dfd803637f2717c01b207d2a4e00d8a9288db006c236474b80361d2a710c01b1e7137e600d94b290a3006c428488d803622323d0c01b0f412a6600d8a988b1f006c2c74dc180364a126dcc01b2b95369e00d966a9b2f006ca964d79803659a2516c01b145935ce00d937e9ae3006cb0a4d4f803650a264cc01b2b31284e00d9580937f006c87349b7803655324d6c01b2ad1269600d8c989333006c8dd49958036545a4c5c01b2a1d261e00d94b4930b006ca0f49838036406a4bcc01b1f0525de00d928c92cf006c8aa4961803641a206cc01b01b100e600d803892bb0d440e3838c92a3557418a494f8752488a4a5c3252aa524ee1e58a12926741ac307492985fa57ba489d1e30ad9241e11082931aa923c633090ac918b15ec1e588f10d661ad446e88c492073bcc9b148fd878212ea1f6c53f07d923d621d8cfc91cf33f430e48d98a7e0d8a463c58b24dd183630688be91734304a339448916f20dc35e85e4913b1b7c758460da72220f21f6cef32709062e048818a83571c3c63781ab0c1a113467e8c6b0b0631a432d908b078222741f08c75182e0fb244ec70f18de06ac306908b0782113467e8c6b0b063154634865b0e2a1c4c92d8c5d1c422272452c01b2be605d4920844d0cb60cf4549863f20d2203e04e898e8fd308cca0381e68c1b31546348c490e2a1aec35c860d143a13d441d88170232262a3f1c639068d1bee0488d4e8c1b1c3c63781ab0cb653e4a608c170ab6203a19fc2db04720d020d5c6fb0fd25a4c0d588a5067e158c39d433fad261c3c63786fb035631cc63488a50c1a1fa4b1b833f0d8a57cc32e921b212e1f8a19fd5f3089a47242a88237067e129c37386908c1b31d460b860c914b1c3c637865d089a160c4a69693275a490436591c9047211048458051131d227692e8c748587558407882c2913321c419e95f29127129c8b947e98fd2070437d870f18de5a4c0d58583089a1974438833d0ade45cc36384a70fc521c632e844d036218fc2eb918e8fd31becb49870f18de17d40d547418e0a1ca22fad2412c821b2c2fa41ab98d231546318c7318920f5c0d546fb8e82166437d94d50fd1203e6348c5518920f5c1e58d728fd331542cc8c5d0e5a1c3c63786b905f631241038c688e831bec39691e48df7315437d853f18e918262c286088df731d46398c690c1b1c5438b92d68c13006c0b79321247e047c9d141ab896a06aa2fac583089a06c4b0e856c8883006c79995d900710f6e1d783da87db1c4c35c911121850fae36883a9803618321cac1ef02490e4615183ea840f13d49c5820686fb0f2c5f942fb8cba42b20e7c52d210d06ae1e58d70824b006c9a6923f045e3cca068c2fb2c19033e279915a817f006c08f951880cf040409c4065aa3e04e2031c5d70cbe190c826939e805721c46be401b8056006c19181251296006c81580bf0056006c39789050c2a019c0328063266a37fa05fd397017e006c8158906817f04b400d8615135a23640338065101d02be1a6836280531ac435d92388037)))) (q (q (ReplayFast.packedGroup 6 0x56ae10b8fc4a94b1bd41928555288933c637a832503de554c0f6811d19e23c7e25d89b7027d33c637a83250cc6530416786df0dee21d4416886d0f7e5294aa9811d022a1bd42aa813b1e3e51b45ba968919e15566a678c32a47f48fc3b555278232295a014c1190afa00a4b13551baa96549a513ca27149d545ea8d8be2aa2b1b24a594aeb86920d3c5754ba795f20d2c5d35217a07a21d4416886d195a485caac951720ae54529cdd42b06ae465459b5217a7f232b444e4907a50657c40cc48b3a42e241c459523f82f6309a612cc250319291652281c72736308a7c4d189247d2e961a48f8891ff1bd45d2412591fe0492304c8ff0c110e5647f8394918b14dc462534381da4d0a952c54b25492cbe36d8b2e89bb1ac426e43038a8a0c0a009c48d0025485e3239216a36703ac8d9559b81d6566aacfc64f10f145862c19160903b00d440e4e438102390a66cc6d319b148a62ba92289ae326646b847a58daa1e92315c6e30c551d4632b87508be30d242f847638aea1d8a544c29115110d9620a83648c4b1c3c31244dd8e261372181c5a9060535e607496e680ef06a403b40138352004a670cf811af132f665e8ce0a367122c8d9559b835258eaac8cf812b9143662bd90d89b4f3e046d34d4f9f02353a612d09d0c9229140e3939b1849291650481d114892ea6af8959102752bb65768afb06962ea2576c34f06922bb2a8dc3490e3e1c745ed8c13118a495c47e8bba99e34624a8d8cf0ab330d3c1a48af094075664501835315f156661a7835113b150cea198a1106a62c1a580d59916020d4c5065599869e0d444f05593980a0d245dd4c1397960d246094badaaf62eb41a68a0cab130d245e85585986656061a48be69e731b1c79c557b86a20d244fe4a27944e240c51a557994a60d44619556987a6417a8ddc121006a040cb1991bb1b4d558e1e483c716e204b463b556194b22e7c61c85f117d54e2636686c90d9e0efc9c4860e96eb51b42bd8b75025a3222951c6d30b9e4a8c26b86c297032e442ba8b80aab330bc66b928f14a14b8697084cd1bf1554666585791469553666d857d14a5552e68f857519d1551e66d85751a2154ee22189dca96b00d41fe94b4aa6714942e4832aaa6354ac1c3552f99d2589c52c552d825a32faa93d57511395486a9089fb06a62bbaa90c34b069a2772518cb2506a628c29e4d3c913f60d445d5528d864a0b9c0f6928caa3f30bca8dc1d12a35307660e9689181d546e2da858d07294a36428928caa33511c5be551798060d445115515948a0d4461153c986920d3450445d98bb20fdc1e984d32c613a6e2a493c89557030474d4a9f953e2aac2bb8a9ca9bf47aca6f550f999a0b1e13082c6aa0b32d42bd8ceca9eb57bc1cd53c9899a16649e454f18a6614fc660549387821d229ffc5830cca121423d80a9014611149ff4ef9899a3be29ffc9991b4d2986530969127fd28de51b8a350af6289a51bc57d0afe31fa514ca29146d519e4e7857f15413be61fd86ed2bca59ca5c3c6dd0dbe2e1a727cf170296377251bcc810afe28da067cf791eea393c7b88f73019e3be2a26d21b2d320dfa9eec17327ba15b4367956ea7bb05cc2b753c3aade49a25dccbc70af62ee25bed44d27b92bfea498afe8a5b4f0c296492596fa33545928925181d501e29f8cdaa72f14fc6714affa72e28c2530d6911465282ea0394671411271e53089c7069e27124efcaff13be0d3c5054aff86a20d4c57f548782ea521aa6fd3a70a35530e6048357178152fe652857b19b52deea5f8b730af62dea5c7cb8f0aea2dfaa5fc5770aea2dc2a5ecc290aea3062a5bc03f0736070429154b5899e472aa59c6cf29e952c65ca8537170952be05f899505cd529ea979559160d2d4e0e081bd0a352a6606180c1018a0e0454c4ae396a60d3c1a48ae296a72d4c1a58ae4a93b526451d857b145552662be857f19094eee9dd857d0af6280aa49c57d0af6288aa19c3512865252e081894aa8670d3c4f3495b81da256a9efc64916953c9e81e88770fb221b4aba8387286607ecb584df5893637d26e8cf271ba2420a708ce1127be30b2a46c0530071520e3268d2ea82351fc17353fda7fa5042a3fd0d72d7951e635e85e293d70f2c60449e9a9262c943268cd49397272c5b8857f13d5272e2be857b13d127264e5857d139151a6601857f1411519e1a98afc945315f42bd8a2894c30d4c1a88a60a8c715f42ba8a4ca32316048c854619d6a05c4902544d86920d3c577544586f25ad47f35433986634bc5a18be72857088c852542982025b82a12c10502414ee60518480999b013c029819e99933ad42b44c93a772324c2bd8cc8992f325c66685771901325e2ba8c96a28f15248f4914708a5272e54e857f139527262bd89c8a68f1c9c9a3541f81a603041604ac78e1e2b6a561cac30aea2aba55ccac70aea2aca1bacab906e90af696882bc983727541a88a8e8a531c445e84007800e306c2948c0ca81f4ef413354098a6614fc65d5407869e0d444ee4cbd8a7e14cc65e53ff8af628929eecafd06962eaa9dcc5750aee31f29d5c6552b654af60ae92bc88cb119412853a3806e008c0f853978afe31ea9c8cb4506962fa2974c71125d13a6e2c281691d3507ae0f5863ea7170b3418e960106254e161b8828f863a0a3a88fc2cd223d4dfe89c8316a6f7) (q (ReplayFast.packedGroup 6 0x44320e1c577176902de0e180b70a7e33a20e1c1c3016e14fc5c241f58a7e50d20e1c0b70a7e52b466d40b7816e2e7c36f86f710ee1f6405b81c303ea2c044d0844306aa0d5c26584ab13fa4f1c57844cb8dea0c94aa9921b00a63e12221c443070e274414d89e083eb070c4d081f5016e55ecab044ab94fe17c44e841f59342070c36f80b70dea0c948c482cf2aa607bc09081030e760d542218a270b0646ea0e1c1c313421b7c37b88770fb202dc0fa84ab288e132ca959431168e0e1a265ca6915ae29fc14f91be895702dc36f86f710da21dc3ec89a1038612ac0fa8661288e2b6ca60951b0e363c9c14d8b4a895712ac0fa87a918f2132c5678b3d053650c41aa835728aa2f8a265d447145e3bcc58c8bbb06ae50c2255cab1164e511ca188357179507d6a239598838702dc4d086f5064a28240e181f519d212ac265864f1a5d132e05b8a091a7d12de567864f15ad12ae56d8d2f0dbe02ac33287630dee21dc3ec84ab096e34fc1519530896f02ac332918903de07b4a5795692c3112ae36f86f710ee1f6443688351326346c4c882a328b644cc1c38f15091e0d7425d962f07821f3443c867c83eb1b7c37b88770fb232b40fa8acf193e3354695857b0546227453e838683eb1b7c37b886d19d23bcc65841c3816e268436f86f70692070c2c580ab03ea1aac5f141f58dea0c9405b81f5015619941a4871f0e3a21b441a92570782417ca8b9553022a273c2f241f58156162c3558c1283871bd419280b70dbe1bdc504871d13420d2438f88770fb221cc3ce84f9159e26744cd8c9f19aa267c6958be30546516caa981c3096e12ac0f68115017e17b410f9239074207d40fc806d0996438a27cc71f0e3a02dc36f86f710da20d437a832509f23bccac99553022a179435e923889f302dc36f86f710da28bc38e89a110ee1f64435881b10e61e7441a86f5064a25cc4ba8c1319ca31fc167955303de0a8ca2d81ed017e070c81a8f150432087c25b84ab096617a42f283a119ba07d40fc806d0d7a4a3499890fd09f232fa504c0b7134237cc5048d1f03a24654613835504f22faa53ec35504f24ba2517cab11de62a8a504c0b71be6268436f86f710da0d24a8b89fba31247524e7c86d0f7e02dc35e84e119d11d8e3b186bb2451268605b8c38924b1934a4740b7816e1bf44368835117e2e62491c96b14d9070e1af81c307151f7e36484c58ab652ca0c5cd79231902de0c586f5064a02dc3ef94cf0dbe1bdc43b87d910da1c3c2628d330c8e2494556928f139d131636f86f710e6210443687bf0e1e28246078c2f1516248c08c857d0c8e51c42708eb1183a30ac262957723d24f2437682cf2aa605d49718338924b0a8c4ae8a528fbf533caac86df0dee21dc3ec87df124a561456982a32d6a0e1a492c9a12ab21f7ca6786df0dee21dc3ec86f5064a554c492811d023e2b4c151838706aa486c0ee8f1f1f0926863ef94cf2ab202dc36f86f710da1f044d089fb2cca2ee416583570ed64b4c0ae957716e927eea67958493434624167816f23aa420a492c6f5064a554c08a94cf016e1b7c37b886d0f7e1c7c66d9689253e33ea3efd4cf031634ca05bc6f5064a062c49280b70e1e533c5228f770c42186421b842b0862102c2f58db31eea3dcc7b8806d047a0e8c3f287df07a2115490b40b7939a3ddc3108619086e10c421585eb1b663dd47b88f73016e457c11e492583161bd431095590dbe1bdc436883513f61bd40c589252ab20c94a6789a10b16228c25d83d307aa07b4a5749a18e1e48cc4d0945b194a12d468849a18dbe1bdc43a882d192e268468793870692547c5f24925aab2062c36f86f710da20d449289fb917e33c2492c6df0dee21d4416949115a22b040e89057184e2a8453e891f8b1602ac355c1ef2ada12ec09f81ed136d0d968da90ab033d062e36f86f5064a533c37b88770fb21aac1b2891f031630cc49289fb28562772492c5f1038e351c577418b94161b7c37b88770fb221b43c1870f059e554c319908300a60454517815d1f0a486c1aa818b113a54eca1894668317282c5048afd28d2062c601491fa99e1aac1b28a0b0dbe1bdc43b87d910da1b4c522891f124a309c1c68aef053629f2492ca091c22308c8f08baa923f291450586f5064a554c48f805326d63e14a2f436592420d92221c35108850d96a6786ab124a1b7c37a86f710ee1f641928a451eee0d949e496b507110d96167955303de44246d98bf91ec215542ad812109d210c421581031ee23dcc7ba90a3007a0e8c1b282171ed52fe6865960d2435249648f89218e62160446a491f923e24845458a090dbe1bd437b8875105a1dcc43587b710da1a5419286d3148a308c83e85790b72123449293c9175659bc1658361019a2fe408c8c0e97f3056c95080e7228924965459553022a4a845fc861318564c7c0fe8f608d571b7ca6786f710da1f04aac86ab19e2511c5be870f298218cc322889d177250ac492857b162933c636f86f710ee1f64a23951927362bbc53e952517ad1aae6f994cf0dea556467894a503de07b419286ab0b0a0b9c36686c90d9e228c7b29445295e156c218842b077e148c2b281988d571bd467894a50b0a0b8c08e84e903de07b43318325114651141bc96b5295e156c1d09285086210ac21b8729263e3f7c7f08ddd1fca1aac7cf803d06ca) (ReplayFast.packedGroup 6 0x225492284072ba6554c89d8198880f101c4a088310646154c9228895050628bc1309422945f00144a0883113de1cbc2a9811f0b160b8c82285c50e0246ac53e856108f927be0028831064627bc51788950b12543c8fb4a2f800a20c419189ef112a38fc4a08407023a047c5b682cd058e28bc710861a96db001408f883113de0c8c922889505061624163819b0372234a517c72f0e0216240cd86d10ac617124f7c553128320c41918b3d080e186a418c621080f20c4203873323820f5a418c407000a162c1eb4407880e1ccc5bf8557064625042a944078e662dfc9338005173a1ca446a86a9288e0e6451788310c2243042034831945e1ccc5ce8b7f000a1ca4354839924ce2354a238831216627ba418ca2f0e662e745bf80050e521aa41cc926711aa511c08f883113df4e8c4f74a2f8e662e745bf80051e521ca435488d524ce0a1c5b6861121824c7c5174b6d800a0a1ca238b6d23712e763998b7f24ce001418e83230e52235435493a3288e46e4143840115460e725bfc58500092dd60968abe9267196c33f8932906345ac41843bf88a20efa34fc69f2d492bc65788dc692830e7c354920a8e73368c39c894096db5804418c8310c39226e8c4889a96b31d1c9678398928325046d24b478bde311259ec72f28192c86937834694133ea40a58f04800b1d7c504800516420c8c59e867f0c392cf60028a09167a196c79a4b3d800a282459083231e56155c1728b27255a24a47554b27aae61872590c7330cb612bc1cf86a528fe554c17392ad0d9a18f258ccf8515dd0c1e397939f060e44541cc4af19f4610547d34017802e18f2494c92926bd28be2988a2e9413282400286210c360c8c2eb86e72aa6014ca124aef8c7a18fc04683a894b70c8c397839e94131884191872f14120c8c39780050aa62b7452d895695bb197c60b4abb80aa5092559c05507b927be5518400800b1d7c4f783231e56155c55980050e662aec1ce89291d5511de399839d2ba607b430e847703de07b49b485fd0bee289a567c25b068d11de39991b92a9211dc14385ff26d12aee4f783231566574c00282b71e56155c75590d7027527be55989ef26592ace00282e505c612bca084a7d80a6464a203caa3080d28beaa18a9a815f0d4c52c40058c4228bc0578525000a155a52dd5d32bfe217c0f84a39a9560f72430c86121960e62057d619015d289e8c482cf1d9927be5d482cd1055278612b941a90630b34377831306e20b34377937e88ef0f5c82e847725f1202e6be8d83081a35fa39cc41b08223cba194c31d23120ca2256c739156612b46f1477589e63ff20abc5fb060d02bea6a81570c4202bc62e8735064602bc62a84c70eea0b3c40594108eeb1cd40578c55098e1dd4405d0451892436463447758e6a0c8c4f08956835f04b45cd40af8e6a0c8c05782cf2aa6014c090810321460e7a057c32313c206bc39a88310c361b9c3868ba9015e33ec3ba8a42815f442432387350e1e131c5139045101604b44e593f116b202bc4f74a278e6a255a418c32313c22ea439a861b0dce1c348848a27208a50441678830944f0f5c405946d2ac6377c0388a71025a2aa2418cba910622f0c65d8b211552286e14e860c906320c40968b849063367c0388ab68eeb15f408c877490170f5c78c8d9f00e2202a0d7cc730e6a33b40d78a3f0afa046467c877587924ed476841af94ba33b42be8953102a1e74191839f0526522c53e41578a62289c18e832314b61dd40d78acf02ae297c4188ae08eeb14c462d8a1b18a631845b681c912a604649e5415794962b2455d8953023201c440c877502ad06be0d78a39199e07246678cc317062ad425c9472959f33cc52088311579296e2988add18e2348452d8d0519d601c40e48119279a254a513ca2718ea2b3c51385530a62401425c8d2495af34940e48a5e959f350c513c553144d2aee0968b92956740c42068dde9547035c87c4aa183824e4c8bc4a7f810e023423e4a7d95662b449f78aba90570b9c02990608c17182c18b4771825a27f2355c4111eb100160028d3e884704b4782400588460c8c35589e114fa28d46658c511562072425c85b910561dc49508115000929f653e8c6e916f193c36b83531c4a22dc1b14a7d88461cbc1918a6914fa34345678a4f106312e40e480710232559c418815a94fb0f2489a83d71fe212e42598c9494d35044167895688471cbc1918423141128be1918a278e5e282638686e70c35108e19188b113c2108c5ce8ce514ae340463695270afa131c09684e110321dd40ab807115ad27f67918f1d0d2e3c424abc39f1c020e6a211c323116227845d4872f08462dfc628952d156201c46cf8957073d108e4fe8a37195a282464f8c67149e2b3c25980710845282619189fd146e311c1eb88b129e6282464584b318b12826a3588ce93fb161c19189e10e5e0e7c1cd905d23e2504406082cf24ed278619195d3059a1bacb5f885f020e040488f83170da2276e2fd954093a304643f7c5cd2581108e1e2811908461fbc27349cf93b615fc58749a1942215f460c499f85aa45844c5499da50e38846cb499b98020f2c60649938a8a14fc6064991970a15f44f947a586a227ca3b1c29b0c191aaeaa885750afa29222f8c6f910da21bc41a87a489f3137475844cb811612ae04392e686fb0f1c1be444386ae))) (q (ReplayFast.packedGroup 6 0xd345084b138caa195c5894c0f844205746a44c0d994a19645a14af98232288a51cc6550cae2be24f2ca3913ca2c1248cc91908f5279651c89e497f30f2c9c684f497cb05bc9e1860886ef0fd41bb4bc38df221b45e18eb097c747ac93481bd06852f0e9f9864f169d2ee6ab7855f24d12db605583d326892d360a88dd8945f28bc0a981491b4128be6da814b1df5214e36483fb296500ae517802b0286214a579cc8d0af6330a50cd4f129b90b461688b4d0c9e2d0250ac14d1dc124ee5b68af2926f05c4089462f942a24ec50c441da5522aca20bc5df0c5d103e20b840f126d105e8078deb082e4042207c41d081e37b25d3c5d724224aac32049e38c9e195c4f1462f875218bc0458aee973b3ad42b5496f9b6625bc7b84b7f87a61974a9a4b6d86960d3c5d74b5982de16145a9c4d308a215ba58ac0d727312bce57983491609276e59285752886552a43dc9db162a34c226cc86710f64b6441c84d8967f090430f473997c230a41ab8b948c5f1a241d486350c5e032439c4aeb95d62e9a592cced26e633a24f2c35113c929fe53f86550cae2c3a1f9c3b507e6312a58ac64f0caa32ca53fcb250cb231ea53ec89d173122b601a88ac94d31c943864a419c9e3f9a51cc353069e283a4edc6510c9e328a313d0171f82189c80f496f88223dca4a0c9411be1251e36a82a683d7100c88d926301ae07aa4a1d1eb22fa0d0a49bcdf10822404a498cb2b06a6458a479d1610b064bfc01c48ad88a2464243fc52b0afa29023efc8ad1d591ce62ee8aef20e61a4230fc44b23910ff607f8ca482cf059c183436d8e222f9a194c3290ca619443278b1486530ca459f865919410ca632a865716350c1e1b6873a85a3194c32b8d30856b14742158522821f0ee428f40058ebe0ca400284af05a100fe27f8316800b0ad4ae98115000a1bc401f8329059a57fc08791ab07fa02342e386210e5e4b7c292861b2d020c1c4988943126e41dc4a34307859a0c1a1fec2b5059a001401f8329021e11f4a4d861a856b0ca416884af056a46244798620860f1ce425642b5807e001431082d106521ba423e8037006a008c267861b1bf238841fe82cf060e1ba452d88cb0c3e0ad44b08ff888fb07b40f794ae85a30b44194810f0e660e7a168c10f007e1ccc3549318821f00fc1948005021e0b9c08f81f10c421ba4266906c821f0b8c16881f1009e4c1401fc03f0e6a0ca4087839e855f0b4c09b410f855e0adc01f800506521cd41cd9411021e55da157c03f065200144588620807f0ca4002803f0dd20abcae995ff059a217ca12882b2b06276c18b42af807e0abc23e872f11e1187e5f18a5a8c17015c51c447d865200fc39782af226a1cbc534403f807e11f40f682af000a1bc416695ff2ba60ca48d58a7f0e96182c4158e048c171bc41598b9c898b25bc23b447d807e0ca45d5403f86521884399839f0c4213141578329056e226c01f92630c160b9c880887f08f900fe31082b711361ccc2628329000a0ffc2ae803f16da188419482b70fbd182e15784c50c16498c8808053229211f2305c2af06520014376910100a60b8c3ef91ab00e5131619484c50e660e7c19480050c3e0ca4262860b05c60014399855b16fe0e6c5a985a30ab91f7e17194108c3f1f7c17344c58c16131430f460ba31238d431044c5800a0ca426282e700a6217c30544c5800a1bb4262460b8dda1d2c2ad8e0a855f0ca400282af2ba657fc16686f114fa1cbca12882b062e17ec5ac42b3859a5094415860a855f0acc1948a7d055e186c002872f25be1ce41fe82cf0e5e296c465895724ee07bc0638994855f29f419482b314b60abc167955300a60484081930d21ad0abe3978861000a1ba496f8bb9055e07bc1eb861b099a2f0c29185a517c749dc4654bc3899a47ac96e8505105615c44ca845127112ee6397895694fb1884159c329000a0acc374861114fa0b34b5f882b09a2381253ec2b306520014374861114fa0adca08889b0d9e0b3c5e193a317712f0e55188ca97730adc399855d080652da53eca5b05670ca453e82b705662eae1669410973b156c78342b38e660ca41cd82b301aa29f415b832924ee0b3ca084b7f8ab620ac28d4b6d85ce0e6c0e0855b2bc10ace194873307362dfc53e82b305760adc44d80d9000a26640e081b92ce613341da8b6d20f2586a5bfca7d0652475c00282b70566226c15d80d90ab62d4a43fc05710fd2db69d3957324c529f63998329073d27be17088248ea302443a8494986a60244a94459f8b42167c2ae432986520c7416f8323000a188435492310c420adc86b861d129216042ad4949899a1bb436885f92395250680c841b20211ce62fc96b286530c8c31083290bef1ccc47841f783ee1ce223bc5d714f90ca600282df06520c8c30e862108ee07b40f786630bee3cd223bc00508ee1cd44a0859f23c9250623b83232746001416f89ef08a647a22fbc5f714f907de4a08949028207da23bcb6d05ca0b7c191831d000a187431086ed0e660e742ad847721ae4e8c86d84cd1f7a4b348e54b6d85be0c8c4f7800494fb4df4942803893df187437685d718ad25060a1894113dd07de0fb8d92945f3bac7738ee493df3afc2088ec0928305340a38ea508223a9a355c41b0d5520c6324864715a1101e01a83dc800b1d7c002894110620c8c4f7858b0aa6) (q (ReplayFast.packedGroup 6 0x463a3f4c0b522ea02be3f486b1295202ba358c6b30d621b7c5748b9513e63c9c32b8579128d02be46c80af016a1bd43f488d90e3e3cbc38e893112cb494c82c48d98fd221c4389889989ba3ac4a318a3b20563342389c7130e362f0a438c5f701691fa63f4870f0c9252a435a86df13e63c9c46c8b848fd302d44868b4b14b2505c32b835309ba569c67446b78b064bfc1ec46798b0e1dea2fad189000a199497693fe8be702a41ea8e4a893319a476343d9889a079c3f486cb11310aae119921d10e217d210dc5cb21160f042f340b5940607bc1ec86b7016a02dc64d8b79145630240e583512cae0d541ab9405178102d61ec80b50e3a086c5bc88c31961086e05a871d27ae280c0f781ed07b225945158cab069a175c5e08233059e079c072c34708a205d401c40b58d6e287c3278649000a0e0c501824507b22a9c5bc8e250dbe184c37c8cab10e607f42e6879d108217cc10c821b22a209c407284990cf202d41554a0387b21adc5128a031e0d28961ec8a2513963cac19486b7143d28961ec86b7144a3c1eb5d8a1e944b1c749eb8a2498270a4457745f18be2304a6bfcc3506a2295258bcc2906a2293250fca1f188d1e96a198c4687b31adc3d28655143e311c58b86b307b12c5e32a86f910da20d42f483cb113d2b761a989468f4b1adc3d28add0caa0f642e586b30b9e1be471a886d10e620d41bd85e9079635fc6768f0719a102be0578b4a95bb195435b8a1f188e3c9c36f86f910da20d42f483cb1e5d1e9635b87a49397184c00243d98caa0f6449f889d8dbe52c23d2c0050c2619549eb8d19118a338a35bc7a5113a1adc26e8c0916f228ac71286df06a25274758489d92421e9435b8a0309ba5aec5bc8a2b293222723d2c7a513961adc5bc86df2096173c56e8cb09397272c19486b709ba2de4515949d163e1b7c1a98eb0944b2c5c1a98a24939724843d286b712e23cac4e58c469e5728ac1a98b1e9397272ca568a368f4b191460b46b78d6e1954a4e8c47113e0f2c2f4883910e61be491b86df0f49227e51d835118311ade44f86df0caa0f6437c85cf10da20d42f483cb19d2195444f8f2b0dbe1be443688350bd21adc62383cb15ba3cba519ca33069a2f22797ca3b06a62cb235bc6df0e6a15cc22f87290cbe28a44e486b7139d3cae44f86df0caa1be443688350bd20f2c9eb80050c26338a793c9f306a62ba278cc3cb2b2d3c1eb2d86769def501c9c344e5879613926c9c6d30fa21f4c6c9884c9dd702444be4ee78bae365a772c57f188d3b4632a83cb055117c61a8834914010aa636985f10d661ac48a641ff83fe0aa2648cc910cb22cda4e7c9cf0af615f44ec4ecf859a5452752c01f1d4922960de88a499931cc4664461f8bba187a760c6cf1d9d38a63288e289d7f0d4491e4eb98b12066204ec0bd01393aa629593169beb09f46fa4ea781d659da752c0c728c1229689c95ee8883369c220406380c647ea44cc8a5113217d248ec5371239006606280189c5f02247174e4f8a92493271acd1f118a33a2712c6550c9e32d2705ca5d0f6a2fba6bfcd7f1c031b7c5c24df9aade169a64cc2330fd20d14ace84a11931311e26e8c46920715ec1e5950b120537b659d8b1f118a2cb2418c12d1061378e67d94c923f936ce1e583c718a936c6b3a83e89b57131c4184da7811202342b64da586962d0a664c58122a526de4db8cc8812f038404b490b9216519433495ae8f7b035c3de4a078d96281a105c20b002d368e0ae8cca9b3f07f46714c4b8e222a0a489c44d0aa2160c0f38c4b094e03544894d938d624cfa6c4c44d0aa25b6c6e14bd597123084521923f17a9360e5e88c1919c62adc5978b848487030c1214d7fa93a2f446428a3b19da1c441a694ea9af30a0c1624465844611926a3c5491e5134f63989682913f27cc5c2889f0a7e1acc48144f989f21c44623cc471d6113e65ae86df09f12a366718a8d19b52c162708bd0951b4ce459644ab8116228c39384aa92ab2c1454648318dba255225bc831096d22462fc88909a6302f406482c52d0d34ae2bf89468bc300bc01885e09a4f4d6c5274d2180ea41fc1334d0587625a82113d0f5044d322e6d383d3191530ee1a89206960b45fc61d917f1609111e22380d8849f0a741274d018ca6318267ccfef117d33c683691de999f1614a9f4ccb85960d2cb2942c7809e0b1a657d3b7195d0bc636f82cb05e132a665486551a4d2c1614e8b049987198c15886ac959b173c2ea8acc997f58e49ec94709977131c29390d899470a8c6d54c8d90f232344194ca18442429264fc6551901325e365863a911f0f2c4474bbd8caa193c5de437586ea2b2455e8527156932363db90429633435c58c4c61853a3c525d7c2a32265283e6308a0f069a2eba645c6652046369a63fcd3d0c924d92638d291090531b6a44873e98cf0efc01c4b499d524caa5a0cb49253a2d02630c351069227fa62ecd891d7236c40a18ef698b7437c9d891e898b3163c31e43bf9d6a0efa606d6bb18192cfe1d48b3f0071303e607968c952700e42288a9298a72bbc04583a921ce00e2628c65713b1311e35989469857129c6254c27a8c6474a607c6cb2b192f763b58c0f20712f5e2ba8bd6979b2f742ba8bcc984715ec5e24187838e061a581cb030ca6195c6174b039606193c57e4c1d83a2071c5254c139762) (ReplayFast.packedGroup 6 0x4a2a268c4d124bd230e045808704cd224e1178f3082af1bbc16696bf1056041c9e983150c02181c0ab48718cbe0eec8fd4853aa1a4b3c356484f81520f549a2446d8de20b340f690b3255220ac23688318e8e0c5a39ec11d1e3d1ac62c793688d27034c06a86928cf3035c14884010c1d18f62c3958d2226036226bc6cf1d5912161b4933a8897193c65442a9815e0aa408b80b70dea04fc225808d09ad0aa608b80af016e0aa432e9053090a1a8c58c43c387ba2acc1e144d7864a11f2242c58b014e4dba1fbc58b014e4db2154c117016e02bc37a82a91a620c94b0c8b7f08f90aa61548117016e22a4057858b21ae33341d48f8503610efe0b5834685f730ac31d42a9822e02dc32e80af0dea42d20b3c6b10d9619e208bc0050dea02bc08b873302ce16246a39267223a54cc37b886d106a1efc2fb88bf07ed059e0fa81170e6602bc0b3858524cd059e08b85f705f6533c1544117815e0efca7080af02ce045c1df94e7195a1bf449f886d0b9e1efc1fbcce9120632c21dfc1f5090a0fdc37e886d106a059c08b81ef03da00140578e2527ae24fc2f485cb0d660f0437e886d0f7e161497f83cd0b1a135c4818cab07f611dc1df899489af55c46688c85288233b2242c1670dfa21b441a88bf05f50fde37a81670dfa21b441a88bf022e07bc0f680af05f615541e68cc71d3e418c0fc43cd8b0a53b4220411782ce02bc08b83cd11364e8c2c48ccd132a3e140b78346879b1624666873512ae0b948fb80b1058e0fda08bc1f502ce1214311811683f348bc123411786521bf443688350bd221ac3db88730f3a1efc49f85d30ba21afc35e86b327ae37b4ab882a92bea135c48183cd09c232d45538963022e512c630829d0e7a123c10c884f03f219f226bcc8519da2adc8698cd0890b059c242832905f6230ca58448582ce0ca449f85cf05f5059e0578167065f02ac2c592790336047408f808905ca11f401b8f1e82cf02bc2c580050dea059c39a890d1c7237148fe9533223a163437b886d065e227441a84bd117e24c46818b9f09ae20c2197c167015e00148fe858d0e6a38e42c586f52a662cb459a93e11b55059e4898167065e1bd41958525000a175c42984478dda315a197c6f5165621c4436883526720cba0b3c91310e221b441a889b015e2594242844702ce224a223c5d70cf1059e05781670cae1974438886d106a509c31e84bd18c20f0449f8669218a172c223463da7ae2b52242c87110da12146768d2311b22fba242c87110da26442eb86570cba21cc1bd87a9106a02bc2c589bb11ce0a7425e966107821214334808f28a618f24ddc6571c022adc95d8c609323195c41a9427151a4ce49c88f371a3125964898b4f16762cb4327857512c9244e438886b10da244c05794470dea2caca5884f90dbe0b2c87680af288e55d444e92a32a952496215860e922721c443680af288e22744898931124a2ba2498c835117e43b45f549258dbe52445a549138aea552c4928b3a91cf2b2c5368a8311b315d4876489d906a226645f8ce891272d3c99c8d3887ef43341ce43f387ee0fca438c6fd113a1be2421cc9924011c4ea1680d88d631134a6944478cba4a2c31d95c7088d19e62c5844d0aa259040b793dd112517c6a71899889f3151429f8bc485f738d465842a996f20fb45c2421b8cae251a05ac73305f502be05780b504360aa437a80b70bae0cfc0d842a985521bd405780b50be21cdc89a86b109f117c605780b70436175c15480b50aa2496c334911d0df221b443987c106f617c433c8bdd150622ac5f74679987a28445d889a1257117c65d08b69115629d227cc0af05521be4439837b10da1f0405a80b70436175c0d882210aa219a42f887132a0619e44218bdd140215f427c4843987a2a3c6808b068cf32e845b4905115d1086e15486f5016a02bc05b821b0e6e0bea10dc0af0552509c05a80b70436161c37c886d106a19741558d8928661c4c2e592530bc5086e05a8587015e0aa4a1386f910da20d405b86790cba086c4894679815e17c41549427016e02d4389865d1b12172c825433f864a598a154c0af016e02d42c1844d181e33f4a1386f910da1f043df88710cf2422c1e082a907b212046c1935928c6233c5ea84e6855302d405780b70cba4bb484583d50b0611341e094270df221b43e088351b865344421889917ba50cc54694630552195c57a833f19c122660578a05113215644ef82a8913302bc32b8b069087509c37c886d106a02bc4214871815e02dc05a844d0dea239a421c84315d2509c37c88770fb221b441a8a75267244944f881cb1719210e5b2933915c91a86119861f2b3a487c1a286a11c5d1206226858325fe197426691c522e249040dd8481014628b42c792748fd308cca26400d8bae19742c186b70be611348b0800d036208c401c8ea527721a1a057c0b5000a02bc35a86df13e626445c287e929621bf443687bf023213823f4d11d0e6a38e2057c6f910da20d445f86f910e6210443687e9015e001405a88431a3e2b6c52c8b9f19d2552c29b88711a7e193c95c925717d60f042fa4871a6d219a43098e271a6d210e05a80af10e21c7438f85f70df221b436a82ab1c16494c42148718df221b43f480af10e222643e08835000a02d43278ba1137619941ec85f3089a086c5f786410596088411883371d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a3a9c2cf289911761678aac874b0e9422e87b10ea60252089c6cb0d9a044a339c1c90af216e231ac673087d189e28b944687df46c41f78ff30bde3e8228bd27b063a598a1f8c36927150c16a418b4285f3001405b42d9838225da0cbc65328a105fe18f816482bf16243bd413794ce30bc545829d15f904c60fa817e817304e44d6813680f304c449b400393da02e46cc80492212418c68080c105f20c1400186cb21be0192001c0750092418c05c8d9913da44246808305017a1d5c1f885170ebe10bc03c84e9026643ac9d182450006053c6c48e8680f327b488480750092418c06280b91b32340418282f90182030c03c82931b0a04e4aae8033006a065c36881f1063a24a40af85db0bae3cec13392f90e4619942e4953308a6189c84e415f9b32012483180c113da4424680813901720c1417c807500661b446c281f12aba39440cb86051b1a0fc428b875f085e01e4149861905b2198c89186350c724fac48c87f302be28824f6c2e51b310bc61d8833880f3366403c82f10096418c0798fd9029e0b9476a42f1a0fe0bc23abd019029e3b7a28bd011029e3b6a178c0790172366403a8e6d1fa60bc47ec8305029e3b5487b8101221e02f47eb8dbb1faa143c8ee833880f310dc86a807520b642ac3b280791fae39b47e98ed50182007c231814103023c4c3ab8139260e1f9c274913d1fa91276391849c8173366417280b885e33f640a48f12817336646c28325000a10dc6cc8d85064a41fc1ce807501721cd4680812323d6394439d8517009218148318d8d02be27b452582f113f1057e06d81c502be3b842d88ede82bf017c0a78e8720323d5c7ec901300fe057c24592928a2f01d468091eb1ca214c46cc8d85064a41fc1ce80b90e6a001428b83fb0a263df4ae0960f1b19366688480751fce053c76b8d99215536163af8d8500ea44246ccc42f07e23f9c73c8fe51fbe36ec7f04d8d9f5e053c7654d858e160c7c6c2807505ca34048f581969b0b01d46c2872d00921d7c831854f297203042e090c105ca0b7c6808e9f026e13a437485131a0a435c1228003029e4d5a6c4d15b2025361646595fc9b07053c0a98d8c9a3b3f647d782171be13406680814102923b82680cea3029e3c92648c50902752cde59b81cb15f931b61a793f498cf1a8c84d48e7a37a239a5fac117016d1fce3f98f8f1d092b762e6865715b92d1e7c285851999180e2018603111214344344b2996263242517c7a71f092856a2395549283193c63649178dae4f6a233c6d50cb220d43d4884d097a119c12a41a183421df2442c04f232e07c215ec5ff2565082e968820b05791df62448457110914c609d813d003e030483142c581a60b12012ceab1d3a14c4012814f1b3114c674e8d851b0d101e20382a3053a2bea203cb29053630521f2ca2f21210b1606082c482cb001419283e50dce0b7c94d8005064a1c2c38383e505be0b9420393230dce1d7c00281650a621df45fa8e9f29da04ea3bec00506f22504b5a96971c62548a0b2c5890efa04ec0b2813c8efb1624002875f168d101e00283250e16001463383e505be1d7c1728a15122e04eca2c84070ef928562988005142a24a448b4c67800a0c943839312968f2d1c5fa45bf9d3e16fa5a3c287205e16fa537cbb90b81285e06b914a8efb41d4143440f8c9e3aa21f2c40f07ca0b94991440f800a0c94385861b000a0c941f2948507ae0b7c3af840f000a0de43d9861b064a0f94a4283d705be1d7c98f87030efa285c2988a6f202237c47d79013042e3f6416386a51d0e406480f8463168d285e39594c487cb0014192870b07ca24a4172875f000a245a1f2c005064a1c2c1f293e722c20f5a1f2c2e505be1d7c002832507ca14c42078a158f660de4317cf7f142a37c21f2c2e50ebe001430d863307ca1ecc1bc8bf523d604f406093bd0c5e394450b4bf58f660de45fa462fa0223d0431743e587ca49fc2e04bf5aa0e4a540a881451b412b463969044880f007c2034aad86820a0ca264a978daa1b5c5564a958b0e453a542c0c123dd0f961bc83e4881f0a1c381877c87cb103c8e796b72d2e5a541f281190a7a3ba248bceab17ea3a7450b81c7122d29de7618dbd02863bfa537ca9714de2a1453b8ba515290b6616c909e892f3e8c24b8faa94cf299c14d90b894cf299c14f8ad087e70fcc6334ce78396559a654c6eb0559281e3628a0699334b44aa0834080073b7c76d800322b63b72630c133144a3a841084a258de22892268c2d909a1316611090469857194c96d945090a7076c42949038dde240a5eac4af2bfe07c49d181e113590aee15d8c58978b1b549d54bc399ce15d468e4b8d959215d455a4a038e222bd2106c20d14050ab61668b8d216607b415644d98daa13625c6c2cd21ae2d96aa28747258a0c54069813896330b34859811f023a45acaa242ad855a5504572d2e52a890ab618a8313055a019a559c4ff234d2a360338f82944b0b64ac54a1f9a4a15d467740a787aa029c7254a0586e20e6a501c6eb0d961b3c96b48dd8daa15ec44744d989b21ae435d88dd0bc528062e686d50bc6596441d86bb270527c665b83cb19dd26ee6d99480932349042a881b12be6331c0dd801a85f71974920844d05f525965e8860d19d124c6ab58aca92272cec2ba8b2c92074f4c080954491cf0b544ce48d98d0e) (ReplayFast.packedGroup 6 0x25e21883da802310347d380f11f364d0c7d6848d01b6130c34a80ef1b8e218c2f596da80173d8407780611f4e123420680db100e200c3f3800b00ee0cec0088dff1e8a0fa402ec4e92ab9002e0788f9b01de371c7d380c504e209ac7d68f990c6e002c22980370742089443185eb0f45002e0788f9b04d63e6413880971f5900067d5800100163e941da805d1cae03c47cd827104d63eb47cc91d9012f028c145405d9f563e9c246841f0eba203402e8f9b01e63d8404b8dc6883f3eac000800b1f4a0ed405e841f1b8e03cc7cd8f6104e209ac7d68f9923b211540c085831d9258cc0ee948c883f3d8404bc097029a3b22209c81f0b2509260be8f44812f3d8403580c10491002e7d3848d0182025c40287f50eaa002c7cd80f101e6395c7b08dc708b60604764824982a637fc7d4850900cd002e7d382711f5a3bf4005423fa28633e41e84097881a3e9c06d84bf08b6115c72b8fa101e23e6c138809680033e9c7d5848d0002395c07780f11f3601746e3805b1ec23e9c24680db10060cec0a98dff1e8a4c247d4405d881a3e9c06d84c326861a547d685ff2db500067d38fab091a103406d80c500fe0004782805d036620bc3b48803104e12fc2318fa10b2213a427692031f5100060008f60812f08fc7d6400b847e3e82000c07f1f4e3eac246840d0186104c274841f0fb601dc02d80010016371c0798f9b11123e9422d8097087e0914124862324323e62444c05b1b8e10bc835441f881a3e9c06d80c5100612fc231845b1f423e94901906b1f5210a40a98dc688273eac0d4807f1f4e123406d8901081a016c6e3842f127224f428485c0881b3e9c062840b081a3ea420f84190826371c7d08fa301e603bc1d6823f1f36395c7b084011f5a16c4274827114e23eac4b281a9111224c4287805d1e0929c67d3840d1f52104c7d184191f42102c7b091a3143f052478249db918e3e924b2cfa7081a3ea420c8fa1083e371c02584131f460eb405e898b130a3d842d880f30b8225941cb87391f3d24c67d3848d00fe036c480440d881a03144988fa1240614248848dfe92cb030406180bd130a262c1c049319f4e106c8848dc6881b102c7d38af11f461034aaf8fa0922708fc7d148c782fa15947a2483f80ce3c123a6cdff029a1414a148ec887df371c7b08dff029a3b2403384e90a120fbc7d1471980ce3b22361cf611b8e37fc0a687951d91070e41f89311226259411188c70e3258a414d81c30d862ae20e1c71905d2070c3a680b717192596463871905d2070c3a680b72ae2309c5ab9485178524c64638c27122609143a694470e320ba40e180b72ae22f34a428bde918f309c48982450e9a511c463871912261d3441f829f2c52088caa5483f838652f23a6d5711226091461381672a8e1c64ab881c3122611343a68cfd118e52f441f8bdd0f8620dc99c474d918e470c38c95710386244c38f94bd053e0d5c3a68bdc8e331c645db483f9a3215d467147198e3255c44898245184e059c4b289312a9620fc46349658ae6309c0e1957125fe29cc32e8964907f20fc8e14965841a42d2463cbe10aea2f4238ccc272ae2244c1228167038624c4463954b0e3252f4aa3857505362592463c6c3184e15cc97f9571122609140b3844d14e633f430e80a7167d1c660e18913297a2f843b195468d8755c43308c270e56414a198c2e51f890836375831f059a42cc029820d07d613345b241c3aae20cc40e186ef0ae64bfc6138913048a0c7416690b310a2437c58c41c38386045caa343318662070c211c6f50c310cc6a4b8c268387287c0e183310646001430a8c930f62309c4898245199e2aac09c8a9f0e2a1c649fb87f30b9a4ce45bd931f10660b2c37181fd0d86231c211857b098e321a211c8c7084632e2463c5750aee108c63b433186461fcc0e18c27290a231c48980050c2a0cc45ab8ac5171e2f24558879f853a1e7a198cc27000a185498f87b11752521446389130e361c7c1118a7119ae2e042e782cb0d12276c791935d066129c64898223000a185438d871f107e29c45618acd059619ac1988355119520fe4898a1b2a8d070e6138913048a2f5c0e18167118e52145e68bcb178e00143f98a790c2a2d5445f8833107e51c453d41c3984e244c1228aab0386189ca23816f04f20b3c1b5832317b3598c7714bd7922609146138c8302ce2f7a562cd0d0aea3352558cac50aea2ac25e4cd130aea337253dcbc90aea2f6253cca7b0aea29e25e5cc2712260914a238bcb0aea2f6a5abcce50aea346a5aacb550aea2d5a5e3cbd7178d2cfe59f81dd0ec1343e30a80049227244cab84a6782de08cc5334913984e244c0f780ab2aca07b46138f1f12252f7e5e7857517bd340675a94370071083618f82cd133a1e84970820c94e705b426a95f282cf059ca234a7194e215d45394c23889a04fa5dbcb850aea2e522f1c8fd0bc5070e0e18c23176d070e2ba81c299af335c2ba8d0e985f1bbc7664aad9d6a365a4b6c6eb063e25b41564a93883e461218cc98b06312a2e329929728ae411a533d0fb269905ae167816b159e55b2525c6d70e4128866b2964a93f319941fb8f1e93db05d454949378a2e0da493d831d13c20e5a48cc7e9243e0a447c447f3863e1bac00287b10c2a0ab23d8cd7500091dd680687751e451d5ea9c82a92d6913ae7f48fe109d6)) (q (ReplayFast.packedGroup 6 0x2c7d58013001214246488139120603548c596031f423e941448fa68013004c03581531f52002c0a68ec91bfe010c01d882b037a034c06384971f5606a408080e300b605e400a804109fe142c1788008808304ec2aa86eb062500560bc8f9f1e8a02042d48589248a066c88c8f9b070a062a004c06b12d23e847cf8f45092e3e8c080805b09d213fc28580151cae013400483eb03d2584a01dc04300d6054c7d4800b092e004c7d581a9029a3b246ff810101c6016c36181390de213a427f803b1cae01340438fa320da42dc8c982611b823e647cd8fa112d20104961403b820204e4a8984ff0de23d147d580e3007605f4415808f023e012c0cd8031011a162c7d283a507be3e82025d06d067237041de8fa1074a3e92021c06b02a63ea4005849700263eac0d4814d1d9237fc08080e300b6000404481b723d6557470984e90096395c03f804302f207240bb92b506e63e64480859104ee208c7d6880909423e9c5788fa508b612fa025c089245a063c1b991c50f25010eaae84ff23d60404035803b09d21bc40448fa320da014c6e091931f4225a4122897f236101063f391b0802b3e7c01d807f1f56016c00083a523623e943f287e70eaa5b7c87f80931f3209bc13e82451f363eb4ae182c08027053403040099f463e6487296df002a1f9c57883e8800300040098f4500123d840bd8060802700040048179150900267b080411cae3e9c0048fab091a000420680db018216bc0258f9f00863c140288fa102823b246ff814900263ea2028c463292a467a025c0091f563e9c2d780010182012cacd83851f3603cc6e38dff02a6042c09c8fa90a1201447d1404b80123eac0d48fa70b5e1234209878a80833e9c0048fab091a000406d80c101de03c46e38f9b1ec2016c2d781a90082010c7cf838504de566c3c5881f0676164402e8f448087042c95b404181de37fa009c433215500260098dc7001244247d440099ec2002400086cd0d9203040a480651e09004e035800900021b3436480c100ca37fa004c0131ec200247d185010a26287c7d4400980123e840778e5700823e9c23184e9227a1f943fa875500a9004e0048fa11f4e371c0098fa31bfe14147d48dbb00ee395a009c5010a262822004cfa70012123c24589131f5900260048fa921aa371c0098f6080130024021852500021b2436780bd0096025c28f83ad130a262c866409780021b2436783090216144c8e5400980123d82030c2e31d9100267cf80091b8e012c03090d51f5101860048dc701e63e6c13780771cae01fc2748001081a3e9c06080bd029e05247648f050a261e547d1898b00c20e846d8407781de371c7b0800980260022021cdc702a63d82000cf610002371c03b800982a63ea2000c0771f5200042068fa701b603bc72b8f610b62010c7d084630012231c7d28489037d00260778e571f4e010c7d0846300123e8c03b8fa91ec203cc7cd8001081a467c3ae880d219e3eb40a4842f057a144c782404380123e8c00080c5075a10a4301400981de395c03f8f6101e63e6c03b8fa900023e9c06d80bd00863e84025800908aa116c7d285612bf615947a2817d0346025c0b080f701fa0fac78285152dc1025e24580610b621dfc8778777101a02ec3c5916505320752004cfa709163d840778e5700ee3ea4000840d018246cc40388050fce1fd43aa81811d92015400483e909d213bc41f405581de395c02a8f6080873d840778e571f4e036c23180412366201c40287e70fc21d54ade8043012a3c14764817920f501de884800b0001015606d80950922276a009c505028e3c12005cf610e9a371a000c00b00010046215850709fa41a2005cfa71f5616bc7b040019f5600047d1800b1cae3d8403f80611f4e123420680db0352004403b90ff1006004c25f8dc708aa116c2318fa51f42012c21a83da802300447d3848d00a2371c0798f9b04de09ac7cf8f9900aa20143fa8755012e3e941d3845b0879025e7d380db018618dc04b81dd24320894122833d0492026204bc45508c647641d78fa080ab10347d380db097e130c22a845b0d2a107c7d2405183523e9c2468097002701ac2068fa7018202f43f381531bfe05343618fa91d92040403384e90de213fc83783a1067100460308fa7091a103406d8fad00223e6c0798f611b8e004c7d283a708b612fc1078807100a01543fa863480273eb40088f9b01e6371c7b08061081a3e9c0608051047e1e3c401881f002637fc0a684e90e3108fe0088f9b1ec206a40798dc71f4e12343388055012f20842c94055881a03043f3937122d213a4782814d0e3101466e38f61035201fc7d3848d081a036c060807721fe200c3f38153097e05347d484551d920fbc02a8096802301fc0308fa7081a09c434b8ea71ec1002e0008fa300c23eac2068fa701e23e6c7b0800b1f4a02140088fad04e21a5c75340119f4a0e9c7b080f11f3603bc6e380611f4e3eac206866900a200447d04051807a1df422b8807100a083c3f087f504d608fa008cfa5010a3d840d480f11f3603bc6e380611f4e10340288f9904d6221c0088ea680a3014412d8f84802317ac34a96da80173d840d480f11f3601847d3848d081a036c00584bf09864d0c22a86951f5a107c7cc92c305161f9c008441fa3b21a342fe929085173d840778dc70746054c7d08fa900a2) (q (ReplayFast.packedGroup 6 0x5045694497a17e2cf417d8ba1263e050456f42fb967a338c3978b3d25be33fc3978b3d0922001430b870d0d8e1b1417d849689530f2ca35833a892f34e46948d190c9e3ca452a857d092e20ec40b92f4892f17a445f83cb1a6e243465542fba4e2205441c8d391a52193c2f488bf079634dc17d8caa89231cbc38686c910210a3614693370731122e5938620891328fc2be8cc088db358482a4453953631cc14e8af6887f4ab4b3189e0887b09ec07944338e220d248fa442986a245ec4ae404380863bd220fc3491355105e167929a8827510c6894183869e195c3d4818325a9103636a916687df15cc2e443db8caa3c621d9c2a30575012e323804a875b11349939240810f0c7c04343a58c2e00121d0c53b20b10dd618f8ca886d7129c9934369859a0d0439d955303ba4b440ba80530f4101e626a8078867715ec27242ab800e0aaa159c34f05650c3e26988ac86130ba4154400f8d0a003a178c57d116d0b8e34f8620857b1b5444740298a7e00a2087c4cf021d0aee3289298830f0d440c342b38ca6489a156c57b17f10a3e29f887e8517175c20b4289817a2a6213bc54f000907a61668313062a076c0f4959084931cc4124426b859e1cac124c7e90d06330a01fc03f232508fe0ab896c8473345c5c942358ca20dec3ff88391d5e0f1c2e5890a8457196c18e90b32bfe2d1c502839f023a0ea415d4225a9c61c9ca77420fa6f22b7a0f4c2cf19320c2c187949b12a103d61a980f4837f4c7c0a041a38dd60386166929a80a30384028418b8b9e42120bec517022d058e08c81c72bc503d62bf86590e7d02b6aab8680802b56ac6ee4007800e03d4478873102ce160c00a817d02c6113439982cf294602b40618dd082fb001c2c1817c802b001c2c1801502fb013ca514015859e001c07a88f102c611340df80f511e2160c39892ff02ce001c0b1844d002a112401c8057059e05f40f0921901ba0d0202bc23527f500560199486800f015c478873103860f0407a81670b064bfc399872b03164eb40d189b7006e001c0ee81e11a9e26b466c8355016e0052003c18b034623c407a873102ce1ccc395858325fe4eb44db80370782077400341bf8ace420a0c5c8f101ea1cc4399866103d223c4398858301ea1ccc0df93dd0cc2059c6e180c522e605d466384cd01861a8c3958037075a0f4c1d9861d0316239c9f641e98b0606fc9ee81671b8603148b98175198e4bfc4c2803903d207746a741e982ce160c6e194d103c2437a0dfc58325fe11142248565037e13342d2844d089215944c292cb0de249a20dfd179130a0d0a0d1c58311e21cc497f8661089a06fc9f293dd047202742c740079a9e0d5466c81c3002a068c10781e9000e0dd44e39386841f2c8c37e886d106a083c50589dd15fa2cdc8b7420f917e2d2a0d1c4dd2621001e0f481c318da068c00393b316024d5450541e9a7fa27a432686570e9233da0d1ceb118da4eca00ac9e51a5a2d04a1f81a318da00520e9d55d152247b20dfc6610b0611346078d490ec218fc4f68173101e163a0d1cc371862500c94e418b8dda1ba430e40f5a26a1cc407a858325fe068c0c581d3015206fc2b1932702ea51ec33082cf1cf64b84976861c83ab307461f41d3831603d42c1866101ae074c39892ff034602a40df85630e6651ec0ba8e7b0ea64bb4abf861c83a703d412d81a2837f481436796451d6903d607a84490316159404680fb83be42f207ac44d0316158422484450aca0234019801f05ba3384ab7834712ee259c05191350e661cc407d91790de204cc26880f519e20b9430293d48317160c6d3818b0b0615a42698da7034602a49d68e7a834719844c7418b8b064eb42248e7e83031a1c763417daaa6420c08196bc82f70704469417983a6559c076838c82ef08ac1b5834482c305741aa930a828307f400040fda21a2b4a07bc355243a5ad2016c64f0ca62d0c328864f194a00b4323864f184634ba016c64f19b61c6c29f80f70dfa21b43df84e10d6a00b207bc64f01ed00b629f86f710da1efc327871b005a0f0427380f78232294a016c53f0c9e1a5401681192116349a016c6f70b06191c32786950c8a1c748458a4f096e00b49058c2d038e2eba016c6470c9e293c43687830e36191438e8d0d03920634047802c81e756e42f795b70fd5036e5d08b9b0cd62e7a04cc72b25bd025e98d845c8127029413340899bd2085c7e840878dd6021c044809701260ab204bc2cd03de42cc37588250ebe021c04b81ed1d5a186c42882b318aa57f44b740898c2a022204bc4ab25e5024e0f781ed2166055c08e84ab0f41022604381ef03da0b3465480891a621f7c23685dd295d02260438cd10d122c9460c81d11ef5021e0f786eb03da42cc1668cd10e56184430b90c1221232a4412808725e211b4a5783b9183231540e8896e810f198c0f781ed059a095c35292cf06260c5c5128ab3037a44dc2848aef27621784254896680ef37846f440618546193c96a879b0fa20864aed910c80bb4c7c000405586d20a3a025c66b0546216a021d26d1b5d01068f58e9f28b215aa01dd5a111f5005656c870f1592511c90389d280272adc6cf8b848017129ca9e40098c6e413a000cf61000200246e3800b1e0a050487b8ec8801700246e3800122123ea40a788551d910026035814d02a637fc7648fa90202) (ReplayFast.packedGroup 6 0x5bc05589630822249c23c89108037027c052828b0c761904118801b079911e6055808101061c441a489b912c615dc90a86510ff61ffc88188670d5e0cda23ac28b03cd11c61ee872b015611c44cb841792c605bc20b447187ba15940528567079a1bfc836446b92c6105e4dc84119366021403f846b0ff6211488186510102020c316891512561afca7f43dd8326465a1b2c72d0b120d948cb872d2c2259fc03f808307ba38ec9b093a71cca159c2b2938f1cd2557471684f313110f7612e94fc878f397474c85ef1d150d960a094bb06ca16241e3854b02fe33348f343c78b1250821b2d4bb06ca047ca7e872d010a01fc04183d707ba11c423c8e671b8a09021b2d4fd0c8a1624a5d8365078e105c0c7847511b6126420886a9057d126603f84b1093201c403f880a89631dec203813700e20f246be4499810a01fc04193a71cce360470482171cb11046042807f010639bc7398d7b1cbe104431893a71ce111d603f80830356246c46f8a9b126a24bc1a7829b2d1e245a20bc58903361624a5d94fd0e5a17242a5817f0102020c20b93531e8d105e04080851ea10f1e2c494bb06ca53f43968081010a571433094c50a9605fc1e3841708ea3d4220bc08100fe390c7208d771c7a41ac3558452878f063caae83c70aca3aca1e3c08500fe394c6c081471c650e8615994a112d509de13b82fa851b4bdc32f82330be105064e0872f0646343c3f9828d135e24240a088da846b4a24429831283d332a439590c10dd60b34859805303fe1b2c503919303d220ac2c5967083d31bac39590c103fe172c85981150a4a07a411a41ff859a1394559883083d31cac86086172212068c50385090959015e16681ff1a760c7ca2486eb022a014c02b872b0c2e0dd40f490c1082e44243a38525062e544c284882b0b96521425682358c2e319462792c11889015e0ff8d3b2892014c375831f237a0b3402b81ed19320c5c0808039252208d41ba84cf29a508d60ff8d3b00ae1bac16681ed28920c7c64c936280af07fc69d944900a61bac8c98ed92892014c0f881e100ae3e144b68723002e511a0ffc1ff07420df443b87d9046a0b3456a8b4528620d545a38340874334a449b823513be29545a28657188e15f46714235874232ac11a83a11a5224dc26e83c70caa35fc9808a54878f1acca008d7f14aa195469543a1846a295449b8d7f15aa07fc0e3837d10ee1f644d580071a710df69cb86fc846b247c6948cab07da338a0ffc937186905e6487850080b30aa402c8c9b0552016466881791886070c5fa84850caa4ea41d08b0b2c32317c2ca88fe80b3016446281790552312402c8537123a0f2437e86bd2091016611a817905522fd40578117090a01646208b7106fa07fc5978a9c86fb15041548b71207a21dc3ec886b0f6e21cc1bd886d0f821b7c5878bf50c4631f41be8c810c9e12e427b869909322ed21bec5952ae632845da405980b205e45fa84852c3223fc584851b0b2a313a02cc6550a820f1c02c86fc846b070c0bc82a917ea045c24286f517ee147c2998bff15f62d8c5f9865506fa197c36f84b10ab21bdc608886d10e61ff411a846911ea3052299c2a9022e2314604451f82f2045c37a8bf703860aa4600899b19a2195482c44f7869240e4ad2844310b107fe58784f9176905e60bc81ff09ee2e544628b8489ef195408b8bf5015e121436f86f910da147c1a48f1909ee2cb228fcbf5022e02bc36f81c30caa121428f8eb1165a13e4294451f83863b4228dc65527ad13de27c8bd083ff05e408b851f185105e608b82a9181213dc08b8bf50c460aa40578485038614cca138b1f16f232146558537278a21b4435887510ee1edc41687d90a361f04388834906ae5694b159039081a05e40ff83868a670aa42428533163d14ee1678df68a671bd408b86130e6e2fd432f9319015d146e5e084f9859e246227bc2a91935121627c8485048a146c1a794a72866308460c8c29288e13dc2c6860889f3045c12295d3063a57fcb008f8524f60b342428657048a146c9eb8903272112160e18657048a14cc378853b2ba60c74b008115090a146c1a584f90dfa24fc43686bd0f7e2c1229dc5330a360d3c4c982cd0cae24fc2e590de8a67045c154851b069e30a408b8c090a3f231460c451b8cae070c62341838306449228ac5150caa146c28f83531dc9147e28a8a4d0caa15dc3d2451b8a2a279c32a857f0f4914565a18ad31a2230cc52981cb05364494a508948872f0e5c29f853315510e5e55a852b15790dbe1b783968a173b4c78881431bad141e1b792be8a03022c04680c9019646da27fcb4914ed13d668a81fd172113be01c89852c89109e21881330de2109caea44e5aa26493a261c1d1083d12de44994468437173410d44ab8dda52d224bc4f50d7a0cea17dc32305f512468f5901d0a350e967d88fb51cb6456c7d942fb874a0bec248872f167a4b7c85f8497263e12dc2618f29208a12aca4e92a71076205c27281bf171227cc4a98b8489cb2afc97a8ab689871cbc24b82fb09224b7c2728ad3254e20ec40b84c289cb2cf485f931f05f613940a08b9489cb2cf485f931f05f612ac3978b3d217e125c17d849125be4a9c41d81bf102e2e249388b84896f12dc52d44c3957e2b2c9388ab6896f1cbc96f870d0d920b9c85f941f235a597c12344ab9732)))) (q (q (ReplayFast.packedGroup 6 0x4f4c0de850f0271093e26783f52701090661989eb183108fe58a917884771cbcb2f409786f2534404b421d887e486a108cd6308d908062628902830309747c241699a162b040fe8b8a829308cc4f69246817308cc2eb8181051a53a2056c7d112d5021636b91a8810751dc9584081869630aa03fc34f043501f61e5959710ba0eca02dc05f00b60872004c00900fa21b410086fc80fb02e403f8963015a197c040838300121bd403e844d07b207b40f791351d6a57cc92081bb042247cc04187370902331c4c885a70b1e05a485b863e810702b4920844d010a020c2de9067216e3f0c78681491ecd084661180ac80ff269c3d4808100fe23a44be88da8173269c3fe80b912f502b64d980ad134d080629f897a8283191ca1d4081934e02044958009022e0b3405689b30df24f1436e89af263a2622040c92b001221b441a87bf108e02044dc85f7134e045c906831d040225c424284af0281080600481172ba604544ac849712e502e6042807f0caa4952040c92b0102002408b89a6810321b43d4892b0102091405c4081925621b441a89a70c9e211c906814100fa020404295ff063a0b34ae981ed24e617944d785cb0dde1b440f58ec11ea107ae3778105077600e20a0c009010201fc04188e102fa57fc18e95d31f0a39847a3922d031e434205cc07f0106194c05c825306a60d2c44b8627118102e603f8083049d02b645f8849241900260a0892b001202b4474400991b600241a8808100fe020c14d81eb0172094438d81890f0e1f5c89241eb838e002205cc7ad0faa4492004c009117502b64e08009028201f405688bb122a24ac1a881eb132e484c0e580b90f0e24243eb86eb063e0e241aa8369267507ae00488bb028224ac1a889c1010a020c396858115a223e44b189a7136615fc77740b991b6050449582e9001222ec1a880ad122a27042bc921303961e243c387d7135626e413580071366258c4bd870f0c96292a056c009117602e44e0899712f64a944c480ad0f8604264098952815b270439680ad001202043b5890912420c7c11f9448817302b41a489c1010201fc04185792426072c90787850f021e1c40991030fae0cdc360897b121222e446d872b135626e2056c1411255029636a936680371614166816f24b207bc0b5822f1d6a13bca6993e3040100264e0814106ca006c004944700fa0294022c2cf17c90026056831f015a0024040808500fe39f40228f50815b245400d800912560de4040808500fe020c1a488e912120d5c1998f551d061f140c987ad10960acc4dc872b24ce269c90689b28013006c5a380090aca0204041892b122a02b41bc890906ae3d22056c08101060c7c7a34045831e5122004c0090422006c03f808311d201140848e63017202b2084c92b00fe020c8978e5f0536236a022c9150e22006c474892b294e020403f80830326063c0e1897b008a1b5c19a87c50f8e1eb439082b30c8a0f844dc40b9863e3982022d449015900260048044815b24ac48a83571211011600d95548013084400d8045132e02e431881930e52002431c80ad05864e54382870712563f747bc85b1200d02e600d80090c6218e402280ad00fe3a6474a89b90d2e0afc73b40ada09a01fc395861120420dac4d7823b0c2e0f1c01b81ea808b18e400d80450e56408411d8037015a0c82022c0450516006c15f801b132e01fc05c85af13721a5c72640b980fe39d44dc892b053e23a2022c28b0c7218c400d80090422064c0c7836b0e52265c16183a1031e01143828384808b01f42d58ec302a205146de8f03008a561c08481b7048202e21c2cf91070a3f6a1d0c5ad0b5e1c14776814d00ea380a145c2110036265c145800900fe3a5c2d78e548517006c4cb86310012064c394828b0b5e16b4382903285173e4c2d587051f2d084600d82110012006c1088a150422006c040807f0c6218e41458e471ebe3d741b582c31e9e0e1634b89b88517020414589971e8602042d68f5b0e163d4a1b5c72b0d5a4084898428b842218e4318801b06d6265c040807f0b5e0a2c4dc86ad204244c471b436b8e56265c4dc828b8b5e23a4495807f01060e82108c08101063d3404080831e96265c2d78f3c82d301fc04280831cce035c25384a30bb626bc74982111cb1006e00d858502d205bc0cd416982d2006c042808303860a2c4958915134e26cc1a48eee8517199422688b482d31614b38801b132e05a44dc8963010201fc25a8e4482d302144cb836b003601fc0b480831cce48d47418e53132e1614b38892b070a006c1b58411051611aa1b5c5852ce215941b58416882313342c2819f010a01fc2b48e7321d23604042807f1ca6021403f81471c6614140a98e8e86d70a2c20895108517161400d807d051617741ee428b8516331c2c2801b00fa0daca7d845107b91046228807d003616141eec20d033d0dae00d81690cbe1614042807f09a6159c748863b13122a34042807f1c6613cc2768e891d763a3a145c01b02d2197c03e808500fe0a2c36585630ace3a442498e891d1a55747198e5309e62602145c65f02da161400d807d033e333410681ed0882314c228836a841b0b9423e401b8036198ca7c401b8036265c4dc80ab041a12d44b1420d8102020c7a5825f26321c1c7a940a58b0a512408e820c80370f74391872b08e2265c0b4816d0036) (ReplayFast.packedGroup 6 0x31ca052c9ab0fb2029217cc61105010af6635800517fa0d0c0308b6f06d20d5c63782f900220a040d58a9b009631cc3958c6920a6315415e8c4886870d0c1b4800517fa0d245d9806113f50da650e836903ef0d440fb436986ae31bc2ea82f9035631a4324894686af018400283430bd60a045b78a9b03fa0d5c1b5837906d10dae135861a86d3018498f805d0ebe0b948cd8dc91d9605447d7435780c20d5490e87b286870be463481f7035601fc58642f98ae60044140925d038500461408727002231cca3d82f90686312217cc2f918d60d5c0088c7305020b0c634800503560da403f8b5e86af0044639866316190d0e0088c730cc615ec1a1835716120da654d8c691e6607da1abc2f9189d0d0e0088c7305020b0c5b542f9850200443088c7280230be4002872305021a5403082cf1bee468437383692aa61c341ab805303021b441a187532436035c008436985024684373800505f20184167817f0e162f8c4488c5686af4624167955310a2014c0c08b2080234cbc79c801127390d0e14086e705f20b3c36880050e4e197c1a184cd02fd0d0e03082cf1bee554cb3181050ea6486c9d1805325c219e217cca9b05f20a04393967118e600141a182a317f90d0e17c800500c21ecc63486d50cca19140fb8c491766592c2bd8c5485f30be40028453057e0cc614080610f660de47e283310e161d7c76a8b4d1fb10be60028bfd161a196c6378a9b18d21d8c5d9428180c231d417c8c752c3231d432d8061050103b613780ed03290cde92d8480850331a41408058811b022c04691c885b70b6c9d043338bde0002190d3750b690c2e1d88c7085fb517489393c482e726640b9834285c7148c2a942d79b4e2e72113c22724d50b0e30b8060851701845fa865b00c20a06a6080ae84e74eec51485ed139109969df8735268108d61aa81f31b2107ae37e8c4d046a07ac37e8e9b29b108d637c86db06f908a63098060841f34440ffc485167507ae0fa86fc8013002487e41e9801237d20ecc0092c5d0656004914482af00243b440bb801202ea068c009105d026600490f280cb083c8a08b07054629b2028c48f00a10186032803118de00c46348061063e22fc41c887318ea536437e406580c20c7c30e8065059a4c72032c061063e019431082cd01321bbc2eb957319fa055c36880d10ace1cea04cc32100c10196030831f0c3a02640308065063e1bbc31081578bae24ca04cc06500c20c7c16686f10c3a188424585d70cfe022c0ee8ead0c1e07bc847828a80cb018418f82cd00ca076c245808b209a4b440f7847680cb0184172860506020c7c2ab802480c3018402990b280c3018430e803100ca076c4a682cd0dde055a032c06501322894b5f4065800a0b3404c86f1062659e418b813500ca0184859811f0502122c30e862123262144287939d05c61a8ca239288813342cc03082cd12061872043c00711e5019603082cd000a0b9c029861d03da1bbc9e98313020259e40de80391c42527c032406180620b3400286eb03b20b9c08a805318d207b4030831706260404b3c80391b824a440ca88b11d5a527c04381210b96186c2e380990a4a4b046244195859a1bac1738ae500c30764030918903da0b343758c990bf60b9c0298ecc80c307640f682cd05ce014c375800500c21c8c39584cb0c36055e2fd8ecc80c3076416682e70dd607a406992c50bf61b44820806104ca3bc40ab4061806207640f480c7059a0b9c02981ed01a64b142fd81eb0dd6001430882c518e645b46348a9b26921ca42b9819513ea01820f4c6eb059a00140f49121062907a6375870d03b20b34173830b00ce13942fd861b0cc6214a0ecc6eb000a076415f872b0c221c3400282bf0d52438416692cf046a0c5c0ff955283b300c497d8c690dd62a6c00282e903b20c9caa990d72746014c19c8f8503e245ac365921b03ae00041aa81e90c36114c2f58fb924d609cc3c890f1225608a445f883d0fb250c45fe41ff80a600fc03341e98dd60b3439586110e1a07fc96b41d980622a6c00282fd03b20a6c5fe41d9800a0b0c8cc87650dd60b346eb81d9062e45ac029876c83b300c49d190d7000a0b0c8cc87bd25f61bac166830b037a4734000923505223ee47e881d903d20b5c8c3886885af3f441748fc905ae10f46e083a31f8d07a630d840303d217bc7e442fd80622c32161c6eb059a4cd418941f7800a2ff20d1c64f0daa0a8c21440e182863cb2030c06117f900c60d182e505fa068c6d682c31a7a00c407082c30ebe1c9c39181a3063e188433190d705fa171489b81f686430c7c30e42c385860bf607080310ebe0a1a161c1a3063e156a0d1c0e100621d7c256403f8de20b348b5803e81c3068c37780e08347068c30e42538666091a062cd9d210100c606283b7004600d401882cd07722674375861c818b0bf41668253018a0cda129c2fd04a60b0c0029679063e0d5c1b983210aad0d5e17e800505861ef416683378022100217ec25305860bf48ac82cd066e0d5c1b2d2cd0a390d5e266833784a60b0c17e894506670b9401242c3a2b20b341618401080a035430385f91e7d0b0e129831f05860c861ff861c8587100c145c2cd20ea181c287965484a74564166828b04a618748ac82cd0e56184486084050a1213f4702428b8c3645641668253a0ea17e430390dd17f6)) (q (ReplayFast.packedGroup 6 0x491c0f681ef13d9006e2c2816f04f227ec1ca801b0b3653bc1b9422f8f4e00e20d4c733035108961688c7f07b221ea0dbc25f033500660b785850466299c1a28225003226620d4c663263103a62748b991346329436f85450dee21cc43a837b105a19dc15d80ff20ae19b433781a901d20c3405d4145800a05142c5816b03da27e20a2c00522ea17d41ea8144832b30fc4e1819503a249e469286330c422db410641959a6a02ac2c58c3f032a18cc6a191db0c9e06dc5f881ef2ada0b3c1b5883d0fb20e2c1aa8341045e3c7a0dbcd3515c206543198d430c9e30fc20f8c230fa2350441a85cf0bc5065669a8c3f0cca070c61190b51a82001c5f88349274900c6205803082b3297c89a82ab02b21cdc19b8d091a4a2fc461f8ba5174601842aa800282b30aac977844d187e0d4433291e91a7a34246a1864f1d5233ba0a2c0050bee350c0ac85831a4a297c677866502622b5c0a28c8b0d6e16ec1c995532d7a160c9d6963511ed05663278d34828b2fc41a692ef023215f436b87211d5222f43c48d090b1a4af4a09410d94be33bc33289c301aa07bc08692ef17e217dc60b91610b060d346a181ed00723ad47e58d0906560eb426383630c8e3502086c0c1060e06dc831926f004a001421885f4810f09c413d8218808f0a1c21c8010808301841454003941e000c020858d1c2a070c8578cc7008e0cac0ea8f7f187e3ddc3ab8d9b15c246046df82171ec60c040fc404180060104864830303aa3e447ca8ae1187e07540e183030d2a4bbc50786d508aa102c0868b51028a19246a092410be613540434145891a213489f876f0fa206d40ac943904de0a840ca410d8daa40fa001c003008216a4181873703aa44d415f89551ed9000e9778a0f0b1a000c0e180470656075423f8d428007103c0a2828f00060454086846d23320e5a086c40f051e000c0a292ef141e045416682e72dc255f42e5810d2aba57cc63f8470851f051416692ef141e0d546a1864f051e11b441596e12afa172c238c94719de15f452f446d859a009430296550c310a3e70a8355059a50a48aa828f00ea10d424e428f8c321bbcb2a85fb0c0e2aec21c40039c2a1c44147942908da0f940018f7f08e2307a236d429233243dc1728246851f283c1479199114a0e5e8c08024851f1b547708c1f072e2864151864f20aa0a3c6774047808e11dc69241459d3e11b2023c041198e42bc0238e9f0e720f9400190f7028a3af2207ca0f25de2f3c5e989ff081e2fb2020c04108f217046924471941e11c48ed838c88e31f443df84711a1111e62e0847783d621b43df8cd119ea254c526447199de254c52f40418082011e19883748083160c020837908da441439c80472bfa051677d81451efd011e2c1804108da441439c837907ca57f475e885f2c66011c479446d86f20c943ab846b8742290222dc8bf1a81114e1a98b42810f07b404344418e3a041c612443d9baa3da40a38f0e88330b34aff831d22d64f4a20bc2cd063a240a208c6cb09ad101670086f888070a6c1518b1a85171bd416b805905161882200c9bb00210ffe3278c9e878f1b7c5b443bb968650c456943b381ee2e6216bc6f5000a00442a396ad10e61e741928b99186603dc569875f00e2556c6f28b430ab637cc31041718b3a05c416b43a3a0021a3ca8490051d02116c5b043a180063dba1c2c4ad00210df62a1801082cb01840b2436b91fa17a21b4c6ef1dce0414088819c86af12cc008433b8792004217ec3cb28f20cea16fc48d0329041e16f8107121e26c2083c1ed2bfe041c3d0831d095e0bf2083c2df0fe60c74ae995ff006a041c08084af06ae365c30c4357a13217ecad442df863a574caff864502f20b7c2eb83a90202281a16fc31d0fe6574c16f81050dde12bc30c42fd8fe6186216fc64502f207b4aff80392552574a159cc511445092690e823329a2025ca0740fd815e30ca07bc2e9015e30cc1ab82e9015e55e452982b301ee2d0c17e8ad281ef32942bf82e901fa17ac17480b70dbe03dc569931f222e2cbc0fe800103962f9c16f82491a2103f605b8d332502364c07e42b385d202bcabc80b70dbe0acc1b48d330df221dc3ec80fd81ee03f21b4c2b305d202bc52995790dbe02dc07b8369222d0ace17480af14a602dc36f8b43056658e443b87d915a644941b4c1cb0c663442159c65d1a660a7c32986f91e2a21b433487a9089a18fc4c78221011e0aca1abc6df05d202bc37c88770fb221cc1bd80b70c460d5c4d1957914a60e1c1c6835d01ee072c5a18d1112e234cc828903b091e56540ec43578dbe0ba405786f910da1f0405b8ad31a520a8c14d8d33168655cc2ca822120722f9a1a1caf918f5064e0f681ef0cc60b3c1a391892462001415b82670c264da40c98007277a05243ac43318c2a018217cc41900210af61e584d88503303442641f78b0a1994055844907a6120a0d5c01100c21d7c038953906f23772008c2f9143a00145fe8281057a18446398c6903ee1cb40088a9b0e5215cc0d581a285f307dc00894fd050107de030800517fa0af41408611038631a436a81f715362dbc63182bd05021b9c63982a30c9e0be4b268bb3059e07bc62a91ab00fa12ec62442f9953631a463982a30daa0e0c0d58b0d057e0d3c19881c3151507de63182bd143a31a40e581f70af22a6c0d580a505f2) (q (ReplayFast.packedGroup 6 0x123c24a8ff71ffe18642b0907481a30c748fe96be814f0254018811703d621b4439879d106a0ba4aff8adf063a58040f888bf2672021c00081d704121e643e68674812b00c408b81eb10da121432b87bf106a0254ae98115117e34fc4868cb505fa33b204ac031090a1cd408b81eb10e60decb30829300a30c741cf403f8e6a0c7416683992c02435c188941f1c2500c60af805103d621cc1bd803f20a200c201fc1eb10ee1f64439837b0f3a057c24285a901c6059c22a80410816014401f80652c860e3413e81a7006240ec24780eb097e200c068805b11ad00c60f5886d106a057c24280950b52038c0b38041006222fc0538d3e80a3057c24281ff03d621b441a80950062010402880a794e6029c4548b3e83ff057c24285a901c6059a0c1c2992649057e0718031007e1bd436980411406057c0ff85a903d621b443a8877178a20b43ec8b07163e070c206884d0306191485a89e283ff2c1c0af80410816038c01f8b4f00ca2394536864f02ce11540f5887310ee536c1bd87d9039a1d1496488ab13560d640f9c48f111607620afc03115e9038e018815f01c616a42428af502be038c2d4848513ce057c07185a90a2a01040f588770fb221d441684850d2a00fc58381838af2102c2d486f503962394536838d07120a54150835b165a2cac67382df0605057e0c1803102be55d4125803f0da607cc0e193df109907ce31981830062057caba824b007e09320c1c03102be55d40ff81eb10ee1f64439879d04961ea441a803f090a162402082cd04e6060c13a88bf28624ce414d897d04320d54233808f03e64ddc9258ca723ee50a4b2a4275954e0f6c55b42738c6612120afc15f090a00c45018273049600fc242824d8da60932139c15f090a23ac32d803114e601041fb8b3e849b30341b5884c849721b40f541ff97ea057c02c41838b121cc493381eb10da20d460c83db117e30120b3c1eb10ee1f64439837b0f3a21b40b38c1907b630220b3c167196a0f6c67641678082102c0b38b1f053e414481d83ab12d6123c07584bf04fa069c40180d100b623220b3c031007e0f6c2948b2d00ca119a071c1ff012b07ac4368835030602544eb8167117e12f49dd9253141902560c180f7007e279c0f588770fb221cc3ce886d0f5220d432b89d5097a50c499c91250536556c4be84dd0bca119c1268219007a038c04a85d304ea1d6c104418383d621dc3ec886d0062092c13981830566312c0fd42b38afa2ada139c2730afa2cb2139c031140607ac436803f0da621343248b2d181a2d2c92d8b352926422a125cc190afa2c1c0b3c1eb10da00c48768bb080a322fc61c403180a2070c028805903d621dc3ec8875105a121401f824b0caa193c0b382730566278c58188e328721514863922b232a12340da803101d90ace0288485049619540038b1e84e7014410741678496014402c803f02ce2334589901b1471092e01f8c4680a30144a23801d046b05bc5ac82db017e3ae2028c051015e07ac436883505aa437cabb85cb02ba08d4003925b282a179211ac1eb10da1e0c41a85e50e36195453f8a390566061e08c818680a307ac436883500a213741c3865724e608d460c81fb14c201043098309145108d605781eb10da20d42f286b30b9617a493984dd05aa00fc36983c9079621340088a61282224a4377861304961b4411a8272870f13740f5886d007e535c4e783871de6276470f8b10870f29fc9c340518c6601440f5886d0f7e0e1c0f588770fb200fc4f383951832101c4ae439583d621b43df802912a6193c5994387938a298c4a98a6480a318cc2d4803f0cae311c0f5886d0f7e20d40288489097a22fc1e0908b14ae254c6724051861214fc028430983d621dc3ec886d0f5230641d583552436088442b40518e2a00fc020840b0cae07ac439837b10da1ea441a962700ca26844ea90252cc212f4028897c859305bc5ac82db045d092e01f81eb10da092c41a92d50bd215cc0e189c90ef60b22125c835117e31e451b92d4807f529ca19932305ca047c18482cd00821c740f881db1f0a4f5c0ef8057031e240c01f8613057e01947e68fb91cd6092ca6d430997ea02bc02282a915d60fb457642c98652090420183870e8a136c6c9428b85d21b7c184811717ea016405785890ef61be44368877106a1f6414583290bd20b241ca83cb15d609041c3c403070d0e565768407070e3062164c2e92d2e0f2ca61428b8dbe0ba408b86f910da20d4184828b2d2e0dcca61428b8dbe0c24174828b022e0164057858917ea1dec37c886d106a21ac3db865f1a6207b40f7839505de07f41bb8e250bd20f04164811d07e602fa1cac6bf05962ef42f242c98dea1b7c174811700b202bc2c486f910d61edc1bc832505ce0b24177819f04c201d400a43778b96175c22585e486e719548f1436387da2f42186d40919925ae2183c2e9016e011418382e9016e0c341b194be86d72c7c2bd8b2c86c71b7c5ee933f0f850c365e8857b17820aa45f343078dbe1be443b87d905d20aa405b80450e3e0c1c2bd8aa708862f02183cab708862f42181c5370b690c061e2801085573e34816428f851e225439a858911410a3e2c4826324150a1e2a782fa84f30ba40df8d3a84e3471c372426faaee16648a391eb06ed097e08c89530a564f2a112c2cf044a001c6578b1d0466) (ReplayFast.packedGroup 6 0x20b412286f5097620743d08039004654042b794fb0b1a16cc19080eb015e038c06b8269264e1bc41fa804703a6319cb1e902701320ac44578e04813307140e8809881c7161497f8a2d137e128c2aa8046815f0ae481b40a9a302090c6904095835202da017c02f016e1ccc04a8645215a31e204ac02f288e001c98881c314fa001c6d28be6805f02540f5886d288e1bd400393110da6070cb5c884d16fa574c39995ff063a04740f88a052cbe00bc5ea8555027207e204ac1eb10ee1f64018864518f2162c03992311c2101ce0038d1100b3001c0e89125168501462c68d8e8063001c5694019a50e3b9a003c051003202bc01880591be6001c65a8019015e00c45fa811709f201440038019022e01cc5b0828b150d01ce3278051003202bc0188bf50c46045c003824516f21b7c37c886d10d621dc41a87c10f6e1f6427c8bc124e613da028c019015e00c45fa811709f2006408b836300a215ec7688349078e1be41ed886c80a30d8c00c811718320d243888655015e00c402c8df30da61014436884d170a0c1c676401983d621b441a807306e6025402880310cbe140407680e300e607ac43680071c4a2f0405484dd251e006451540ed80e607ac43687bf106a05c409380e303d621b441a8007006203b445f825d24f62eea076c00703d621b441a805100e6049c65680e30f7e00c445f85e517761af493d816704b627841328c950a6e03b2093c0e300e607ac436800702fa0f6c5e040ed824e1382071c07303d621b43df883501c603b40b8c127092d059e2b9920b038503b602880e3012a001c71280310cbe14040f5886d106a0b34aff81ed24e60ddc6178caa81c71c44039805103d621dc3ec887306f621b400386d31c4a02a41a4884d285e15eca82895f030614fc0e68041154e102c455841f221a07cca2d40a980e6001c1f68c08812b001c03981eb10da20d445f81eb10da20d41b98cb080e7001c6428073012a02a40f5889d10d902a601880a7a37a0062051c2a3156d025603980510dea025430c803103de07ac43688350146574c08e81ed117e029c4ba87a0814f07b4ae9831d059a07bc32f81790402083430088708147562460c409583d621b441a889903d621b4028800707fe20d49398073006207ac43680510a522f14668828f0da6001c1ff884d183200c40f78d31059a0ffc0f5886d106a00c437a81ed0bd20ddc7568ecd08be1bbc66f8aaf197a516a039c051000e0ffc0f5886d106a00c436984dd117e179493985cb00e607bc0f68095178a2134668857f146e298418788a715590256003803103de01cc02883ff03d621b441a85e50b9649cc4fb8a332ba61bbca12407380a2001c1ff81eb10da20d42f285cb24e600c40f781ed00ae1bbc513405183d621bc01886d300a2137403980950146195449081c3113e1cfa051c095000e321204ac073006207ac436883500a2001c1b9804108161a540f58c0912be28ac04a8921193502561a888770fb221d441685370396563c6738389071a12340da80ec80e700c40f681ef03d621b441a88bf00a221d4416800700e60dcc6048cb11be6326c80a80798b1a0f32039c1eb10da20d445f805100623064039871d069249cc6748bd10b2a338a039c1eb10da13740038031190a2f146f98cd080a31ccc01882b700a100de0fb823114e600e2011c023006e0ed41de80471d5a1552003c007008200c433292ec800f07ac4368835117e02540538041006207ac43687bf02ce07b40398079055224dc00380310dea1cdc89a4079909e00e40ba957714b233a44a98d0280e700c40f5886d012a059c33286d32aea01cc4908c17175a01e438d952e80f32eb4aba886f10da05c439f40738552025405380e305520254053803103d621b40b3807303da02a401c80a30386023caba82cd0f0621bc33286d30b0613542fb847b175a4274222873f03ae01e40ff95f702ba062452c41ff8aca13442d341d7a13a070c0f58875105a21b43c18031022a58cc220858d1492458c3708a34814700c405186650dea44d42c18737063a44041b795dd0e2505c620691ae80e7025401882a9014e01cc071c03103de01040f5886d0f7e20d41e080e30bce17a462686bd0e36137c674416783de057e055858b03da2692053c1eb10da20d445f89b4812b422c0538031066e0252079c3d307aa038e2138e7a812b01041e983d50062029c31982a9000e160c22685f7010e4bfc680800d0129029e37a86190062010415482cd0cca140437785d703da17cc76640958b06267c75a95f3248226441d691f3215e1b1406b842d0635021e118876080cf007c332844d1d6a05c483380a30c7900c60338087006202545a5865b11d6045cae9831d246204542b98bd5166a38745964095810e019c0f5886d106a195c242804124e625c43098d36810f07ac975886c80cf07ac4368835117e029c32780950062045c0f5886d106a0ba437a95d32bfe0c74b0081f11f0a4a9c2f4800103ae078411386190dde10649c58371010e1e643f680e30cd2594403340e383d621cc1bd8db71f7e08f42ff8fba810f07ac4368835254e21cc1bd879d05d208141048297010e5982053cb4f012b029c04a84850cae00c408b81eb10da20d417486f5008257fc18e82cd0816580486b81f1254e22fc2f2800103ae174413d80f304121e643e680d10cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x472a014c007007e0b5c0438e9b0012021c0068029005e435c8c48589059100be006800f000e00fc16b80870c2616244838b87065216a420585eb00620db4a0486f910e60dec01d938716fa1cd4017895705ca067c27f82c7019a256c62e403b801e001ca5f4029800e003c57f800f000e00fc16b8613001a0ca4046803f00ce001c01f82d70c2600340078095170e1be443683290076336c0148a52807700340078009000e00fc16b80870c2600c404a8b870df221cc3ce941105ca305c86b813b28124e8cb50886d0f7e21bc0598717146201b446796890076288c52889dd013a0a748128341043e118c1c7814d1c9902767c28631009200aa01dc353007501b600386d300da2cc204ac007007e0b5c74d8086811b001c1b6952114f9021e00396b9006200340078007007e0b5c309809480db322407a8a3c801f0024007865d001a00de2268ba6801f002403680870bae0234007803701b219748bb82cf013237e422681e3013902662eb82cf088d021e004806d059e003c2eb808d018205ca036c009006e00fc37a833f0ea500de2eb808d0186034c11b88d8801b002400682330bae079cb4082cf03de07b4072400d800e002401f82d7006e01b48ba968118460032036c007001200fc16b80370c26197c60b806d170e021c37c886d03da197c60b80071a6616343698be727ee4a040f787b5079a294a043c007007e2e1c0038d33194a33ec68893f7096a073a036c0090cbe00dc60b8007007e0b5c30981c300da16346998b99194a344425a86df0a8a421a036c5d70dda1334368906d07f65a0477c852308a2042c85e4067800e0eca01bc0092d02001c01f82d70bae01b404c80870362160c2ec85f3006e00e4033800c80db00fc00396b5001201b4334867f0062001c6998be718664a041a4839080db00fc00496810cbe175c01892c709f618ec1168451089e01b436386d9013d02be0038b98813f001cb5a82d70dea184c37c88770fb202bc2c293190e6e1d9c06c809f264101b600485d70cbe18ec228803f09f658341bc80072d6a5a0416b80310c1e249430983fb085e2e1c37c88770fb201b42c080af0b8215842b290750f4e2652057c00701ee03f49e4910d172d01b6003852d04ae347201fc2cd015e01b406880e3007e001c2968031012b02540038ca51686434c69940a9800e1454652403f815e038c03680a9007e229420c40a981c6001c05780d1065200240f5886d0da60afc09b80a901d2462411a40a9800e0ca40f5886d0da60db405440e9941602cc57f884d26f63532071c613008103460208613000e02bc0f5887306f600242eb80310aa219a4066cb43032e34ca05dd6810bae02ac1b440af815e002205bc1e704664f3a057c5d70dde1b4426a968103da07bc3d040998bae023406180d3045a2362036d31d001100ce019801f006a318202ad4a7288e50ca017c7352b0e47dc172965e801300bc004800700aa016e2298a5280ab001c02a805b2622001c77b405b8012001caa64055805e001c182403b92a62cc2017c009000e294c66d802f189a33ec36e86f710da1efc4a9402f80120104018802f00763a6c0f682cd18b500ee0038031001200bc16b80b70e6a44d4137402f800e294c68885791a5e1b4c66d85370dfa21b443a87bf108e20b40178ca50f2e59bcabc81c90232579c339905709c2115c69986bd2bae18a2017c0071a22336c020840b14a61154011c5370dfa21d4416877310da1efc2bc800720fa072408c95e712a619cc0ad842509c2123403681b309920f442cb881f0fb900260178007004600c40208055051e26a46978d331a22016c5cc963910ea20b40048be703de07d4092803b0b1a0ff2004c007051e34444d480410816336c0e180090077161405581f707b9002629b800717321b7cb1c886b0f6e0d841658875105a206c439837b197e329407482bb0cee03fc67d82a5019a04b401d800923fd016e01180071a6634bc4d4802f00620154147804103d6574caff831d10da21cc0fa81ed022a047423e8cdb03861efc423837b09ce07dc65287a11c5234a202ac007168634cc14e8055288e2f9a02ac0071a5e2d0c111834b282a4c4402d858900aa501c1aa86fd10da1ea43e082511f6e0cd202dc007262207d40e1938680ab001c0208735007e501c66d8b9914fa1bf436f94bf10d638e440d8de2805f001c01180310da602dc17481eb10da21cc43b87a90f3a0dec3ec802f282a04dc02d8041081634bc5a18c33077634cc0cb903b069e4494a3e827d0cda05040e681a703b202ec40687cb097e11941b3402f804600bc33284cb016e0b340f780ab000e34bc69988b31a521bbc25d813f2aca25e42b390c2805f008c0f5886d000e1b4c4d48d2f186634cca5f801b2b020502011c0230c66207469e86451be601540f5886d005e001c98886d3013202a65be94bf109902663198df31c7e2aac18e80d10b36261a02ac02f0046162405b8289051e44442fb8ccd05ca02c4982402f804616246e99446804700bc33180232a9e02da011c02f004601548de801a8047008c0204095800e3442011c0071a2200bc33181ed012a02a40fa858525fe07bc75a82cd0dea008c04c95011a020ec43788555151a07e204cc1ef03da36e41d7815f1319008e0e1802f0cc607b404a80a903ea1a542c292ff03de3ad416681eb10ea) (ReplayFast.packedGroup 6 0x159471f896101ee574c1478aa303fe511a07bc1150b12066479491f7037609dc0028549152201d49968565071e3174b1f828f09fe38fc4b085a90a0e26642b181ff009e02c422a91930de617ac07b842b204e19ec0f541ff8b121cd432185df110906ee46581f9051e1cd41ce82c1022a16240cc81bb283a5394322828523ee096471f8d710aca07fc36286432ba606641ce829302ba023c014800f001a0254665834b244a09520ffc1150332158c836888481ef03dc21e41f98b12333408a8589033205bc08a81f903fe425c8fb828f0c6602c4ae990cc83ff16240cc81bb1c7e166c2ae41f98b124dda0fbc40b07a107d620583ce83e7102c26041eb881612fa0f3c40b07d10046210801083af105400841d588360042038c0710021074e29e8010839f14d400841cd882222320c1c3490305071620b95d2836b195425441b386924aba0d5c6d5128106a61e183d6834f3e0442141619d7e058461d419380b215f403c418980364872089cd6d066635ba086cf730e163e2a060c1950caa0272045c4f9049101ee16e83be803700ac8c4801b00f624841aa8cd903da07bc1678347005646244f6818901ea01ca03dc23300521c3c045892106aa00ac0ca86d50c92006c039c087014e30ec02c402b800a069c01480c1022606ac9c28233032a184c0af85cd11de0adc331802b2b9e0d5403d858727d6011403980e50cd218aa03dc07b034e00a406081ab2b9e04340c9402b834e00a408980c1045a06ac06a890f056e1ccc33181a927d612bc8c08637073a0b648e685c10862096c172802a83531154ae78193834e00a406081130356035430982b70e66198c16c8dfd23021ab431b85712ce61b1c36784d30aaa1024682804680f7069c01480c1022606ac15b8733073a0e7c12d82e500f503360668045005e1954011411383664e1415b81a70052064c0d980d501a6448c02780c111de243c39981a908e64694ae791cd2216588408941a9856e030433181a9281d044e08983a8836703040d380290357243c35840c18182573c2578193063a4332060c1a7005208cc06080c3095e0c741c095ce834f4da43098623056e1ccc33495cf05220e7c349831d032a0e040c9822119f1001e0038278832b001c69a4189800e08920a2c007028905f6003819482b3001c0ac410d800e04320bcc00708b505ce00381aa8007001c0014171800e08e20b3c00703a9057e0038d3a82b7001c4f84149800e283a0a0c00713c904fe0038af28273001c1684137800e24ea094c00725dd049e0038954824b001c8ed4117800e2c72085c0071c31041e003953881fb001c44040f7800e547207ac007287d03b600389c281d7001c4de40e9800e33ca072c00716ed038e0038c0681b3001c65940d1800e2e0a066c007159102be0038ae08153001c59c40a7800e30fa04fc0071a8502760038cb6812b001c5f8408d800e3422043c0071a4901e60038cee80e7001c5df406d800e2d6a033c00715cd016e0038a8080b3001c52f4045800e2a92020c00714d500be0038ab4805b001c6754029800e3502011c5770a720af2007c007174500360038b5080130b543684007800e00a466d800d1a524f1443a882d0046003c004802d186640540f781ed00f100b6006802f0dea1ccc30c4029800e008c0068d2900522f9c0078d11051e30cc0f78df31a660d2436d836d005a501c91094bf03da1cf493c40318cbe4c62017c009001e197c98c8022801f00bc0208029000e0db40078023001a00c46948d3317322f9c597834b18664f14a4b804510d900be0178041800e2d0a017c031053a003c0068031000e34a40178b98801f008c00780090cb65304020858b11de07ac43b87d90062001c0398c32808b001c36994bf05010106003804100522df41b68009001e196c0f588770fb221b401180310da653040e1884d1652011432c805915f90116018800700e6300a020c00f0046002439995ff1d6e08aa014c00d0dea18640148023001201140048023007f16144774029804600240538b470012145c16a834106aa07ac43b87d9000e0eec6194023801e00a40f5886d0012001c369865b007e008c28b81072462294c2718be6804700fc490803f03da00a416681ef0012008c8de81488047001c011803f27f207b401482cd03de07ac43a882d10de010400486d327920db439f805b05ca29141868d110b6a16e42c696851d6a019c37883eb02660ad2033c00727f216d42c686f50aaa3b141a1846108b23e1c15583af07bd016e01482cd001a016c4158a0680b700a416680070dea437c2968a450d4d00fe01f8023015200a418e8bab005100fe4b880088047003c319804108aa102c018800719b6294c0118d1080770a6c5b3402f83fa44a49e24029801a509c020840b001200c40038029048a197c5cc8a531a5203dc1c18c171a2207ac2a2886d10e621ac43a87bf0f3a21043db882d0ce6336c0e485450af207f401181192bce138421284610d7a1b04094874f04324ebc3e482ee805301040178455000e00a42058031041e294c0118cda805f00a400694270062001c057931f0166083c6528b43181a016c5298d29205602440fe8d4a805300244b8800f88460036003803f05ae00340078613065200a4167836d005e548457f8a7c805f001c01f82d7010e00a416982cf0d921b3c01783fb0a92)) (q (ReplayFast.packedGroup 6 0x11f45b68620809b000c093800d015e06cc805962902be00a411085d70361006e09480b50119000e0268019012a065403c80930dae013449081c3003204a4331801f016e000c08380c310fa440c05390550526230c04e8583001e11343b581ed03de006a001c0b701260134490801900c203040a483490172161445180e301e6000a060c0b701261b5c026892103860064094801f10ce20e4331809d089a422467e83c110f2057a05bc093009a24840e1801f0052173c05b83c10172029c04e801902521b5c4418787109a1f4449086630b0612ec23d843b2492059c1c48059065a061a05cc01902920d2425d80e2816f013449081c3003e030c07d4093832a024c014804d003204a400f83cb014e0d2448b808510721f1c43c815f2ae608841149039001d024e053819506924f02039c13109cd01360268633001a01cc07a80a70386007c03c80af010e1b5c9e84073809a080c057800d0386029c039815f032a086c81481290172059a041c633038501ce0a080b9026d013e1118082809b01340a080af001a016404e8091014e0a6c03c801f032a056c77594750f5e1ae4042404d817204dc04e80790af606540ad8079003e161407d84d90ef604c201ac4cd2a6d007e060801f006a00ac0ca8649005205f40ac4003805600646118555000500d60ca8657001900860048020803f027c3278194803705745a9856f09aa00e200cc009124201e403d810b01d6029c02c8195003200a42e7864901ea002400d86950daa064c122808702ce219c39088390fb21e2400f800f24361cec039822102ba0d741af862524923afc0d6838d092a046c3a180df23f216dc43c81e8803f01e4053807b00b2065400c80290c9203d436a811902c100660c48009820a045c16a92470012040c02980188013041400f92010466045c9fd95a305aa491c32f803505fe285c8db85670012175c30c4035a166045a00fc105022e007c01a90b280330b54923823327f6197c28083a908ea005c2b38018806b0b54923823327f6197c2808103009a024a00fc1050cbe140408b804f006a0b549238111003e197c2808ee70c31013e16a95a305fe02dc02783a8822f04e408b94d100f60414119865f0a0205b4a07804f03c6187c4c280391296491a0b6c1050466117209cc11729a204146bc9200822f4874082c07b032606540538059020a027a085c05906a2029a082c0f5034602ba080d0a912a5031e1578be2816b02ac0104099899a166491d4021816a186405a8193032a336409c8099005203d40108141220e219a010c4cd018e008400640c78dda464a010c2cf016a02640ca800507f61bb41f880f50042502c248854900f2027c02c813105e102d606380b50c2655cc0308005067d02d60638101016903761678c3b24863afa05ac0dd001a02d40ca815f015e029c0b3902881bb057c0ca819301664e8cb5080dd020a0164006809d02b61bea06ec0dd02bd041608b81950b9a3364153410192e2031e0148195018e05040c993a4818f03d40ca89cb018e057a07dc02901ea062a07bcf6f1bba385c0a687951dad03be8f5917d0e75037638b80c681934e9401440c78326003456e805881870d2405340bd869e029a055c07b0b0a02aa00ec1a5003902e603d94470cb60072058cccd030102ae0b782cf145e0d1a00ec16f0b0a02ac05e80c70192032c00e94e5145902ae2c287290156539405c82db16a602c426a822e816316140618b5305b601ec2b5856f0b7a11340cd81990f4e561c0588a130072534408080dd048d030e36586cd0fc615ba05cc58500f602e4a0c856e817302ac05c94e50b0a01ec077856b2142066c3d380f7068e05ec4c280c3089202c207bd34b212a11244bb898281df01eca0c40b98b0a01ec2cd856b269e1b3c227908281571614394807b288e02e4055844f269e15bc2538c968173571c1a383450d9a5972055c58500f6511c5a982db033606643d38a13130a00e41a394ed09aa040416c8cc7038215bc0778639020a140c0f2824681270ea400b86ef016d01ee0b7807b0b12066c1678ace80f701ec0b7809280f7247c03d816f0b0a02ac39b88f9017213342b7856b287a0b3ca4f40b98b0a02ac39b872902de02e42b7856b093e45e40db8344817303b426984d501f502ae2c2816f123e027403d808701da06540bb94ef017200a4055808d197601e2055c4cd02da15aa03dc1bb02de057c0ca84550126027c0b5807b0216056c13f409380361cea03dc1950156027432a815f010e03b404f816b00f6494442e407b846601ec32f8699057619a41498093129d02ae119865f0156162c6e280f71aaa1cdc1c981a68377247c04e417b868e0d140e0927c82db16942d18a2c82d7027c25a808681b3036407182a3008903deb3f858b0e56006c35084b702d607bc78f400b800a10bc44d859f000a0fec28685110a26168439a839f0b924d1c1ce802505c2157c35686d11512002a078c5810b32393a050c5810b3213342a4856929be15aa04dc005050e01e400282870136046402c409b8e6a16242e28735022a47dc07b80f1073a030c2c4819902f60a3c08a858903321cd48fb80f701e20e741cf81f929ca028404d8e3f05fe0bdc2b1816d07d6199a07bc1151e5216240cc828f23ee06ec5488075265a03dc2b19209067a0bfcb0d40f7822a16240cc91f70376) (q (ReplayFast.packedGroup 6 0x554c0ee80530302462439d810300721ca40c892a88017000c0058355003a1cec90d95532312040c0ee805300720604a7e92a8803b000c011800f0c2a4c7c2a7861700160074a9196b72d6a00040fe8029057e5ac457180211ac62e84015c0030e5a0fbc0d540298006003c00e800b00461854b5b9523263e00040fe96b50b9a22c4b4a872d0a9e1c34364904505ce0454b4b84c7055a2de2011c00300160074007872d000e1d7ca9180712d2e5ad419d8ddf0c1641141eb4021853a00ea005c01d0015007e2788ad4803b09dc001400b801e002c1bc8003000e153c167800f0e5a29bc2e4401ba2ba3f8200ccfdf03aa3f92005c00b001f000c39690c10a9e0182005c0031162002c006c2e70f1a4672005c003116257c4235854f0ebe385a004d4210005001e00182cf000e1c2caa980530e024a6c3af800b001a002483a8384801b000c00580070e160b3caa987010e0a0014030853b23122144368800f0e5202c43a9921b01ae0a4479c96b3273d002e00180070e16554c8c4800b001a003c00180070e0a186c46a806e801f014c0c8858903be1d2c2a9400d8006001c3859553001604740308005059e2f8c3808705231241b419c90a70772186c46a8df317720b8a005c003059e001c385955300a61c0400280610c360024368919304d64264b5e40098d965092003c2cf000a01845f18003059e001c0b287030ebe4a6c02384cd021e0d92003c75f048d000e03c86d7015e0024006800b000e000c007808d032e21743df895300b202ac010400f800601e436b80af00120034005800709d202d400d801c8007000c00780af00120034003819500321e7c0af401980120654006800b003e02ac02c835301920024006801f015601641a981950cd202bc003829d0bae008c9458019013a1ae43a8402380120034055805906a602d404680af00f2001c1108e1b02121eaa00fc009032a01e436b80af000e003414e800b003e04a404a834b0c1a00a42eb8c5900330654334800b003e4a2c0ad9070800702bc03c86d7000e0024006829d0006007cae995ff022a008c33481951f0a07c493d81e1025202541a5860d00524a2c00c809c8047002400380032bfe01e436b80af001a002c7c2927b004304a400ec0810129002e00180070386002c0ca890d0052064c0558009001a02bc50d8094801701e42bd809c801301e40ca8007001202741b9883b105a205c400857b02b6002c38886950006007c838834d00b20a3c0b5808708d2302c21d808d0b0a13342b4858d026203fa005c009013a001c0ca8695003e15ec1e58373107620d440b885d001602540b5807b0d3a11bc02c8293011e480407d818500e5002e0018005000e1a5404d8619001606d200cc57b10ce1cfc41c8813092d002e2638e9b0119002666c832f0012000c4868087028a025402c834d025201e400f813103923aa4af480510119002602c81930006051404a834d0252007c433883902f20652003c0af013e00240058007005a0062003c0070656001c00195d3022a070c015802119a202a407484c7032a580400e84e0804301e400380032ba60454015800d011a49c40ca9601003b205441c9339038a057a003c00300564bec0018bd50006001430985f7000600ac05a8195003a1ccc4308001003e05c400380d100ce0084036401d800600ac020805b0696033200cc007001d002e0048003013e00ac00c80050a92351ca0882cd1d9e002c2e04019813e000c002801d00f1002603c809f001200640118086805b272c00140238006001400ec613032a057c2e6808d0a56081c319809c8033000c00280f1010d002604f8009022a046400e801880430d2c01180e4803b000c02c803f0052000c18e8003292e00ac05a8095001e00340ca834b003e0274958804f1066023c2c291031b46067200cc003013e002408c8059011a17dc2c2809d11de00a465d81948013000c002861300060c7400480190392003c12f808c8033006400140098006002400cc53900b216142fb88ef013a00a483b81948013000c01580b502be15d407e81c9001a17dc04e8091031a1e1441b93390329000e001809f00f2006402c80a70dae00640c98003003e0d4408c801d0012008415f8127005a02bc711821105ca3542016c3550e76057400c81930202023200ec01f02524a3c3e880af0546257200cc003003e00b4017801d014e01e404e86d70af60064006803501ea4a5c1aa8037119a025201bc0a70032003405e802901ea02143d7829f22ad00d6017801d014e007c001802d00f2027400c800d053e02f42bd86d701da16140558129010a220c3d7881704aa023c0cf8115023e047497a83a9006a023200cc0a7003202540948349010a1f640c1891706f620e42bd86d701d602bc092910d1356498434d848f03b21f3401b86230cfa23740ca403780524ac40ca401d809a00bc00e819502fa00a40578a1b0019007600e865d000600b430c85850a0201845bf83f7008a197401b404d803a0252022c0bb1cf500be001809e805b00b40558094805b029c007804d01260b2c1a483270386041c0018325005a011406c80b6805b070c001857b005a00bc15180b782e6001c1388e9b027d024e1938379020e000c00f83251ad60494b25404d864e0de40838003003e01340be8127057e2882026c0030386013433284cb064a) (ReplayFast.packedGroup 6 0xc00080610c2a00cc2a696bf2892014c08a800d003e0b0c16686eb003a14e47f38747062e06f400a8c351866008c3f79543181244b448f82be802b000c00080610a9a07447bb400d8006000400f806105860b34375801d15be00348598115002a153430a8ab70a723f9c3a3831702462a3c5698ad503a24a9c0aa8773107500560018001059a0054859811d00c21bac30a8b64802b000c00a800105862b7c00f801d00162a5c4e68ad31ab2193c5478c1b227d006600183310001005600581c2801b002c56540018006006430b800300320054000861515a9000600180190c2a000c010800d00320054005801b0a9a33fcaf780010e5e597c014910b1542296c4ab824504c60984218842b019e00b45cd812d26323c7409785af148d00b679081471bcd00a60009553059e014c014843f068e05bc937402994b6000a000c021267a000400680150016534458a837f06f242c404b91810d22554c16796990112014ca3784131f9e085c034401b8006008400682fb0d1653448c08246801b00a400e800d003657c478b401b8036005401481af19fd00a600d8019002a002c68c80030a9a0074706401b8006185400cc005003a1d7c6ee8019003a001400d8005003a1d7c01a8ddc802b007400a80050bd6008410a8001005256c43af8ddd1fca07548ae8fde805300743af8ddd0bd600a48c18018805300743af80371bb9005600180210bd60854000801d00521ec42a68617002a42c493295b1085e144c5204015800600a42a687b10dd2008412780150d1659e41bf8379260641940dc81df00a635ca00ac0030bd600a4016854d120a1ec40108215000200740058feb1fce56c47f483f9085e474424d8ddd1fbe3f9401e85ab19a205a41e58a93002a07f488c849d16e500b600186170a9a1ba4010869107f2133428c4029800617ac010801d005a00bc17d861700521a4458a84a7094a13aa014c003005e0bec016801d001600a401c823f1fce3dbc0a9842f1bb900e600185eb005a00bc014960300724a0c2b8856d0d8e29a201cc02d005e00a42f5801d00723f9c78b84ed1fd100e600180212c060bec58a837f081206e41db85708053000c17d80210bd60854000801d001656c4345823f005100be01680210bd60854000800b0a4a070c0178ba9007210ac0898437086201dc01f858d22f22a84243849f2aa604540208f231ffa3fcc804900307ce00f407381a108ae3bf43fb87db0fc2200c0a381f503ee07cc85d847e8083017c13d85ef1e363fdc7f68ff501ce3bf43fc812b02ad00fe00180210bd6085400087750bde3c6c0a3810c8073000400e842b2b6100be01680210bd60074017803b0d22035425384a5027a56d47f4402f807600842f5803e805b00842f5802d005e00e401d803f8d221a2406a8b151546554c167805317b2000caa980cb020649bc1d48a5b051a507201dc617000500e600186170bd600743488689090e128425286231fca3f8c7f083a70862079c7ef87e50fea450a017c0030042007400582fb0c2e1a4467a8b15094e00e2016cba9004217ac10a8001003a002c017803b007e3fac791826d005900fe00085ef08563c6c016c43700ee051c016403b8006007400582fb047e383467a402f805e10ac217824680733fa43e78fe6805f00842f582150002002c7fd8cf5005a16bc7fb85ef201100b67b985ef1ef500a600080271ff613b49a84021800600bc0028291050600e439787b129ea00a400187b10c2e2b7c4fe8b75004100a6001802f050600e401682fb000a432c0008291011210ac0148003005e00e43d88d0f000a0a0c39782910c2e53d467f8b9b0ee234e201cc02f01a60de4aa982cf24d205d4029816f02410016002800706f100de7f0803583ae3f92017c0d3003a0e8407b402d8476000a00ec00306aa0074397839a804329d400fc7f300050076001801d0662000c00e82cd06aa1bac18a831300064b44030800b06ea24142a68133026a1c8c39296bf259e076c96288a32892035c02990a7017e07341338dcb031e45ca00ec01d003e548c0388003003a5ad400f96970676002c39c81cf0ebe37946ef870507ae0084b3f860a80431ce48e7841d039204646c3401f803a002c39c801f2d2a5a5c29c8003003a1854b5b952300ba07f4476931f0a9a185c0058021057e148401383f508fa1de2010c003003a1854b5b9523263e1534aa180490045007e274801d00161ce4297801f0042000c08a8617003a548c00587392d2e49c440c8b5d16d22e843ec84c2805317bc9878de08043000c00e801f0c2a5adc30b931f05ce1b3c36482d3027600840f7932d0047000c30b8615221210bc83196db004d008600e88ed2a460afc9d196b121d60084285401f8006007430a96b7037e548a00ec00306aa1cec90d95530206014c00e96bd032206043a0401d8006001c30b91892aa60d5439d81032436077402980392c1a0884167800b043a598c00e86150dfe1a24011801f000207f41758d1900522c94016810f0d1e149c67f402d81de554a014c0010112582c791401f803e2b4c67c8ada8047554c167894300064624aa983550e76040c90d81dd00a600e4167801d0dfe043c3928dc1030242dc1858023043a583400588d107462dc4647852716e5008e0019553243607748c4873b0206014c01c82cf0dfe4a4200ec3552436)))) (q (q (ReplayFast.packedGroup 6 0xdc01f8051001e029c04f4051807e02fc003875f0032022404881d300e203041eb805700de107408c80331b2900de0288037003600540198019000e029c00780050ebe00740388df080a3014400380190186019c00780a70179019e00780070032020c19d80670179020e00280070ebe0064036809e80cf01c40e980af00ce020c0b1832f00dd030e6768661016a0032028c0510186003c003801900ca336c5c28bd1190a100432a8c8c8187001c3af801907ae02fc044809100e2074c060c0331bf502fe00780bd800a1d7c04f4051801e00640038069000a1d7c028807119a60f5c8498dea80a300640038069000a1d7c1eb805100e237aa028c301193900c602880308177014454a40b980a223e205bc0511b8902d602890528167071c12f40b1806a3e72057c4bd2652556a056c62f1b063af40a88db48017006400540a3807e028c676404f809e00642df85890019010601f852b008102ae0fe802c8153334436b81c30032003c5ca82f52c9d029ea7b802880b34d1c02c409f80e2074c0198df0802701c4009409d8cbe0b3c03b82331a42094a049c0650a7201ea000c0930001026e4f78000812f24a4000404d809a0002019c0330001001600c8004812b194c0e3928f0159002e0de800b007900360068a3a811f023c5bc405180a20002049c04902c90246032833b00d9002e00580c6811f002ca61408d80160902045c00b09f1000e56880028113002ca91408780160b12042c00b162d02060058d7e80f7002c39c407980165a5203bc00b17c501ce2e1800280df002c8e7406d80165ad2034c00b2d6d019e00596b080cb002cb4b40639e02000a030c00b0a41017eb08800280bb002cafe405ba972000a02cd4fd0005015ea42800280ab153c00140538a9a000a028c7070005013e3968002809b1c0c00140498dd2000a023c00b181101160058a108083002c610403f8016306201ec00b06f100e630a8002806f1844001403580160afa019c70b000500be0058b06805b002c5b44029801630f2013c00b1865008e0058c348043002c614401f8016006429d401d83a60df4668401b82ca0002007cab70dae002c001801f00360074003800f13aa2a3c56581d1003229d429c825f02322afc06e854d1ab9006e00d8ad30caa160c553401f8b0a006e00d8ad2803b002c0078acb13aa15e454781d1003229d454183792a46356c219401b80162a3c0078acb03a2006453a86d5003a2a9c0e1801f0042006c219891f150500860058003003e00745538665001e2b2c55b853903862a3c0e889d518360464010802307c22b7a011c00b0daa074400c864f227e0374a914021800600046ae870920b9007e001800b001e007455381c3151e2b2c0e88a6d28f62b7c03282bf12d61f446ab81fa803b002c36a8a8f001e2b2c0e8801914ea11542bb865508662a0c167853b17c60074563801f00aa29b4a23913f13aa02cc0488e4905d638aa00fc00b0006007456d8a8f001e2b2c2bb81d12ce22b7c25a8ab70a7216e4a668828803b002c547800f159615dc00c8a750daa074432a84331506115400e865f01150076001800b151e003c56581d114da0d3c00e872b15be019415f84b512d61f446b38bc4803b002c5478a6d069e003c56581d10caa499c56f8065096a2192007c00b00062a3c396801d154e2b4c00786b90d761c545638581156e0f2c00f861500762b5456f959f055a20ec41e88170fb2137c0a788f91245007e0078007189500461728000801f2adc001801f004600740078ad300222a9c1e580210c2a237456a40238006002c3968a8f18360d3c2c488f914d900860058007000a074c1eb95232021007e0058ad300220074553800f003e36cc00380052a462adc1eb81d32021007e55b801d15a62b6c2e78aa7003e2afc2958206803f003c05040118006007455385250a96153c55f8ab70af60c0407c881510721fc43ff837b003e2b4c0058003060215ec54786551b9a2b5430885d715be0d5c6db846920760044334843b14da0f8c9118062803f000c2a58abf156e131c292801d154e2b6c86c8ad2803b000ca5c858700060004a63817e8037000c32b864f14da59c456f401383a637c2006cab70016000c00c8b85001a13a460c83510002059430a81c7025a004c00e82ed0f761f4c886801a803b002c001800102ca185400996970a7624a477a401b8c2e33b200bc00300e2362c3858d94801b003400b81c2801b003466d401980060c7c000400d801a334400bccc5002b4a94001400d801a002c3278c1903960d4455b80a51356328c35c94cb0fa212d441a8c8524a64c52006c00b1832072c001800b00020c7c55b8ced0c2e1d7c003800500e25a5c6da400b80060c8c000c0030016000400c83748017005400580030002018430a8033120a5afc496944900a61c8c16182cd07523ab4a27820b03ba0c6460980168017000c00080610c2a0034005801f0586348c68f8d111852510c84640158006006c00082c3002a14e4676401b800600040308615006624142a696bf003e24b4a248053001a0b0c16686eb003a3f9c00d874700ae008caa182bf0a4208341dc80268037000c00080610a9a00747f386eb059a18543a38317037a003400f9199225a4604aa14015800600040308615001a007c00e80151832336c67182a303a24a9c9f4838a802b) (q (ReplayFast.packedGroup 5 0x11c046857b0fde3734779814310761ee440b92fd05e5009634a8033001e0a8c01280351ad200c41a7807f0056070a018c00f00322ba40fe81b31f3a007c57a40258d2a003c00c832f004a2e145bc8ef310ba00c406d88aa804b0cbc00782a3009a00cc0fe804b036600c46748beb1962007c16783cb1a0a3ec2008c00f0032054c00e85390a5600445c48cf500823ccc0258589166a02e4681401d8d2a003c00c803f01462e1481481b300962cb45e8808b19d1004634a800f003214e40088021172a02a4814804b17c22cec0458d1e802f0004003800f0032005c00e801319da2e8479985390a562d3c6918d07065e017c050401d8036000200bc001002e006e01d8028802f001c2e68005002e006c0a68013000233b469192c100b632d200dc007002e003c2e680192052004c36a8ced17422d3c691832f0b12389465a95050866081c5f780991a0d005e00785cd0daa00642d481d1038640a40098ced17422d3c1978e25196a10cc9608bef022a4c8a003c005000e004c69c40078016008c00782a30066001c00b801b0fa250e402c8d188037003c694800b19c63bcc655832f016a197405b8b451a6e286c5f44017800e01340198d290016008c6718019069e0d245a28be901160cbc1678d371a0a32ac03b85cf0796038496040078016338c003852b1a3233fc008c5890b3201ca005c00119c6008c694800f010229542be81c7007634e432789ab25aa1f42003c001007214e46714005802e001c2d48019000a47ac005873b012636d42d88dee800f000400c80050a4a00e400380490076003c008801723d6002c39d807b2b82372427a801b1bb20a8c010401b80160064043801a802f005c002401b8f2a02b200bc52504a5004600380050a4a383a003c005000e006400b803d000a1494008812307ca019429580788023006400b803d000a149400d852b00f20044056401b8032005c01e80050a4a013c0328da0802f00142928011012e0092009c03b0001001e668852b19e90016019800f0002006401c931f0002001401c80231b9e001400c80aa800b000401d80051be2002c129400580020d540078039000a0064167801f00ee373c6d482eb000e0a8c6ed803500c2487406d8e06800f00645d04005803200040078d450072029c036806900ca0a8c6ed803500c24cdc7038dcf0cd607f45ae8b9f069202e446e8573011e02942c580bb00b9000601b86950c361d7c0198019000e001403281d3001e01c4000801b09560244060809b0352005c08c806e800b00143af80370d2a00cc0078071002637c401f801d0546376401a80031bde0be41eb8dea806f0014003875f0032) (ReplayFast.packedGroup 4 0x336c0008039000200fc0e88ce3001a007401d8cec800f01ac001c0010072000400380030076001452980191732009c0078d3300660a8c02581b31a5e2f9c167808b00ee00d406240058002003c00c8b9903fa336c01381c704be33ec01d80531a660a8c02581b31a5e2f9c00f809d168600d46af809480070004001801b0002000c00380110032005c0f68213000a000400781fd002a00ec52e4015801a071c12f80131a0e008429c80151a4500860198f62802f000400780171e6600ec5a7401780020064002c03b1741000e0088007001e006400286950c9e00cc00182a3002e00d401089f31e162ba2010c00d0daa003c00c8f330366279c0188af50afa10a40a582cf00ee354a00bc0070022000c00c81ed042600342e68019004200bc01589d1040e005a015c00100b600340158a2b01662de2017c033001e00640e1805d1ec635740fe81a313e5008600786950066193c0068019000a054c0a885390a5600840158b9501522f840fe82cf00ee010a015c00100b600546474021801a15ec1e58a0106a2021400bc0151485000e006800f003200b43cf802f03da084c0018539008200540104003801e0064016879f005e07f40228033001a2744023800300ba3d8a008c007001e006400280170022009401f802d0dc607f43cf802f065e))) (q (ReplayFast.packedGroup 3 0x59345f4807d016e32aa002c0010072008c001c0010076000c0088075001e00642f5800d000a00a401680270a721e7c00a4005801a14e40024015a63e07f400a4005800616a4002801100ea003c00c85eb03a240a498f801503fa2e84012802e802b000c000842f086a00cc1d240058066003c00c8d33000a2e64151804b14a607f40d98d2f17ce007c04580b08023006400685270022005c5cc81d10029005e00180010026003429385cd040e004421a85a9001e00642f581d1205200545bc8ae9174212ec98f802e802b000c00c84e90a6204b40314011800600cc00c84e90a62003c2f5802d03fa04b498f8f08801b) (q (ReplayFast.packedGroup 1 0x7f49994009800201542c08008800b000c0008d1900aa01640054003800216a40e1800d0dae000c0098039001e001469c8d290546193c00c800b1736) (ReplayFast.packedGroup 0 0x401c8013000e000c002800f001200646888b9505ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34992 : (runProg 6 (evenMask 217) (s34992,get4 s34992 0) p34992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h106 h109 h114 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7755 u28 28),(R u1 Z3 1)⟩,⟨Z938,(R (R Z4978 u63 63) u127 127),Z938,Z938⟩,⟨Z1813,Z5601,Z1813,Z1813⟩,⟨(R u116 Z2646 116),(R Z6869 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5113 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u104 104),(R Z5714 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2854,(R Z6997 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,Z5243,Z1375,Z1375⟩,⟨Z2220,Z5811,Z2220,Z2220⟩,⟨(R u116 Z3105 116),(R Z7198 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z663,Z4595,Z663,Z663⟩,⟨(R Z1605 u127 127),(R Z5470 u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6725,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3451,(R Z7458 u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3753,(R Z7798 u104 104),(R u65 Z22 65)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨(R Z1839 u52 52),(R (R Z5624 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 (R (R Z2718 u84 84) u114 114) 116),(R Z6896 u104 104),(R u116 (R (R Z2718 u84 84) u114 114) 116),(R u116 (R (R Z2718 u84 84) u114 114) 116)⟩⟩,⟨⟨Z288,Z4078,Z288,Z288⟩,⟨Z1199,(R (R Z5142 u84 84) u114 114),Z1199,Z1199⟩,⟨(R u71 Z2019 71),(R Z5740 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,(R Z7043 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4447 u114 114),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1427,(R Z5268 u106 106),Z1427,Z1427⟩,⟨Z2240,Z5850,Z2240,Z2240⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7254 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z705,(R Z4684 u114 114),Z705,Z705⟩,⟨Z1659,(R (R Z5507 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2434,Z6755,Z2434,Z2434⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1074,Z5027,Z1074,Z1074⟩,⟨(R Z1895 u45 45),(R Z5653 u106 106),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R Z2770 u125 125),Z6924,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4135 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R (R Z5172 u84 84) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2053,(R Z5758 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7075 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4490 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5301 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,(R (R Z5871 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3326,(R Z7298 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4731 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5541 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6790 u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3591,Z7656,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5060 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1936,Z5691,Z1936,Z1936⟩,⟨(R u126 Z2812 126),(R Z6972 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1317 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2159,(R Z5781 u106 106),Z2159,Z2159⟩,⟨(R u57 Z3032 57),Z7141,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4550 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1564,Z5432,Z1564,Z1564⟩,⟨(R u109 Z2332 109),(R Z6493 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3384,(R (R Z7413 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4933,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5571 u63 63) u127 127),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R Z2556 u114 114),(R Z6841 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3635,(R Z7734 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R (R Z7762 u28 28) u104 104),(R u1 Z7 1)⟩,⟨Z943,(R Z4985 u114 114),Z943,Z943⟩,⟨Z1817,(R (R Z5607 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2651,Z6882,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5120 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R Z5719 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u127 127),Z7016,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4367 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5248 u106 106),Z1379,Z1379⟩,⟨Z2224,(R (R Z5816 u63 63) u127 127),Z2224,Z2224⟩,⟨Z3116,Z7223,Z3116,Z3116⟩⟩,⟨⟨Z676,(R (R Z4619 u63 63) u127 127),Z676,Z676⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5480 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6737,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R (R Z7469 u80 80) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7823 u104 104),(R u65 Z26 65)⟩,⟨Z1049,Z5009,Z1049,Z1049⟩,⟨Z1848,(R (R Z5637 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2740,Z6901,Z2740,Z2740⟩⟩,⟨⟨Z292,Z4096,Z292,Z292⟩,⟨Z1205,(R (R Z5148 u84 84) u106 106),Z1205,Z1205⟩,⟨(R Z2024 u104 104),Z5744,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z2917 116),(R Z7048 u104 104),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4466 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1450,(R Z5274 u106 106),Z1450,Z1450⟩,⟨Z2245,(R (R (R Z5856 u63 63) u114 114) u127 127),Z2245,Z2245⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7266,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R Z5511 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6760,Z2454,Z2454⟩,⟨Z3528,(R Z7593 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3805,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1079,Z5038,Z1079,Z1079⟩,⟨(R u109 Z1902 109),(R (R Z5662 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2777 62),(R Z6933 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4145 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2091 57),(R Z5769 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4502,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1504 62),Z5308,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2273,Z6031,Z2273,Z2273⟩,⟨Z3337,Z7334,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z771 12),(R Z4910 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1726,(R Z5546 u106 106),Z1726,Z1726⟩,⟨(R (R Z2506 u80 80) u104 104),Z6809,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3606,(R Z7690 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5069 u84 84),Z1129,Z1129⟩,⟨Z1945,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1945,Z1945⟩,⟨Z2825,Z6979,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4251 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R (R Z5221 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2189,(R (R (R Z5785 u63 63) u106 106) u127 127),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z7154,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4556 u106 106),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,(R (R Z5442 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R u109 Z2342 109) u125 125),Z6519,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3390,(R Z7433 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R (R Z5580 u63 63) u127 127),Z1787,Z1787⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6847 u28 28),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3647,(R Z7738 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7772,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z4990 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5612 u106 106),Z1822,Z1822⟩,⟨(R u116 Z2697 116),Z6888,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z267,Z3927,Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5127 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R Z5732 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),Z7024,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4411,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5259,Z1388,Z1388⟩,⟨Z2232,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2232,Z2232⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z685,Z4657,Z685,Z685⟩,⟨Z1639,Z5491,Z1639,Z1639⟩,⟨(R Z2423 u45 45),Z6741,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3500,(R (R Z7479 u80 80) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7843 u104 104),(R u65 Z30 65)⟩,⟨Z1056,(R (R Z5015 u106 106) u114 114),Z1056,Z1056⟩,⟨(R u116 Z1858 116),(R Z5641 u114 114),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2755,Z6909,Z2755,Z2755⟩⟩,⟨⟨Z296,Z4108,Z296,Z296⟩,⟨Z1212,(R (R Z5153 u84 84) u106 106),Z1212,Z1212⟩,⟨Z2041,(R (R Z5749 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u57 Z2938 57),Z7056,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z531,Z4472,Z531,Z531⟩,⟨Z1469,(R Z5279 u114 114),Z1469,Z1469⟩,⟨(R u12 Z2251 12),(R Z5860 u114 114),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3304 126),Z7274,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4712,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5520 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,(R Z6782 u80 80),Z2472,Z2472⟩,⟨Z3545,Z7608,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,(R Z5044 u114 114),Z1100,Z1100⟩,⟨(R u109 Z1914 109),(R Z5668 u106 106),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u62 Z2786 62),(R Z6937 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4166 u84 84) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5180 u84 84) u114 114),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2125 121),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7108 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),Z4518,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1516 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2289 u106 106),Z6127,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3353,(R Z7356 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z777 12),(R Z4917 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1735,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2515 57),Z6815,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R Z7696 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3861,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R (R Z5092 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,Z5705,Z1956,Z1956⟩,⟨Z2832,Z6985,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5231,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,(R Z5796 u114 114),Z2200,Z2200⟩,⟨(R u121 Z3060 121),(R Z7173 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4570 u106 106),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1585,(R Z5454 u106 106),Z1585,Z1585⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6611 u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3434,(R (R Z7445 u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u82 Z913 82) u84 84) u114 114),Z4961,(R (R (R u82 Z913 82) u84 84) u114 114),(R (R (R u82 Z913 82) u84 84) u114 114)⟩,⟨Z1791,(R (R Z5586 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2633,Z6852,Z2633,Z2633⟩,⟨Z3656,(R (R Z7743 u28 28) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R Z7787 u104 104),(R u1 Z18 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4996 u114 114),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1829,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1829,Z1829⟩,⟨(R u116 (R (R Z2714 u84 84) u114 114) 116),Z6892,(R u116 (R (R Z2714 u84 84) u114 114) 116),(R u116 (R (R Z2714 u84 84) u114 114) 116)⟩⟩,⟨⟨Z271,Z4062,Z271,Z271⟩,⟨Z1191,(R (R Z5132 u84 84) u114 114),Z1191,Z1191⟩,⟨(R u7 Z1996 7),Z5736,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7035,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4422,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1392,Z5264,Z1392,Z1392⟩,⟨Z2236,(R (R Z5846 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 Z3189 62),(R Z7249 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4674 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1654 u94 94),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u109 Z2428 109),(R Z6749 u80 80),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R Z5019 u106 106),Z1067,Z1067⟩,⟨(R Z1866 u104 104),(R (R Z5649 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,Z6919,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4118 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,(R Z5158 u84 84),Z1224,Z1224⟩,⟨Z2047,(R Z5754 u106 106),Z2047,Z2047⟩,⟨(R u57 Z2942 57),(R Z7071 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4477,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1484,Z5296,Z1484,Z1484⟩,⟨(R u12 Z2255 12),(R (R Z5867 u63 63) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3317,Z7287,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4727 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5536 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),(R Z6786 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3574,(R Z7633 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1105,(R (R Z5053 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1927,Z5676,Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z6965,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5188 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R (R Z5777 u106 106) u114 114),Z2145,Z2145⟩,⟨Z3018,(R (R Z7132 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4539,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1555,(R Z5425 u114 114),Z1555,Z1555⟩,⟨(R Z2293 u76 76),(R (R Z6311 u28 28) u80 80),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3376,(R Z7378 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u106 106),Z5567,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2547 121),Z6830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7701,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5105 u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,(R Z5710 u106 106),Z1969,Z1969⟩,⟨(R Z2849 u63 63),(R Z6992 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4334,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨Z2213,(R Z5804 u114 114),Z2213,Z2213⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7192 u28 28) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z652,(R (R (R Z4586 u63 63) u106 106) u127 127),Z652,Z652⟩,⟨(R Z1601 u127 127),(R (R Z5463 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2364 62),(R Z6716 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,(R (R Z7450 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z922,Z4972,Z922,Z922⟩,⟨Z1796,(R Z5592 u114 114),Z1796,Z1796⟩,⟨(R u116 Z2642 116),(R Z6858 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,(R Z7750 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7758 u28 28),(R u1 Z4 1)⟩,⟨Z940,Z4980,Z940,Z940⟩,⟨Z1814,(R Z5602 u114 114),Z1814,Z1814⟩,⟨(R u116 Z2647 116),(R Z6874 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,(R Z5715 u106 106),Z1975,Z1975⟩,⟨Z2855,Z7003,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),Z4358,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z5244,Z1376,Z1376⟩,⟨Z2221,(R (R Z5813 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u116 Z3106 116),(R Z7199 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z667,Z4602,Z667,Z667⟩,⟨Z1606,(R Z5471 u106 106),Z1606,Z1606⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6726 u104 104),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3452,(R Z7461 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3754,Z7799,(R u65 Z23 65)⟩,⟨Z1032,(R Z5006 u114 114),Z1032,Z1032⟩,⟨(R Z1844 u52 52),(R Z5632 u114 114),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2719,Z6897,Z2719,Z2719⟩⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,⟨Z1200,(R Z5144 u84 84),Z1200,Z1200⟩,⟨(R u71 Z2021 71),(R Z5741 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2909 116),Z7044,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z493,(R Z4448 u114 114),Z493,Z493⟩,⟨(R u90 Z1433 90),(R Z5270 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2241,(R (R Z5851 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u126 Z3201 126),(R Z7256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R Z5508 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2438 109),Z6756,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3522,(R Z7590 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z5028 u63 63) u127 127),Z1075,Z1075⟩,⟨(R Z1897 u45 45),Z5656,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2771 u125 125),Z6926,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4136 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R Z5173 u84 84),Z1232,Z1232⟩,⟨Z2055,(R Z5759 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2948 57),(R (R Z7077 u80 80) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4492 u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5302 u63 63) u114 114) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),(R (R Z5872 u63 63) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3328,(R (R Z7302 u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z4732 u63 63) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1720,(R Z5542 u106 106),Z1720,Z1720⟩,⟨(R Z2503 u80 80),(R Z6792 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3593,Z7674,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1115 82),(R (R Z5063 u84 84) u106 106),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1937,(R (R Z5692 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u126 Z2813 126),Z6973,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4241,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5208,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2160,(R (R (R Z5782 u63 63) u106 106) u127 127),Z2160,Z2160⟩,⟨(R u57 Z3033 57),Z7145,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4551 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1574,(R Z5433 u106 106),Z1574,Z1574⟩,⟨(R u109 Z2334 109),(R Z6495 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3385,(R Z7419 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),Z4934,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5573 u114 114),Z1765,Z1765⟩,⟨(R Z2581 u52 52),(R (R Z6843 u28 28) u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3642,(R Z7735 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R Z7765 u28 28),(R u1 Z11 1)⟩,⟨Z954,Z4986,Z954,Z954⟩,⟨Z1818,(R Z5608 u106 106),Z1818,Z1818⟩,⟨Z2655,Z6884,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5121 u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z5721,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u127 127),Z7019,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4368 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5251,Z1384,Z1384⟩,⟨Z2225,(R Z5838 u114 114),Z2225,Z2225⟩,⟨(R u116 Z3117 116),Z7224,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z677,(R Z4650 u114 114),Z677,Z677⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5488 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z6738 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3469,(R Z7470 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7824 u104 104),(R u65 Z27 65)⟩,⟨Z1051,(R (R Z5011 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u116 Z1852 116),(R Z5638 u114 114),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2741,(R Z6902 u80 80),Z2741,Z2741⟩⟩,⟨⟨Z293,(R Z4098 u114 114),Z293,Z293⟩,⟨Z1206,(R (R Z5150 u84 84) u106 106),Z1206,Z1206⟩,⟨Z2033,(R (R Z5746 u63 63) u127 127),Z2033,Z2033⟩,⟨(R u116 Z2922 116),Z7049,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4467 u63 63) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1455,(R Z5275 u106 106),Z1455,Z1455⟩,⟨(R u12 Z2246 12),(R Z5857 u114 114),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3301 126),(R Z7267 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4698,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R Z5515 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,Z6761,Z2459,Z2459⟩,⟨Z3530,(R Z7594 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1084,Z5040,Z1084,Z1084⟩,⟨Z1903,(R Z5663 u106 106),Z1903,Z1903⟩,⟨(R u62 Z2780 62),(R Z6934 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4150 u84 84) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),(R Z5770 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7098,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4510 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1509 62),(R (R Z5309 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2274,Z6051,Z2274,Z2274⟩,⟨Z3339,(R Z7338 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z774,(R (R Z4911 u84 84) u106 106),Z774,Z774⟩,⟨Z1729,(R Z5547 u106 106),Z1729,Z1729⟩,⟨Z2507,Z6812,Z2507,Z2507⟩,⟨Z3610,(R (R Z7692 u28 28) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5071 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1948,(R (R Z5701 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2826,(R Z6982 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4252 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨Z2194,(R Z5786 u106 106),Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R Z7158 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z631,(R Z4562 u106 106),Z631,Z631⟩,⟨Z1581,(R Z5444 u106 106),Z1581,Z1581⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6533 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3425,(R (R Z7434 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z856 65),(R Z4956 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R (R Z5583 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2613,Z6848,Z2613,Z2613⟩,⟨Z3649,(R Z7740 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7778,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z4991,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1823,(R Z5613 u106 106),Z1823,Z1823⟩,⟨(R u116 Z2698 116),Z6889,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z268,(R (R Z3971 u63 63) u127 127),Z268,Z268⟩,⟨Z1182,(R (R Z5128 u84 84) u106 106),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),Z7026,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z436,(R (R Z4418 u63 63) u127 127),Z436,Z436⟩,⟨Z1389,Z5261,Z1389,Z1389⟩,⟨Z2233,Z5843,Z2233,Z2233⟩,⟨(R u62 Z3181 62),Z7239,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z687,Z4659,Z687,Z687⟩,⟨Z1641,Z5492,Z1641,Z1641⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6743 u104 104),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3501,(R (R Z7482 u80 80) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7845 u104 104),(R u65 Z31 65)⟩,⟨Z1058,(R Z5016 u106 106),Z1058,Z1058⟩,⟨Z1859,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1859,Z1859⟩,⟨Z2757,Z6911,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4110,Z298,Z298⟩,⟨Z1217,(R (R Z5154 u84 84) u106 106),Z1217,Z1217⟩,⟨Z2042,Z5750,Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z7059,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4474 u106 106),Z535,Z535⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨(R u12 Z2252 12),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3305 126),(R Z7278 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4719 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5531 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),(R (R Z6783 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3546,Z7614,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3822,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1101 u18 18),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1920,(R Z5670 u106 106),Z1920,Z1920⟩,⟨(R u62 Z2787 62),(R Z6940 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5774 u106 106) u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4528,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 Z1520 62),Z5418,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6191,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3372,(R (R Z7357 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z778,(R Z4919 u84 84),Z778,Z778⟩,⟨Z1739,Z5557,Z1739,Z1739⟩,⟨(R u57 Z2516 57),Z6817,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z7697,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3862,Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z5095 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,(R (R Z5706 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2838,Z6986,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z366 71),Z4328,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),Z5233,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨(R Z3069 u127 127),(R Z7178 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4575 u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,Z5457,Z1590,Z1590⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨Z3437,(R (R Z7446 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z917,(R (R Z4965 u63 63) u127 127),Z917,Z917⟩,⟨Z1792,(R Z5588 u106 106),Z1792,Z1792⟩,⟨(R Z2635 u52 52),Z6853,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,(R Z7747 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R Z7788 u104 104),(R u65 Z19 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5000,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1831,Z5618,Z1831,Z1831⟩,⟨(R u116 (R (R Z2715 u84 84) u114 114) 116),Z6893,(R u116 (R (R Z2715 u84 84) u114 114) 116),(R u116 (R (R Z2715 u84 84) u114 114) 116)⟩⟩,⟨⟨Z284,Z4064,Z284,Z284⟩,⟨Z1193,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1193,Z1193⟩,⟨(R u7 Z1997 7),(R (R Z5737 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7037,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z458,Z4423,Z458,Z458⟩,⟨Z1393,Z5265,Z1393,Z1393⟩,⟨Z2237,Z5847,Z2237,Z2237⟩,⟨(R u62 Z3191 62),(R Z7250 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4677 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5502 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u109 Z2429 109),Z6751,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3509,(R Z7578 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3782,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R (R Z5020 u63 63) u106 106) u127 127),Z1070,Z1070⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨(R Z2766 u125 125),Z6920,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4119 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1228,(R Z5162 u84 84),Z1228,Z1228⟩,⟨Z2048,(R (R Z5755 u106 106) u114 114),Z2048,Z2048⟩,⟨(R u57 Z2943 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4478,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1485,(R (R Z5297 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2256,(R (R Z5868 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3318,(R Z7294 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4728 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5538,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R Z6787 u80 80),Z2481,Z2481⟩,⟨Z3575,(R Z7645 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1108 82),Z5054,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z6967,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,(R (R (R Z4187 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,(R (R (R (R Z5778 u63 63) u106 106) u114 114) u127 127),Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z7137,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4540,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1556,Z5429,Z1556,Z1556⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6313 u80 80),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3378,(R Z7388 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4927 u106 106),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1761 u114 114),Z5568,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 Z2548 121),Z6835,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7723 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5108 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u104 104),(R (R Z5711 u106 106) u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2850 u63 63),(R Z6993 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5237 u106 106),Z1372,Z1372⟩,⟨Z2216,(R (R (R Z5806 u63 63) u114 114) u127 127),Z2216,Z2216⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7193 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z653,(R (R (R Z4587 u63 63) u106 106) u127 127),Z653,Z653⟩,⟨(R Z1602 u127 127),(R Z5466 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2365 62),Z6720,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R (R Z7452 u28 28) u80 80),Z3446,Z3446⟩⟩,⟨⟨Z924,(R Z4973 u114 114),Z924,Z924⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨(R u116 Z2643 116),Z6859,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3671,(R Z7751 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R (R Z7759 u28 28) u104 104),(R u1 Z5 1)⟩,⟨Z941,(R Z4981 u106 106),Z941,Z941⟩,⟨Z1815,Z5604,Z1815,Z1815⟩,⟨(R u116 Z2648 116),Z6878,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5115 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u104 104),(R (R (R Z5716 u63 63) u106 106) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2863,(R Z7004 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z421 65),Z4360,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z5245,Z1377,Z1377⟩,⟨Z2222,Z5814,Z2222,Z2222⟩,⟨(R u116 Z3114 116),(R Z7217 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z669,Z4614,Z669,Z669⟩,⟨Z1614,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1614,Z1614⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6731,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3454,(R (R Z7463 u80 80) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7808 u104 104),(R u65 Z24 65)⟩,⟨Z1044,Z5007,Z1044,Z1044⟩,⟨Z1846,Z5634,Z1846,Z1846⟩,⟨Z2729,Z6898,Z2729,Z2729⟩⟩,⟨⟨Z290,(R Z4082 u106 106),Z290,Z290⟩,⟨Z1201,(R Z5146 u84 84),Z1201,Z1201⟩,⟨(R u71 Z2022 71),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2911 116),Z7045,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u12 Z496 12),Z4450,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5271 u106 106) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,(R (R Z5852 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z7261,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2440 109),Z6757,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3524,(R Z7591 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z5036 u114 114),Z1076,Z1076⟩,⟨(R u109 Z1899 109),Z5658,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2772,(R Z6927 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),(R Z4138 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),(R Z5174 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2083,(R (R (R Z5760 u63 63) u106 106) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z7078 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4494,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5306 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),Z6015,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z765 12),(R Z4904 u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1723,(R Z5544 u106 106),Z1723,Z1723⟩,⟨(R (R Z2504 u80 80) u104 104),Z6807,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3594,(R Z7688 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5064 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1939,(R Z5693 u114 114),Z1939,Z1939⟩,⟨(R u126 Z2818 126),Z6975,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4249 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5209,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2161,(R Z5783 u106 106),Z2161,Z2161⟩,⟨(R u57 Z3034 57),Z7146,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z626,(R (R Z4552 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1577 u63 63),Z5438,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u109 Z2336 109),Z6497,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3386,(R Z7420 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5574 u114 114),Z1773,Z1773⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z6844 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3644,(R (R Z7736 u28 28) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7767 u28 28),(R u1 Z12 1)⟩,⟨Z958,Z4987,Z958,Z958⟩,⟨Z1819,(R Z5610 u106 106),Z1819,Z1819⟩,⟨Z2656,Z6885,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5125 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,(R Z7022 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R Z4400 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R (R Z5257 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2226,(R Z5839 u114 114),Z2226,Z2226⟩,⟨(R Z3120 u122 122),Z7232,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z678,(R Z4652 u114 114),Z678,Z678⟩,⟨(R (R Z1632 u28 28) u64 64),Z5489,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3472,(R Z7475 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7833 u104 104),(R u65 Z28 65)⟩,⟨Z1053,(R Z5012 u106 106),Z1053,Z1053⟩,⟨Z1853,(R Z5639 u114 114),Z1853,Z1853⟩,⟨Z2744,Z6905,Z2744,Z2744⟩⟩,⟨⟨Z294,(R Z4100 u114 114),Z294,Z294⟩,⟨Z1207,(R (R (R Z5151 u84 84) u106 106) u114 114),Z1207,Z1207⟩,⟨Z2035,Z5747,Z2035,Z2035⟩,⟨(R Z2928 u104 104),Z7050,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4468 u63 63) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1461,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1461,Z1461⟩,⟨Z2248,(R Z5858 u114 114),Z2248,Z2248⟩,⟨(R u126 Z3302 126),Z7268,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4706 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5517,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6775,Z2461,Z2461⟩,⟨Z3531,(R Z7596 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u18 18),(R (R Z5041 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u109 Z1905 109),(R Z5665 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2781 62),(R Z6935 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4154 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5178 u84 84) u114 114),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5771 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2962 121),(R Z7102 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4512 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1510 62),Z5310,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2276,Z6059,Z2276,Z2276⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z775 12),(R Z4914 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1732,(R Z5548 u106 106),Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R Z6813 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7693 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3859,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1949,Z5702,Z1949,Z1949⟩,⟨Z2828,Z6983,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R Z5225 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2196,(R (R (R Z5787 u63 63) u106 106) u127 127),Z2196,Z2196⟩,⟨(R u121 Z3058 121),(R Z7163 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4564 u106 106),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1582,Z5452,Z1582,Z1582⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6543 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3427,(R Z7440 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z4959,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1789,Z5584,Z1789,Z1789⟩,⟨Z2629,Z6849,Z2629,Z2629⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R Z7782 u104 104),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z4992 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1825,(R Z5614 u106 106),Z1825,Z1825⟩,⟨(R u116 Z2700 116),Z6890,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z269,(R Z4050 u84 84),Z269,Z269⟩,⟨Z1187,(R Z5129 u84 84),Z1187,Z1187⟩,⟨(R u7 Z1993 7),Z5734,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z7028 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z440,(R (R Z4419 u63 63) u127 127),Z440,Z440⟩,⟨Z1390,(R Z5262 u114 114),Z1390,Z1390⟩,⟨Z2234,Z5844,Z2234,Z2234⟩,⟨(R u62 Z3182 62),Z7244,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z696,(R (R Z4670 u63 63) u127 127),Z696,Z696⟩,⟨Z1650,(R (R Z5493 u63 63) u127 127),Z1650,Z1650⟩,⟨(R Z2426 u63 63),Z6744,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R Z7483 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,(R Z5017 u106 106),Z1060,Z1060⟩,⟨(R u116 Z1860 116),(R (R Z5646 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2758,(R Z6912 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),Z4112,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R (R Z5155 u84 84) u106 106),Z1222,Z1222⟩,⟨Z2044,(R (R Z5751 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z7069 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,(R Z4475 u106 106),Z538,Z538⟩,⟨Z1471,(R (R Z5284 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2253,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R Z7283 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4720 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5532 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z6784 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,(R Z7623 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u18 18),(R (R Z5050 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1924,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1924,Z1924⟩,⟨(R u62 Z2789 62),(R Z6945 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4178 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5775 u106 106) u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7119,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4532 u114 114),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1553,(R Z5421 u106 106),Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u106 106),Z6245,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3373,Z7364,Z3373,Z3373⟩⟩,⟨⟨Z782,(R (R (R Z4920 u63 63) u84 84) u127 127),Z782,Z782⟩,⟨Z1751,(R (R Z5558 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u57 Z2518 57),Z6828,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,Z7698,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R (R Z5707 u63 63) u127 127),Z1960,Z1960⟩,⟨(R Z2847 u63 63),(R Z6987 u104 104),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4330 u106 106),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1366 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2210,(R (R Z5801 u63 63) u127 127),Z2210,Z2210⟩,⟨Z3071,(R Z7189 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u109 Z644 109),(R Z4576 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,(R Z5458 u114 114),Z1591,Z1591⟩,⟨(R u62 Z2360 62),Z6713,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z919,Z4967,Z919,Z919⟩,⟨Z1793,Z5589,Z1793,Z1793⟩,⟨(R Z2637 u52 52),Z6856,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7748 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7791,(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5001 u63 63) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1833,(R Z5619 u114 114),Z1833,Z1833⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6894,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩⟩,⟨⟨Z286,Z4068,Z286,Z286⟩,⟨Z1195,(R (R Z5138 u84 84) u106 106),Z1195,Z1195⟩,⟨(R u71 Z2016 71),(R Z5738 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7038 u80 80),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),Z4434,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),Z5266,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2238,Z5848,Z2238,Z2238⟩,⟨(R u62 Z3192 62),(R (R Z7252 u28 28) u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4679 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5503,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u109 Z2431 109),Z6753,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3512,Z7584,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z5023 u114 114),Z1072,Z1072⟩,⟨(R Z1893 u45 45),(R (R Z5651 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2767 u125 125),Z6921,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4120 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5163 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2050,(R Z5756 u106 106),Z2050,Z2050⟩,⟨(R u57 Z2945 57),(R Z7073 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4485,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1487,(R Z5299 u114 114),Z1487,Z1487⟩,⟨(R u12 Z2257 12),Z5869,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,(R Z7295 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4729 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5539,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2486,(R (R Z6788 u80 80) u104 104),Z2486,Z2486⟩,⟨Z3579,(R (R Z7647 u28 28) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1109 82),(R (R Z5055 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1931,(R (R Z5679 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z6968,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4200,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5190 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5779 u106 106),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7138,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨Z1558,(R (R Z5430 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u109 Z2323 109),(R Z6335 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3380,(R Z7389 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4931 u114 114),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5569,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 Z2550 121),(R Z6839 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7727,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R Z5109 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u104 104),(R Z5712 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2851 u63 63),(R Z6995 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4346 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R Z5241 u114 114),Z1373,Z1373⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7195 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z654,(R (R (R Z4588 u63 63) u106 106) u127 127),Z654,Z654⟩,⟨(R Z1603 u127 127),(R (R Z5467 u106 106) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2367 62),Z6723,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3447,(R (R Z7456 u80 80) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z926,Z4975,Z926,Z926⟩,⟨Z1805,(R (R Z5597 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u116 Z2644 116),(R Z6864 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3672,(R Z7753 u28 28),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R (R Z7760 u28 28) u104 104),(R u1 Z6 1)⟩,⟨Z942,Z4984,Z942,Z942⟩,⟨Z1816,Z5606,Z1816,Z1816⟩,⟨(R u116 Z2649 116),Z6880,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5116 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z5718,Z1977,Z1977⟩,⟨Z2864,Z7005,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4366 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R Z5246 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2223,(R (R Z5815 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u116 Z3115 116),(R Z7222 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z675,(R (R Z4618 u63 63) u127 127),Z675,Z675⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5475 u114 114),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6733 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R Z7464 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7822,(R u65 Z25 65)⟩,⟨Z1046,Z5008,Z1046,Z1046⟩,⟨(R u116 Z1847 116),Z5636,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,Z6900,Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z4084 u106 106),Z291,Z291⟩,⟨Z1202,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z5743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,Z7046,Z2913,Z2913⟩⟩,⟨⟨(R u12 Z497 12),Z4459,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1447,(R Z5273 u106 106),Z1447,Z1447⟩,⟨Z2243,(R Z5854 u114 114),Z2243,Z2243⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),(R Z6759 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3525,(R (R Z7592 u28 28) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z5037,Z1078,Z1078⟩,⟨Z1900,Z5659,Z1900,Z1900⟩,⟨(R u62 Z2774 62),Z6929,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1234 u84 84),(R Z5175 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2086 57),(R (R Z5768 u106 106) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7079 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4500,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5307,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),Z6029,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3335,(R Z7333 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z770 12),(R Z4908 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,(R (R Z5545 u106 106) u114 114),Z1724,Z1724⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6808 u28 28),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3596,(R Z7689 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5067 u84 84) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1942,(R Z5694 u114 114),Z1942,Z1942⟩,⟨(R Z2821 u114 114),Z6976,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4250 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2162,(R Z5784 u106 106),Z2162,Z2162⟩,⟨(R u121 Z3046 121),(R Z7147 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z628,(R Z4554 u106 106),Z628,Z628⟩,⟨(R Z1579 u63 63),Z5440,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u109 Z2339 109),(R Z6515 u104 104),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3388,(R Z7428 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4936 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1779,Z1779⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6845 u28 28),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3645,(R Z7737 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7769,(R u1 Z13 1)⟩,⟨(R Z964 u84 84),Z4989,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,(R (R Z5611 u106 106) u114 114),Z1820,Z1820⟩,⟨Z2665,(R Z6886 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3915,Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u127 127),Z7023,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R Z5258 u106 106),Z1387,Z1387⟩,⟨Z2230,(R Z5840 u114 114),Z2230,Z2230⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7237,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨Z1637,Z5490,Z1637,Z1637⟩,⟨Z2408,Z6740,Z2408,Z2408⟩,⟨Z3498,(R Z7476 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7837,(R u65 Z29 65)⟩,⟨Z1054,(R Z5014 u106 106),Z1054,Z1054⟩,⟨(R u116 Z1854 116),(R Z5640 u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2746,(R Z6907 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z295,Z4102,Z295,Z295⟩,⟨Z1210,(R (R Z5152 u84 84) u106 106),Z1210,Z1210⟩,⟨Z2038,Z5748,Z2038,Z2038⟩,⟨(R u57 Z2937 57),Z7055,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z519,Z4471,Z519,Z519⟩,⟨Z1464,Z5278,Z1464,Z1464⟩,⟨(R u12 Z2249 12),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3303 126),(R Z7273 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4707 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z6780 u80 80),Z2463,Z2463⟩,⟨Z3534,Z7601,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3820,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1099 u18 18),(R Z5043 u114 114),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u109 Z1911 109),(R Z5667 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u62 Z2783 62),(R (R Z6936 u28 28) u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5179 u84 84) u114 114),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2123 121),(R Z5772 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z7104,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4514 u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 Z1515 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2285,Z6071,Z2285,Z2285⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4915 u84 84) u114 114),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1734,(R Z5549 u106 106),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6814,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7694 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3860,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),(R Z5090 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1950,(R (R Z5704 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2829,Z6984,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),Z4318,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5229 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,(R (R (R Z5788 u63 63) u106 106) u127 127),Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7167,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4568 u106 106) u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1584,(R (R Z5453 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6567 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3433,(R (R Z7444 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4960 u114 114),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1790,(R (R Z5585 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2632,(R Z6851 u104 104),Z2632,Z2632⟩,⟨Z3653,(R Z7742 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7783,(R u1 Z17 1)⟩,⟨Z976,Z4993,Z976,Z976⟩,⟨Z1827,(R Z5615 u106 106),Z1827,Z1827⟩,⟨(R u116 Z2709 116),(R Z6891 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z270,(R Z4051 u84 84),Z270,Z270⟩,⟨Z1189,(R Z5131 u84 84),Z1189,Z1189⟩,⟨(R u7 Z1995 7),Z5735,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R Z7030 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4420 u63 63) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨(R u62 Z3183 62),(R Z7248 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4671 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5496 u114 114),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6745,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3505,(R Z7485 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,(R Z5018 u106 106),Z1064,Z1064⟩,⟨(R u116 Z1864 116),Z5648,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2761,(R Z6917 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),Z1223,Z1223⟩,⟨Z2046,(R (R Z5752 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u57 Z2941 57),(R Z7070 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4476 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1472,(R Z5292 u114 114),Z1472,Z1472⟩,⟨Z2254,(R (R Z5865 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3315 u127 127),(R Z7284 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4726 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5535,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),(R Z6785 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3824,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1103 82),Z5051,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1925,Z5673,Z1925,Z1925⟩,⟨(R u62 Z2790 62),(R Z6961 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5187 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2141,(R (R Z5776 u106 106) u114 114),Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4534,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6307 u80 80),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3375,Z7366,Z3375,Z3375⟩⟩,⟨⟨Z811,Z4924,Z811,Z811⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5566 u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u121 Z2544 121),(R Z6829 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3618,(R Z7700 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3864,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5103 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R Z5708 u106 106),Z1968,Z1968⟩,⟨Z2848,Z6989,Z2848,Z2848⟩⟩,⟨⟨Z387,(R Z4332 u106 106),Z387,Z387⟩,⟨Z1368,Z5235,Z1368,Z1368⟩,⟨Z2212,(R Z5803 u114 114),Z2212,Z2212⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7191 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z646,(R Z4582 u106 106),Z646,Z646⟩,⟨Z1600,Z5462,Z1600,Z1600⟩,⟨(R u62 Z2362 62),Z6715,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,(R (R Z7449 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z921,(R Z4969 u106 106),Z921,Z921⟩,⟨Z1794,Z5591,Z1794,Z1794⟩,⟨(R u116 Z2640 116),Z6857,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3665,(R (R Z7749 u28 28) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,Z7793,(R u65 Z21 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5002 u106 106),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1836,Z5623,Z1836,Z1836⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6895,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,⟨Z1197,(R Z5141 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R Z5739 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2905 116),Z7042,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4445 u114 114),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1424 90),(R (R Z5267 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2239,(R (R Z5849 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u62 Z3193 62),(R Z7253 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4680 u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5505 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2432,(R Z6754 u28 28),Z2432,Z2432⟩,⟨Z3515,(R Z7588 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,Z5026,Z1073,Z1073⟩,⟨Z1894,(R (R Z5652 u63 63) u127 127),Z1894,Z1894⟩,⟨(R Z2769 u125 125),Z6923,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4130 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2052,(R Z5757 u106 106),Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z7074 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z545,Z4486,Z545,Z545⟩,⟨Z1490,(R Z5300 u114 114),Z1490,Z1490⟩,⟨(R u12 Z2258 12),(R (R Z5870 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3321,(R (R Z7297 u28 28) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4730 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5540,Z1706,Z1706⟩,⟨(R Z2501 u104 104),(R Z6789 u80 80),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3589,(R Z7651 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R (R Z5056 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1935,Z5688,Z1935,Z1935⟩,⟨(R u126 Z2807 126),Z6971,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4207,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2157,(R Z5780 u106 106),Z2157,Z2157⟩,⟨(R u57 Z3022 57),(R Z7140 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R Z4549 u63 63) u127 127),Z620,Z620⟩,⟨Z1559,Z5431,Z1559,Z1559⟩,⟨(R u109 Z2325 109),Z6407,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,Z7396,Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4932,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5570,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2551 121),(R Z6840 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7733 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5111 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u104 104),(R Z5713 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2852,(R (R Z6996 u28 28) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z402 1),(R Z4348 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,Z5242,Z1374,Z1374⟩,⟨Z2219,(R (R Z5810 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u116 Z3102 116),(R (R Z7197 u80 80) u104 104),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z657,Z4594,Z657,Z657⟩,⟨(R Z1604 u127 127),(R Z5469 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2368 62),Z6724,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3449,(R Z7457 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z932,Z4977,Z932,Z932⟩,⟨Z1808,(R Z5598 u106 106),Z1808,Z1808⟩,⟨(R u116 Z2645 116),Z6865,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3675,(R (R Z7754 u28 28) u104 104),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34992 ok34992)
