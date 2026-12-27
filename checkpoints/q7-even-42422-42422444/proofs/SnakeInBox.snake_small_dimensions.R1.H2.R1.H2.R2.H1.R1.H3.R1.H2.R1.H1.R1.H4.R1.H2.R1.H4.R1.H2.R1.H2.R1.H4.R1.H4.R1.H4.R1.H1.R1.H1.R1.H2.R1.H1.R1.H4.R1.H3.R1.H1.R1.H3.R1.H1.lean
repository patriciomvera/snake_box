import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32362 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 972891881070067792) (lf 90117)) (node (lf 8486322024707295297670) (lf 7084324429206577840156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 8634040099078023069754) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643239) (lf 74771488473096) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 3408255) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 125354795368476) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 119860189937736) (lf 6107603027) (lf 6107603027)) (node (lf 131407344877774) (lf 999873890375745544) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 8264961094718503436332) (lf 1515703) (lf 1515703)) (node (lf 136904298930391) (lf 9150612004428334268512) (lf 136904298930391) (lf 136904298930391)) (node (lf 892989) (lf 91264163037204) (lf 892989) (lf 892989))) (node (node (lf 1302683) (lf 1117009264881107028) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1130496976098770982) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138823) (lf 3375457) (lf 8560226106682844512324) (lf 1138823)) (node (lf 32438747504683) (lf 8264961085922410414108) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463941) (lf 128655343566906) (lf 15906463941) (lf 15906463941)) (node (lf 66527500738633) (lf 855768600722751496) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11611119757) (lf 954848892238331932) (lf 11611119757) (lf 11611119757)) (node (lf 35737416605713) (lf 1053942375476805672) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995625029) (lf 8412697198885266473044) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023635) (lf 738667307118788620) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 1026920779927552054) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078634) (lf 7822284272944942678060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 1130494775062216712) (lf 1794139) (lf 1794139)) (node (lf 141303889002688) (lf 972891874627551252) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1843357) (lf 1008926169741606923) (lf 1843357) (lf 1843357)) (node (lf 125908377215173) (lf 8486457137089800208438) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212113) (lf 1130517867088445482) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 8043645193033766928412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 59930565173323) (lf 8191102041038283653128) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433745) (lf 100059182333963) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 1116998268757737512) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 8265123247394833252438) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147447) (lf 675616914617319436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1116994971229945914) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 8634031084182186917932) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 882787995034877974) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 15033491552) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8486511180285328752694) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 138002669437008) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 882806693846089776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8634031075386093895708) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 125357211287616) (lf 16040845519) (lf 16040845519)) (node (lf 7315742765) (lf 972878683709308936) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 136348502523944) (lf 3288473609) (lf 3288473609)) (node (lf 1396146124410372118) (lf 1053962166686400552) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1777753) (lf 8634085152666482901082) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 936849886958714892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073868947) (lf 1035937874786959432) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248559295) (lf 9150593961442522431532) (lf 17248559295) (lf 17248559295)) (node (lf 14832803997) (lf 765696606900404250) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 909831588668850202) (lf 3195157) (lf 3195157))) (node (node (lf 15369347237) (lf 15704342535) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 8265006138411358617658) (lf 48933703852041) (lf 48933703852041)) (node (lf 107598678076773038304034852) (lf 1130517869235929162) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 118760007991384) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1044953873154637912) (lf 155659)) (node (lf 26940786663433) (lf 8043555121041219354652) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 8412697184591615311930) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365787996386) (lf 5682272789415183171592) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 837764092583575592) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 123158724870216) (lf 5839151171) (lf 5839151171)) (node (lf 131407076245678) (lf 7969903241739952013320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161207443) (lf 1116987274916986924) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 9150639026026098540640) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 12348604436) (lf 2056429) (lf 2056429))) (node (node (lf 10671579287) (lf 1008923973335646294) (lf 10671579287) (lf 10671579287)) (node (lf 11953868501719538221060) (lf 105565330604086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1008928926708973726) (lf 1130511269750145062) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178789) (lf 7969786164642314584102) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3514795) (lf 972891874627551302) (lf 1204363)) (node (lf 58827831894059) (lf 7084387479601361141788) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906513093) (lf 7896107289032050409536) (lf 15906513093) (lf 15906513093)) (node (lf 13282128667113555558440) (lf 7969687068957837836296) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 253963) (lf 981870490002604060) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 954865381221548072) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995510293) (lf 8412724220483030745172) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 101164465160204) (lf 2056371) (lf 2056371))) (node (node (lf 14429905047) (lf 12214951990) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 8412580083304722071596) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955625000986) (lf 137997836664840) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227907) (lf 1044953867785797652) (lf 3227907) (lf 3227907))) (node (node (lf 1581201) (lf 1053962166686400523) (lf 1581201) (lf 1581201)) (node (lf 14295801989) (lf 8043744286519220420662) (lf 14295801989) (lf 14295801989)) (node (lf 141302345490641) (lf 104465416757296) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522861) (lf 7969930279830390702118) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 105563585773596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 9150548936441364922432) (lf 7449747535) (lf 7449747535)) (node (lf 13355929156955920744490) (lf 7453250292487068925960) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695883) (lf 116557292929064) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 963886874261880872) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 8412724221582542372950) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 981890277923356683) (lf 50031738740763) (lf 50031738740763)) (node (lf 860289795624386718) (lf 8265105209906579554348) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869853) (lf 138000520839188) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1044917583901933590) (lf 3178765) (lf 3178765))) (node (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486529194683838267446) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789603) (lf 138001864179780) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 1044936280431722544) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8412679153700431380508) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 9150639008433912496192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726061) (lf 909831587460890632) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187981) (lf 837764092583575563) (lf 1187981) (lf 1187981)) (node (lf 1396180759362191382) (lf 1053965465221333032) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287348809) (lf 8634103167064992415834) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 909831587729326092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618171440365453450) (lf 1117002667811340360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559281) (lf 126455380754476) (lf 17248559281) (lf 17248559281)) (node (lf 6510338139) (lf 138001461231642) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 765702101304426532) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 9150449853951027707962) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062977070778040516) (lf 1130525566220091472) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342663) (lf 107764488126532) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 118760007204934) (lf 548883)) (node (lf 57727649128485) (lf 94568469331996) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772377291) (lf 9150566947541339553850) (lf 15772377291) (lf 15772377291)) (node (lf 1108016365720846502) (lf 7231799291609604079624) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652997286160605194) (lf 774704907143184412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226795) (lf 981879282806915112) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 128656283091016) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 8560226073697495678984) (lf 974931) (lf 974931))) (node (node (lf 46731190509587) (lf 900819990360948790) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 7896044227642150830124) (lf 16711688377) (lf 16711688377)) (node (lf 136903762026697) (lf 9150639028225121796196) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 107756837699604) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 1035945571368353878) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 8043681236124437119030) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 1130522264866586662) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 101166210400294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1044957166320730182) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 8043618171436002656284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832672909) (lf 7896161332227578953792) (lf 14832672909) (lf 14832672909)) (node (lf 136904835899593) (lf 6272640657369000624136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385031) (lf 10470088732) (lf 385031) (lf 385031)) (node (lf 97318457409680) (lf 1053944574500093992) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530437) (lf 8486529211176512684116) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 909804095509004300) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1777815) (lf 963872583899070522) (lf 1777815) (lf 1777815)) (node (lf 4362575901) (lf 7896107278036934131756) (lf 4362575901) (lf 4362575901)) (node (lf 121510733373595) (lf 137998104690700) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 828753600967917590) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 1117012562409111559) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 117659958689846) (lf 56630687883331) (lf 56630687883331)) (node (lf 15101305041) (lf 1130514568956166192) (lf 15101305041) (lf 15101305041)) (node (lf 3326257) (lf 104465954062378) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 8412616103305648078876) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 119859653066816) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 792708305905909768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 125351036780555) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 14227767336) (lf 12416606373) (lf 12416606373)) (node (lf 135804653084887) (lf 8634103164865969160278) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 7453232280287582666764) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 12886007872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369020) (lf 8412697176895033917484) (lf 21475369020) (lf 21475369020)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 828755800259641370) (lf 3326221) (lf 3326221))) (node (node (lf 55528357437477) (lf 15301640203) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 126456051843126) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442819) (lf 138003206357080) (lf 15772442819) (lf 15772442819)) (node (lf 3506497) (lf 972874282441424944) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 8486484144393913319452) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448521) (lf 8412670170690432434248) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 882780298453483528) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 954857684640038923) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 15435874344) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 126458467762266) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 972854491232124940) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164998020038606860) (lf 1008922873824018516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5033730115) (lf 7084387493895012302902) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 1130517866014703642) (lf 6510338079) (lf 6510338079)) (node (lf 3293463) (lf 882806693040783396) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 8043735281518988918842) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 828739306377019400) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 111063023042630) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 936856480001867844) (lf 1138821)) (node (lf 10920940888539839889416) (lf 7379517370382741323804) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14832771275) (lf 8634103149472806371386) (lf 14832771275) (lf 14832771275)) (node (lf 57731273498665) (lf 7969669054559328321544) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10537279629) (lf 837755296490422283) (lf 10537279629) (lf 10537279629)) (node (lf 16040583343) (lf 954863182198259752) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8560289124092278980616) (lf 679987) (lf 679987))) (node (node (lf 1243039678052057092) (lf 981884783653765174) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1414163272302936090) (lf 8633913990591875072044) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101272265) (lf 136355146301546) (lf 15101272265) (lf 15101272265)) (node (lf 25636552798) (lf 114354578571284) (lf 25636552798) (lf 25636552798))) (node (node (lf 1581215) (lf 14362001419) (lf 1581215) (lf 1581215)) (node (lf 125908377182403) (lf 7896161326730020814902) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457348696) (lf 138001461362730) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 102265050841116) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963874826322060) (lf 8486457142587358347328) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136355080093896) (lf 747672309632122888) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 981890277923356712) (lf 3959873587) (lf 3959873587)) (node (lf 118761551708356) (lf 8634112170965712289876) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023543) (lf 1044912086343385100) (lf 2023543) (lf 2023543))) (node (node (lf 1777801) (lf 1053944576715079738) (lf 1777801) (lf 1777801)) (node (lf 106115691405471) (lf 8043735273822407524396) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029675210) (lf 1130496974353940492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 101165136658454) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1026943867054456843) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8634058111277509328950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248821457) (lf 1130534360165761072) (lf 17248821457) (lf 17248821457)) (node (lf 3522871) (lf 1044936280029069354) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8043735265026314502172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989007) (lf 123158187999296) (lf 14966989007) (lf 14966989007)) (node (lf 9224435015574619766954) (lf 882806691161735176) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187857) (lf 126453166161960) (lf 1187857) (lf 1187857)) (node (lf 1507492) (lf 1117010363385823272) (lf 1507492) (lf 1507492)) (node (lf 9076798002144061571222) (lf 128657222615126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 855780695619272716) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407060603027) (lf 981894678989979720) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 9150566939844758159404) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 101165405093914) (lf 3260687) (lf 3260687))) (node (node (lf 11611185315) (lf 15436144742) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 7379562422871689527354) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304280644) (lf 138002265882694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 107764891713604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 3506557) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8412679177889687191624) (lf 15101206673) (lf 15101206673)) (node (lf 7449960495) (lf 8560172030501967134728) (lf 7449960495) (lf 7449960495))) (node (node (lf 14027202705) (lf 981879286095626284) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 6863008545114027376684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 136354072559706) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056379) (lf 90164651393044) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 1053958870366240852) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8412553067204515938358) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 1130500274499485732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 104464611065892) (lf 3277083) (lf 3277083))) (node (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211803272) (lf 116560715481146) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61029808136231) (lf 7969624018563054534664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 127555697705030) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 999913478834339920) (lf 155653)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 117660227125306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726957799) (lf 936823494652624904) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 3441023) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 9150566955237920948296) (lf 5704933443) (lf 5704933443)) (node (lf 131407344877742) (lf 1044909887320539144) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570256915) (lf 11543830572) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 8412535047308448284716) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 8634112177562782056544) (lf 15101272279) (lf 15101272279)) (node (lf 761917) (lf 936839987327189012) (lf 761917) (lf 761917))) (node (node (lf 1302679) (lf 981902375571374166) (lf 1302679) (lf 1302679)) (node (lf 55531042021443) (lf 8265006136212335362102) (lf 55531042021443) (lf 55531042021443)) (node (lf 122610245099679) (lf 1130500274633703462) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473693) (lf 855777398829170726) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3408225) (lf 8191327254005001420868) (lf 1204359)) (node (lf 32438613270563) (lf 8412535038512355262492) (lf 32438613270563) (lf 32438613270563)) (node (lf 13624713357) (lf 9150639005135377612858) (lf 13624713357) (lf 13624713357)) (node (lf 66527500738601) (lf 7231817306008113594376) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 12214255656) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 8634058127770183745620) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 747674506507747340) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 1053942377691824182) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004372998078618) (lf 7896071249239915102252) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909905947) (lf 1130496974085505032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 999913472794427412) (lf 3162371) (lf 3162371))) (node (node (lf 12953297041) (lf 1008926172627337306) (lf 12953297041) (lf 12953297041)) (node (lf 117111478853765) (lf 8634031089679745056822) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321437) (lf 1130525563669954602) (lf 15101321437) (lf 15101321437)) (node (lf 3326251) (lf 936839987327451174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 8412679173491640680512) (lf 5436465227) (lf 5436465227)) (node (lf 59930565173291) (lf 8781397851398063046664) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695889) (lf 102258474024971) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 981894675969933352) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 8412697199984778100822) (lf 52232775720983) (lf 52232775720983)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 1116994971498381370) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299327646) (lf 116559775957036) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 1130517865075179532) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 7969876227838769135638) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 15033171979) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 8634085132875273601078) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023779) (lf 118759604789336) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 101166881488944) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 9150611986836148224064) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 999900281473581064) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 136348770959400) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362289702) (lf 14630469672) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287348821) (lf 123159932829786) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267224) (lf 972878683977744396) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6862900449933387776138) (lf 1053952273296474184) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526449) (lf 8486529189186280128556) (lf 12953526449) (lf 12953526449)) (node (lf 1810589) (lf 1130496975293464602) (lf 1810589) (lf 1810589)) (node (lf 3227925) (lf 972862187813519386) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565637) (lf 15704342539) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 8412580091001303466042) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474425509) (lf 1130522267282505802) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 122058542874718) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 1071975470918910040) (lf 286731)) (node (lf 57727649128487) (lf 8264916049926136627228) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 8486484160886587736122) (lf 15772278987) (lf 15772278987)) (node (lf 1071984270166999206) (lf 6272568599774962565128) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 80999653353768227677749252) (lf 9060024331) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 864785690750451752) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 9150593976835685220424) (lf 5839151123) (lf 5839151123)) (node (lf 1076488969238724782) (lf 8191264170624869285896) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 837769590141796363) (lf 12013756563) (lf 12013756563)) (node (lf 1581241) (lf 7084387488397454164012) (lf 1581241) (lf 1581241)) (node (lf 123709622493385) (lf 136354475212896) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056413) (lf 114361557975060) (lf 2056413) (lf 2056413))) (node (node (lf 12819095707) (lf 1008923970718318603) (lf 12819095707) (lf 12819095707)) (node (lf 11953940559313576148996) (lf 9150449851752004452406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1008928926708908190) (lf 137999849930790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195173) (lf 8560081975002093977638) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1044949469739221062) (lf 1335435)) (node (lf 58827831861283) (lf 7379535384781250838556) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027366541) (lf 8265042170506912530496) (lf 14027366541) (lf 14027366541)) (node (lf 136904835916005) (lf 8781343808202534502408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385035) (lf 1026906483658555403) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 1008908577555300392) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 8634085149367948017748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 104463000043532) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 1116992772475125814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124077) (lf 8633941012189639344172) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 1130517864806744072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3252619) (lf 1044957166320730132) (lf 3252619) (lf 3252619))) (node (node (lf 1843345) (lf 1053962168901124186) (lf 1843345) (lf 1843345)) (node (lf 15369543813) (lf 8265105215404137693238) (lf 15369543813) (lf 15369543813)) (node (lf 15101321425) (lf 138001461411888) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 8191327237512327004198) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9150449837458353291292) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8265123235300205346880) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164155175485482) (lf 8191120055436793167880) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 116553870016523) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 981901273039798312) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 8634085150467459645526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7969687071156861091852) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 1008911878707740736) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 8412679162496524402732) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 16845881364) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 8634103147273783115830) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772475619) (lf 16845881414) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 882802288686039088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 117658213859356) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010252492816) (lf 136352327729216) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941733) (lf 972881982244192264) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 15033172008) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 125358956118106) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315186392) (lf 999903580276899852) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043618172539877081226) (lf 963886877550231636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231119024) (lf 128654404042796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338135) (lf 1130511268944838682) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 56628540153895) (lf 16643981323) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 1062977070778040484) (lf 1130534363252768862) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 127556100358214) (lf 548899)) (node (lf 57727112224777) (lf 9150359765465805717532) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314768067) (lf 8412724206189379584058) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908841) (lf 675614715594063880) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997285959254020) (lf 819740903148535836) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 1035922479140667432) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 136352864600136) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 8781587002582412951560) (lf 974899) (lf 974899))) (node (node (lf 46731190509573) (lf 954863185889493046) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 136354743648356) (lf 14564368585) (lf 14564368585)) (node (lf 140754267504860) (lf 936856480001851412) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14966841503) (lf 1053959967663112203) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 8265042165009354391606) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690051161) (lf 1130525563401519142) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457381) (lf 8191327260602071187536) (lf 1597603)) (node (lf 102816082665643) (lf 8264979100320919928860) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906414733) (lf 8043735284817523802176) (lf 15906414733) (lf 15906414733)) (node (lf 1117020816129425608) (lf 828753600028393480) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385055) (lf 10469212171) (lf 385055) (lf 385055)) (node (lf 105564995960976) (lf 12482723880) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510599237829) (lf 8634103163766457532500) (lf 121510599237829) (lf 121510599237829)) (node (lf 991349) (lf 936825693675880460) (lf 991349) (lf 991349))) (node (node (lf 14563860617) (lf 981886979388424203) (lf 14563860617) (lf 14563860617)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 1130488178260787212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 747680006213517334) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9150548930943806783542) (lf 56630687948871) (lf 56630687948871)) (node (lf 141302345441489) (lf 1130517867491098672) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 101166478835754) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234498250) (lf 7674638242969750470664) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695903) (lf 125353654517800) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 1008923970718318632) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 125358687682646) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 855777397084340236) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008792731) (lf 12885426187) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223011888) (lf 8486484153190006341676) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853205) (lf 138001058545686) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 7969759136447480545306) (lf 3162383) (lf 3162383))) (node (node (lf 10773096719422698307588) (lf 15301959780) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259986953) (lf 128655075131446) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772442787) (lf 138003609010270) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 1044931877553094704) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907596) (lf 8634058096983858167836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206735) (lf 116561655005256) (lf 15101206735) (lf 15101206735)) (node (lf 7449960551) (lf 7674728314962298044424) (lf 7449960551) (lf 7449960551))) (node (node (lf 14026940553) (lf 954857688331354156) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 15704342568) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 9150621008329054142554) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058409375531192) (lf 1044912086343794700) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537361549) (lf 1026937272601968724) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 1130525562596212762) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 101166076182564) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120685952419553286) (lf 1008892084880736284) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128107132035209) (lf 8265096210403906191418) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029942616135) (lf 855760904141242376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 114361557975110) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 972885277557702724) (lf 1204357)) (node (lf 10920940892388331929608) (lf 7822239228152575868956) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15906513099) (lf 125356808634426) (lf 15906513099) (lf 15906513099)) (node (lf 66527500755017) (lf 8191029983444245594120) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11611021453) (lf 864776894657298443) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 981884780365135912) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 117661971955796) (lf 14698569923) (lf 14698569923)) (node (lf 13651122103079349665842) (lf 8781650052977196253192) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1243039678521843716) (lf 1008906381149601846) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 11584825526706189451290) (lf 102266124582956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711950553) (lf 16845881461) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 118753161953300) (lf 17249018081) (lf 17249018081))) (node (node (lf 1843359) (lf 14362435670) (lf 1843359) (lf 1843359)) (node (lf 14295834821) (lf 8043735279319965663286) (lf 14295834821) (lf 14295834821)) (node (lf 1585320401457348688) (lf 1130511270018580522) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 1044936279760633894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 7379562406379015110684) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472298791052) (lf 8634031095177303195712) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136355080077512) (lf 7453232278088559411208) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1187979) (lf 94560953106439) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 1008911876090232872) (lf 3691405347) (lf 3691405347)) (node (lf 120960574963908) (lf 126458065109076) (lf 120960574963908) (lf 120960574963908)) (node (lf 991351) (lf 1071933684510261260) (lf 991351) (lf 991351))) (node (node (lf 1777849) (lf 12482723847) (lf 1777849) (lf 1777849)) (node (lf 105015911309487) (lf 8265096202707324796972) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029675162) (lf 1130500272888872972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1026943869671735392) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 119858981978166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 16845881528) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 1071961176328224810) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651596) (lf 8265096193911231774748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 9150593972437638709312) (lf 16040730831) (lf 16040730831)) (node (lf 9224444022773874507946) (lf 101164197134344) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1140957193) (lf 128652189450280) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 9150639020528540401750) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1008916276754251848) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575609) (lf 8412724198492798189612) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1130517865746268182) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 936849887898239002) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565667) (lf 15435874315) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 7822284280641524072506) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076773038304280612) (lf 138002668585030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 12752191558) (lf 3227973) (lf 3227973)))) (node (node (node (lf 221195) (lf 3539325) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 117661166649416) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13503516619794991923246) (lf 909801896486158344) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 8486529217773582450784) (lf 119311441764553) (lf 119311441764553)) (node (lf 958573) (lf 936838887815544852) (lf 958573) (lf 958573))) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8633913996089433210934) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 138001461313572) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293467) (lf 936838887815823396) (lf 3293467) (lf 3293467))) (node (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249731208) (lf 8043744288718243676218) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108203214782563847118798886) (lf 675614712372822024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 130854232637510) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 1044949475108126800) (lf 286725)) (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 9150548933142830039098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777063) (lf 972852292208459784) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 3473791) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 128653330300956) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 8412724213885960978504) (lf 5704933395) (lf 5704933395)) (node (lf 1076488969238724782) (lf 1071931485487415304) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 11543085067) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 8633895976193365557292) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043081) (lf 126458870415456) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711431637323710524) (lf 882802288551657492) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1564831) (lf 981902372551442443) (lf 1564831) (lf 1564831)) (node (lf 55531042054213) (lf 8412580088802280210486) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708973774) (lf 138001058676774) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3440993) (lf 972888576092618822) (lf 1335431)) (node (lf 58826892337187) (lf 100066027552796) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832722061) (lf 136351925076026) (lf 14832722061) (lf 14832722061)) (node (lf 57731139051561) (lf 693629114103578632) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 253969) (lf 963856091493089308) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1116992771199516712) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076869) (lf 119860995244116) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056419) (lf 765688905285664780) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546408279781031942) (lf 12214919222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 8043645201829859950636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909840411) (lf 138001058430984) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 1044949469739221012) (lf 3187075) (lf 3187075))) (node (node (lf 15100780689) (lf 1026940568519524363) (lf 15100780689) (lf 15100780689)) (node (lf 125907571875973) (lf 116560447045686) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179345) (lf 1130534359763107882) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 972868784883286054) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 8412580074508629049372) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 8634040102376557953088) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 855777396815904776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 105557411561479) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 13422362664) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 8634058128869695373398) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 828747003226963980) (lf 974935) (lf 974935))) (node (node (lf 50031738724379) (lf 954868679756480523) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 9150539918246993887276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 936831191234428950) (lf 3293449) (lf 3293449))) (node (node (lf 15235080355) (lf 15033524320) (lf 15235080355) (lf 15235080355)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772459235) (lf 138003608961118) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 9150539909450900865052) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 126456722931776) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726117) (lf 1044936277747367944) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 819749693805658123) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759362289686) (lf 1117012562409111592) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 48934106603593) (lf 9150593986731289870426) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956299961) (lf 1044936278015803404) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043492070650799079562) (lf 13422878792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 125355869110316) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 15369281669) (lf 15704612970) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 8633941019886220738618) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307766132901) (lf 1130525565817438282) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 127556101013608) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 1044957171689521246) (lf 548875)) (node (lf 57727112241161) (lf 8412490002516081475612) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504387) (lf 8634058113476532584506) (lf 14698504387) (lf 14698504387)) (node (lf 1108013067185963174) (lf 828744803935240200) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9887580933094851559428) (lf 109960223064075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 954857684640038952) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 125357748158536) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 7969930263337716285448) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 7379535393577343860780) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930389) (lf 126459138850916) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105581) (lf 118759604551700) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 1008923973604081750) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 7822320307239519846454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008928926440472734) (lf 1130514568285077542) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 104465954029606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3375461) (lf 999917870841004102) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 7822257242551085383708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832771213) (lf 109964048269376) (lf 14832771213) (lf 14832771213)) (node (lf 128108608659657) (lf 828752500516749320) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647179) (lf 1026906486276390940) (lf 647179) (lf 647179)) (node (lf 864788446912544912) (lf 1026922976333217832) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 882782497342128140) (lf 1859763) (lf 1859763))) (node (node (lf 1237129) (lf 864793387331960843) (lf 1237129) (lf 1237129)) (node (lf 4094124061) (lf 105564659515436) (lf 4094124061) (lf 4094124061)) (node (lf 12765561280206010400794) (lf 1130522262853320712) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260675) (lf 828747003898052630) (lf 3260675) (lf 3260675))) (node (node (lf 1843393) (lf 14630469643) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 8412679167994082541622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821471) (lf 1130511270421233712) (lf 17248821471) (lf 17248821471)) (node (lf 3244337) (lf 855780697632538666) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8412697187890150195264) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 828759097586614280) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 117656804573224) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1008922871206674472) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 123159664394326) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 855774098549407756) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 1008911876090232843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223011888) (lf 117659287601196) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 738675005982015514) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1035953267949748324) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 125356540198966) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007363) (lf 138002266832970) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 7969876242132420296752) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 8265123215508996046876) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076880) (lf 7896161336625625464904) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906676909) (lf 999903580008464392) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 864785695783780396) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 1117015860944044072) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 9150612001129799385178) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 909804095509413900) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 963886877818667092) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 53332690001951) (lf 137999044624410) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 855780697229885476) (lf 3227927) (lf 3227927))) (node (node (lf 56628540137507) (lf 16644137080) (lf 56628540137507) (lf 56628540137507)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 1062975421309026468) (lf 630578715964833800) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 972885284000301124) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 972891881472720976) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 6863008536317934354460) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 8634085135074296856634) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500755045) (lf 7453160220494521352200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940485) (lf 819740897712504843) (lf 9731940485) (lf 9731940485)) (node (lf 12819226791) (lf 11543085096) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8191327221019652587528) (lf 811091) (lf 811091))) (node (node (lf 1243008891726479364) (lf 963870384875814966) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414163272303001642) (lf 8264979109117012951084) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16711885013) (lf 128658296356966) (lf 16711885013) (lf 16711885013)) (node (lf 210014640652382) (lf 972885277557686292) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302685) (lf 1053959969877868630) (lf 1302685) (lf 1302685)) (node (lf 14295802051) (lf 109963377180726) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 1130500274902138922) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 936849888703545382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 8560262142076933308496) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 8412553052910864777244) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472298791108) (lf 8265096213702441074752) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136355080093924) (lf 855775197792616456) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647199) (lf 10470121500) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 954868679756480552) (lf 105564995944592) (lf 105564995944592)) (node (lf 990910679573217476) (lf 125358553464916) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958565) (lf 972854491231715340) (lf 958565) (lf 958565))) (node (node (lf 14564139159) (lf 981886982677020730) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405495) (lf 9150485875051465343020) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 1130493675819008012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7969786155846221561878) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101272273) (lf 1130525564072607792) (lf 15101272273) (lf 15101272273)) (node (lf 3408183) (lf 909828291207708714) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9150485866255372320796) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8412724209487914467392) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234498218) (lf 7969786148149640167432) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1695919) (lf 126452897726504) (lf 1695919) (lf 1695919)) (node (lf 1507506) (lf 1053959967663112232) (lf 1507506) (lf 1507506)) (node (lf 1108007568621101266) (lf 9150611998930776129622) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194837147) (lf 954873081225707592) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 8634058105779951190060) (lf 21475369008) (lf 21475369008)) (node (lf 1810651) (lf 138001461198870) (lf 1810651) (lf 1810651)) (node (lf 3211535) (lf 7969786158045244817434) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 1117018061242564708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 9150639002936354357302) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 138004280098920) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 3441021) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 119857237147676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 9150539933640156676168) (lf 15101206729) (lf 15101206729)) (node (lf 61030076833839) (lf 7969876220142187741192) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1450129) (lf 963864887586111532) (lf 1450129) (lf 1450129)) (node (lf 105015642742935) (lf 1117021358502264872) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 128657491050586) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 8781559983183671934988) (lf 2056427) (lf 2056427))) (node (node (lf 14832345229) (lf 1035944471588290644) (lf 14832345229) (lf 14832345229)) (node (lf 5570650179) (lf 8043618185729653817398) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 1130534358689366042) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 88859811120685952352403462) (lf 1026906483658653724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 8412670162993851039802) (lf 128107668906121) (lf 128107668906121)) (node (lf 61029942616103) (lf 630578719320277000) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 118759604551750) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1044942872669372484) (lf 1335429)) (node (lf 10920940892388331913224) (lf 7896026204447548293148) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027415693) (lf 8634112156672061128762) (lf 14027415693) (lf 14027415693)) (node (lf 66527500754985) (lf 6125012661583527231496) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293049477) (lf 900805696441352220) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 1008906378532012072) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 675616911396077580) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1008906378532012043) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 9150422824656682041388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885001) (lf 137997836255240) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 122052099489812) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286289) (lf 1117010364392734806) (lf 1286289) (lf 1286289)) (node (lf 15369576645) (lf 8265096208204882935862) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401457315920) (lf 138000118366250) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 7822284264148849655836) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970471896088716) (lf 116561118134336) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 94560953106443) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 1026926274868150312) (lf 3691405331) (lf 3691405331)) (node (lf 120960776315076) (lf 128657088397396) (lf 120960776315076) (lf 120960776315076)) (node (lf 8121147495) (lf 828744804203675660) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139145) (lf 12482723851) (lf 14564139145) (lf 14564139145)) (node (lf 105015911309471) (lf 8412670155297269645356) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029609626) (lf 138001461116940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 1035951068926492768) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 16845832262) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 972870983906541610) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 8412670146501176623132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 8486529200181396406336) (lf 14966972619) (lf 14966972619)) (node (lf 1941613) (lf 909828288926007304) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 1105960) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 1026940568519524392) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621101206) (lf 136353804124246) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13872496543863466164312) (lf 104465953816588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120407194820755) (lf 1026930675532202056) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744825) (lf 8634085127377715462188) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 972878684917268506) (lf 3326223) (lf 3326223))) (node (node (lf 15369281699) (lf 15436177510) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 7896071256936496496698) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678058756990325784612) (lf 138003608223814) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 111063426596938) (lf 3342661) (lf 3342661)))) (node (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 123155772080156) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 131407411994831) (lf 936823494653034504) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1543675923) (lf 1026915282100977708) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 8634103170363527299168) (lf 136903762043093) (lf 136903762043093)) (node (lf 958557) (lf 101166210138132) (lf 958557) (lf 958557))) (node (node (lf 6375596059) (lf 14227767307) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 102266795671606) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 1130514568150859812) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 972867685371658276) (lf 3326235) (lf 3326235))) (node (node (lf 1035927981061849222) (lf 6715389547731715719196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766045320) (lf 8265105217603160948794) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 108203214755541699262988326) (lf 101164196724744) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 936859785516154954) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 999917876880851032) (lf 548869)) (node (lf 57727112241189) (lf 7895981168451274506268) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198019) (lf 8265123232001670463546) (lf 13893198019) (lf 13893198019)) (node (lf 135805324288167) (lf 999873890375335944) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3506559) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 136349911810076) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8634085142770878251080) (lf 6107619411) (lf 6107619411)) (node (lf 131407344681134) (lf 7674755336560062316552) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12013723795) (lf 11543863340) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 100067101294636) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 128657893703776) (lf 14564384969) (lf 14564384969)) (node (lf 2105595) (lf 12752191508) (lf 2105595) (lf 2105595))) (node (node (lf 1826975) (lf 981902375839809622) (lf 1826975) (lf 1826975)) (node (lf 55531042021381) (lf 8633941017687197483062) (lf 55531042021381) (lf 55531042021381)) (node (lf 8265145767599913156766) (lf 138001461329958) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522845) (lf 855780697364103206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3490145) (lf 1044946171204288582) (lf 1597575)) (node (lf 58827831877675) (lf 9150404801462079504412) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832771269) (lf 7822320312737077985344) (lf 14832771269) (lf 14832771269)) (node (lf 66527500509225) (lf 7674539163777948139528) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 981870486713761803) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 864793387331960872) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972254741) (lf 9150566961834990714964) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 792710503452540940) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 12214255627) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 8265006130714777223212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12765570287955625001034) (lf 138001461084168) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 999917870841004052) (lf 3195139) (lf 3195139))) (node (node (lf 15101075613) (lf 1026940571136852058) (lf 15101075613) (lf 15101075613)) (node (lf 15369674949) (lf 9150539923744552026166) (lf 15369674949) (lf 15369674949)) (node (lf 15101321433) (lf 138001058758704) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 1044926379994955814) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 8486367050803601473564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 117660629778496) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164705535475786) (lf 765686708141637640) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433739) (lf 109960491499560) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 1117002666804314152) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 119861129461846) (lf 52232641372183) (lf 52232641372183)) (node (lf 974903) (lf 855768600991186956) (lf 974903) (lf 974903))) (node (node (lf 50029859659795) (lf 963875882433953856) (lf 50029859659795) (lf 50029859659795)) (node (lf 864796144030826654) (lf 8043744281021662281772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241869909) (lf 138000118136852) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 972859988790263830) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 9150593966940080570422) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 138004682702958) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8265105201110486532124) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 128655746220096) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941739) (lf 104462732017672) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 819749699509993516) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 1026943867054456872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 8486529214475047567450) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 104463000453132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618172539944263818) (lf 13422911560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559289) (lf 9150611975841031946284) (lf 17248559289) (lf 17248559289)) (node (lf 53332690034775) (lf 138001058578458) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 855777398694952996) (lf 3326229) (lf 3326229))) (node (node (lf 1026915284114751620) (lf 1117021359777448042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 105565599039546) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474179749) (lf 1130534361910591562) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 130854635896942) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 1071978769453793374) (lf 286739)) (node (lf 26940786647049) (lf 8633850931400998748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246211) (lf 119859250413626) (lf 15772246211) (lf 15772246211)) (node (lf 1108016365787996326) (lf 855766401699463176) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887652990688889487364) (lf 123154362793995) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 963864884028997672) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 126457259802696) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 8191291192222633558024) (lf 974947) (lf 974947))) (node (node (lf 945853788618670227) (lf 900819990092513334) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2039993) (lf 7822257251347178405932) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 128658162139236) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 118760007204884) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 1026938372113596502) (lf 12819095703) (lf 12819095703)) (node (lf 13490495683) (lf 7896107283534492270646) (lf 13490495683) (lf 13490495683)) (node (lf 1004422578034032798) (lf 1130517866820010022) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1044953867785797702) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7896044218846057807900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 9150485886046581620800) (lf 15906513037) (lf 15906513037)) (node (lf 136904835915977) (lf 7674584199774221926408) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253959) (lf 1053928084040663068) (lf 253959) (lf 253959)) (node (lf 105564995961004) (lf 1035930175722176552) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400518164) (lf 9150593983432754987092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 76970511728652) (lf 1728691) (lf 1728691))) (node (node (lf 1515671) (lf 954865384644313146) (lf 1515671) (lf 1515671)) (node (lf 4362575917) (lf 9150449846254446313516) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287405265141786) (lf 1130531058946473992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 738672806958759958) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880251736208) (lf 14630871130) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630687899719) (lf 8634040096878999814198) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890961617) (lf 138000521019440) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 8560081977201117233194) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 7896107269240841109532) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8634058116775067467840) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 855780695350837256) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 123154362794024) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 1026937269984591912) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 9150593984532266614870) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1026926277485690944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223011888) (lf 9150548925446248644652) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241820701) (lf 1130496975025029142) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 55528088969251) (lf 1053967666459263076) (lf 55528088969251) (lf 55528088969251)) (node (lf 57730333745223) (lf 9150611981338590085174) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504007331) (lf 138002669486160) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 936845484885590064) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 8412697168098940895260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 8265096218100487585864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941677) (lf 1071961174046523400) (lf 1941677) (lf 1941677))) (node (node (lf 1187977) (lf 954857688062918700) (lf 1187977) (lf 1187977)) (node (lf 135802505339063) (lf 15301640232) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 8634112174264247173210) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315055288) (lf 936825693676290060) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 981901276328181844) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 136350985551916) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 1130514567479771162) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 104465954013220) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 819740897712603164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 7896161328929044070458) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 5534653800828964536328) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244363) (lf 1044942878038360132) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1044953873557291096) (lf 1106053)) (node (lf 10920940892388331929636) (lf 7084369465202851627036) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027415749) (lf 123157785346106) (lf 14027415749) (lf 14027415749)) (node (lf 57731273498697) (lf 7674521149379438624776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8560262102494514708488) (lf 811059) (lf 811059))) (node (node (lf 10182981046450943836164) (lf 963870385144250422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414163272303001626) (lf 8412553061706957799468) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 136904298930377) (lf 136354877866086) (lf 136904298930377) (lf 136904298930377)) (node (lf 25636552814) (lf 1044942872669356052) (lf 25636552814) (lf 25636552814))) (node (node (lf 12953313437) (lf 14362402902) (lf 12953313437) (lf 12953313437)) (node (lf 15369543875) (lf 9150485880549023481910) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517712) (lf 138001058709546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424553) (lf 972878685722574886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3539301) (lf 8781623070961850581072) (lf 1089541)) (node (lf 102815948431523) (lf 8633913981795782049820) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280788394124) (lf 8412670166292385923136) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 128108541542600) (lf 7231871349203642138632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 647215) (lf 1116978478555529244) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 963875879145439272) (lf 1466419) (lf 1466419)) (node (lf 120960776315090) (lf 9150611997831264501844) (lf 120960776315090) (lf 120960776315090)) (node (lf 958549) (lf 999876089398591500) (lf 958549) (lf 958549))) (node (node (lf 1515657) (lf 1026922976333217803) (lf 1515657) (lf 1515657)) (node (lf 106115691405487) (lf 7896161321232462676012) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 1130494775330652172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 104465953898518) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8412697182392592056374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821465) (lf 1071953476190060592) (lf 17248821465) (lf 17248821465)) (node (lf 3424567) (lf 936849888971980842) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 7896161312436369653788) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448523) (lf 8634085138372831739968) (lf 14027448523) (lf 14027448523)) (node (lf 9224444023324234301610) (lf 104465953783816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600842271574581133446) (lf 126450682626059) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1458340) (lf 14362001448) (lf 1458340) (lf 1458340)) (node (lf 999917878962176150) (lf 126458199326806) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577781943) (lf 828759097855049740) (lf 16577781943) (lf 16577781943))) (node (node (lf 102814874558611) (lf 963880280480464968) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223011888) (lf 119858310889516) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853149) (lf 137998776188950) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 104465953931290) (lf 3244303) (lf 3244303))) (node (node (lf 10773348921001831055364) (lf 1053968765970890854) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 136351656640566) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930162520133) (lf 138004682752110) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178821) (lf 8191327243009885143088) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 9150566931048665137180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399313) (lf 8265105225299742343240) (lf 14027399313) (lf 14027399313)) (node (lf 7449960527) (lf 8191237149027105013768) (lf 7449960527) (lf 7449960527))) (node (node (lf 1712273) (lf 981879282806915083) (lf 1712273) (lf 1712273)) (node (lf 135802505322663) (lf 16643981352) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900403601495457864) (lf 9150639022727563657306) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056411) (lf 882787994900283412) (lf 2056411) (lf 2056411))) (node (node (lf 120956816408716) (lf 1053958868151468043) (lf 120956816408716) (lf 120956816408716)) (node (lf 6644392003) (lf 8264979114614571089974) (lf 6644392003) (lf 6644392003)) (node (lf 6376087583) (lf 1130494776941264932) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 999900283352629284) (lf 3244315) (lf 3244315))) (node (node (lf 100617059360931) (lf 1053928081825529884) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044953874766045380) (lf 8634031091878768312378) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 57731273252903) (lf 7674476113383164837896) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 122058139484230) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 7969930296323065118788) (lf 1597573)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 126456320278586) (lf 14832722117) (lf 14832722117)) (node (lf 57731273269289) (lf 6272586614173472079880) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11610988677) (lf 954848891969896476) (lf 11610988677) (lf 11610988677)) (node (lf 35737416605737) (lf 1026920777309929512) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 693631310173995020) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 1008906381418037302) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 7379562415175108132908) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187843240136) (lf 1130485978969063432) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17248821441) (lf 127550328717332) (lf 17248821441) (lf 17248821441))) (node (node (lf 1581213) (lf 1117010364661170262) (lf 1581213) (lf 1581213)) (node (lf 13490495621) (lf 8412670160794827784246) (lf 13490495621) (lf 13490495621)) (node (lf 1585320401323098192) (lf 1130514568553513002) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 1044939578295517222) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022243) (lf 7896071240443822080028) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062970472298741900) (lf 9150539929242110165056) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 61030211084331) (lf 7969741112153366380552) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 94567328481320) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 12885426216) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 136353669906516) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 855766401967898636) (lf 8121147479) (lf 8121147479))) (node (node (lf 118759605059720) (lf 12483387450) (lf 118759605059720) (lf 118759605059720)) (node (lf 7084410014100092207262) (lf 8486457131592242069548) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224362949183415074970) (lf 137998105100300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 1044936278686892054) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 1053965467436007520) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8412724203990356328502) (lf 1646665) (lf 1646665)) (node (lf 7181475939) (lf 138002266783818) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 104465954111536) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 8486457122796149047324) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 8634103152771341254720) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 936849886690279432) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 1138728) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 1035947767908483112) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 8412724223781565628506) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583272) (lf 101164465569804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073901723) (lf 1035937874518523976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575601) (lf 123156845821996) (lf 12953575601) (lf 12953575601)) (node (lf 1810645) (lf 1130494776270176282) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 999900282681540634) (lf 3178773) (lf 3178773))) (node (node (lf 11611185285) (lf 1117019160754192486) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 8043645209526441345082) (lf 57730333810761) (lf 57730333810761)) (node (lf 107598678076771388835266596) (lf 138004682096710) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 114361961480272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 9150593952646429409308) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 8412697192288196706376) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 972852292208869384) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 8043600165833586163756) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 125359358771296) (lf 14564384981) (lf 14564384981)) (node (lf 893021) (lf 882796790993436692) (lf 893021) (lf 893021))) (node (node (lf 6375596055) (lf 14228217940) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064244931) (lf 7822284278442500816950) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025195679) (lf 1130525563267301412) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 7969930278730879074340) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981531652230) (lf 6862963500321660567580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8412679170193105797178) (lf 1663051) (lf 1663051)) (node (lf 131407277777123) (lf 882780298318872584) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 1044946176573243466) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p32362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450607d8101228146f643f87baa28345046af51bb81a60d228dcc03b00d946de37c86a90d3a06148a182fb069146d66c685f91bb146ce436874aa247448c15251b185b644a28d7cd5f0bf235b283ac69b0e0a41d442851aba3561c628d6c6b3220e46ae382907510f91cee39d887d0e3146a602980a28f3b21b43ce517ba2f61e3a8d3c05f232d469605c808d0ea621ac3a451a38102013405151778df21bdc6788c1f028a2a0a399c78d0f261c94399873d0fce45da8d0c72b22e71d5c05c4d23a2e609fc37c86f722ea358c6ce8d2308a633c460f8149233f02e43a987570e4a1cac39e87e322ef45dc038519d90b61f8a8cdc07d04fe1be437b86f52336112468a8cf1183e089c15287ab0e4a1d4c3c680b9232e05246af519b8dee363c6ed919708a61e4c39987e7076e0eec1b984bf1bc211742c75199a26237128cbc1b703e146561b984c70779464e8898291232300bc124518f80be1be437a81ef225206c46ca918d852209228c5c4531b5d462632283730a4a1012893c083224d461e37a8b690ce62daa6abc07d049e03746ab518581f604048a08d62a30701b4001811ea133013c84c5181810e45a622b80d6a2cf0a540339167037245a48ad472f8e5e02e28bfc85b0ed945f63b6917b90b61d5a397c72f0eb11ebe39987aea2f305ec0be8d5ca2ef001c1db4d5784fe449402e80611aad45d603d807d1ac545ce07280e11a551da64358768a2e301b48b7c0b92243448439e516d898e04928b5c29500ce45a617581f88ef3212c3bc51678d52459c17582d2955f1be41138673155d459e14a86f9030a0d228b2c6f906b20bac1a0516385b60d2c85d472f8e5e1dbc08f516184fa017c37c80b9224a1d5c1a5872b06821e3c16d81eea27b44f43c6515f82f6047a8aec1732291456e35482d4a1770a8c85d81eea2b321ac3c6477590da1dd28abc7090df21bd41398277010a0a448aac1bb0491454e43587dea2a31114030817d01721d4c3ab87250e561fd43f184690ace0ed28a7c86d0ea945360c286f90516452e1af8344a2931be437b91478106059a88ec6a90d3a019403382fb22394516392873d00d9450e37c818506b60d128a0c18b22251e463b7884b0f2144fe08f806d0ed244f6435873ca27721b43b04dc7a2760c2c6e3513b8df20d041808dc6a2671be437a8085226542be04390aea2731ccc3c95137910220fe439883ea26b1e4c05c87330eb5449e37c86f7224d44ce1488244a2631be4176912f86b60d02896c74d0e561d8c08a512b8106449a057c0b3015e44a60db81eea24f04140b551258546448e05c87ab224321ac3a9511f88a2377a88ec6f9019603341a4511b8a06136288cc067052a445e0dc81f8a22b0c0c37651138df21bdc832c08302d50d0e35d906486830d0c0688340a2230e6c3dcc55f09691ce639c87b8a21f13f437741c583860714358510d8c5e1baa885c7c906a1442604c843ea20f1aec38c50dda1ba1eea882c7cd069d440e36483af0995440615f82d4a1ff1b4c38e83070ddd1cde413873721fb1f441a850fb8e761f2287cc5990d6e11fc4128801095943de0dd805303cd43d63638718a1d3123487447b390fe1eca879c0d50b1943c60c98346a1df0b04876c30f05a943ae24684ff21d3158425b47358e6a1f32873c30b05a9439616082d48dc31acc37050e38aaa1c4a870c6d10a121c7418686ee90ab215434d480190c620023e1c81510521f0a407c87f101d437e40790dd90fe217286dc4cb21b31ff4403c87f100d435e37c8323064a0b3412150d585220902869c28f04854346286871b0dd5433e3338555082210d2866c86110c62092865c5e90e2212d2864c6c705c5431e35b84e508fe12aa862c1bd03760c9a861c323064e02140dd8291048542fe85f8e8d079639fa860c71b0de542fe1ef8e91079e39f285ec71b0c7542ee3c6886b0f550c9e37c832687bf0f7c1e48e82a1731f9485bc84b0edd42d616082d2a167061c2c550b18e0a20c44318874837f06f40df86b0a15f117420a50ad8da21612855c46101ad42a62ad843aa14f1a7c35584d8a14b1164851c1870b0d428638e86f2a13f1b3c378509d8ab610fa84dc0bd019606ba84cc06307e601d284bc66f0e2542562d5909388b211ea848c0d1035d423e03183ef00e9423607a908b86c60aca844c3b5210f11a43ef908590d61fd2841c28d0d11162634e84d90b11137626e86a109ad16a62dc85b10e2516862d485a10e25420622c847b017e162a2c4c6f50df230022c2c58901a6161283fc1870b5611642c5507d892e1264357907905a541ee382834f10e221cc3e5507983ca077401a50778ac61c4a83ac87f10dd41ce1498244a0e31acc36f85db20df217c417c873105d41b6353906b8cde41a62ad8712a0cf151429450658dbe418e38b906190ba417e43f887ca0bb146c377505b821a059282cc6ab0d421834304829703f1415e82b8cad09ce333282bc4eb09e2326a82ac6b30d821b82829d05306520cc451c505394920cb45f35051987a0cbc5a1504f86620ccc596504d94920cbc508504b8922124c01a5047a08e41263308af2a08f078454a504585720ca418a504383820a3c10050418a8a159c81fc4870a4d40f681e84eb09da30aa81ecc2909ea310281dd03b171e13d45d5503b89d613b45c9503983d6085a36ec6b30db9) (ReplayFast.packedGroup 6 0x44fc1db521585b607e2909c37708a6483e6e38dd6a413061c0c28dd2a3b71d043fc51a9842a0f4c8cfc05b233d460e1cb85eca2f7131c8df41918322374a8a2d1fd1b3144d63a980b89aaf10746e64d1ba41636623bdd1751ac606dc16f4771a28a1d4a398cdd7050a361a1bac24b05490d362fc917a832f060c0cb42dfa26a07c20cbc19701a246dc6aa4191832235520cbd213242e065c1048dbb1b560d8c1a64197a42e484c08e80d1030e485416f8dbb032e0dd41bb8dd686eb06046b4807b23b605e4068805b0dee1bd414284550e6236ac1ba81f10f2620743ad87e701721dec06d8dcd1a7a14949019183189d1cc6142805b01c202e43a9886b0f560a9a0cbc1811ad201ec0bc80bf01a2031402d86f50df2065c1b18dab01c209f41bb8dd708aa449412582451b32355c1268d3d235235ea1bbc0d301a2472216fc11d030203440c382df236e35a216fc34b2426047406882df041246dc1a6c0bf01a20acc6d542df81a2047490a921301a61bd490b920923b601ec0bc80d301a2016c37a82df1b9e038c22380b90eae216c3c7837703e10b7e3b882df05ba476c080805b0e6207c43c9881d0fce1dec6e6844d0a4a0d323bdc0d3018a1bdc37a84151b960db4263845107791cc606980d10dea0dde2f8868b1bae0dd62fc8dca869b346c03d817900b61d6c398877b0172053c0708331241e0d3400a87cb06ea0ddc429c87310a61a6a3b8d1db02f2016c90c877103dd486606980d10dea48261429208a42f047406891b68ee31e4c40e877123ed48568db8dd2a427047406891b71b0d484602d8205007a01b23d6c7410f5945be8b78072a41f00e401f920f1a79476e06880c50dea1be40d881b723b5483e2158dc8a41b17c4345520b84f636aa904c6871bad460e3228d98a2f70f1c1db513f8be207ea007c05b22f620743c981ef001e001489f517b80b61d143b89182a23f115488f41f3a2f607ca903c24b0559481637c828b23a945568bf8776a29f005405c914f0e4d35e637a86f91af2365404291548fb7216c3ed47e98f8e1fa2901c0810dea1be41318244a4031d5405c508588de42143a951ff8ec204528fec085181945ae0dc916aa3f7016c06d808b00de47e63a0874ca3ef040408f51f58a8a121c2b38528a3e71be48f847bb80ce1eea8f8c18b23df0a2c1a2422d80fa08b28f6d1eb042e1e6443251eb8d6647aa8eec32f06af0a7c1ab479782ce1aa418082d48e6b1cd43cb512186520d3a606c6f50df2303288dc8810f7b21cc3de47a18ff61f1c3a8474f8f4220743a75117810203ac13491a8a19b45346b24cdb90c21f32611c1cd05ad30360e0828f04912f9636f8b878e0a217c43988708f33213c3cc493989be04c426a487d8172448403747bb8512445a2c4d0cd0b31059e8ad86f50df21eec49c86f70b1221f46b4830f18462e1c0c08166970f1c2c37a86f90d4e04ec0d08dd1096e30542788bf690fb1be41ac83408b131bdc37a86f90f7630348ee86a90d4e0b5c39591e31a3636ac08e830b061e2f94611829f1632078460c862323d6217443f887d220e15942b98569180216242818c148f771bd43dd911b19b62e1a8f5c6bb0dbd446e3dd86f923d6336c1a08dbb23c6047468d86c723ba1bd41878c6922361594883887d110221fc439885d0f7a1b7c8e686230656317c0f08b2aa2371bdc37a8c4f0d3a1a9c6e985730ad2311488d8c569a4334846c151eb8d520b5a8f4c30b05a5479e440881190e6204266dc30b22b51eee8ee86f906960ca41a091e31a3604746dd91e705720c5c3dd87bf0f8a21fc43187d50f9221743db888923d20c3c87a86f50dee33dc34e86a70aca15cc2b48cdb223634228f4c6c10dbe0b8c105834ea3cf1bd45e9510ba39a1eec43f910a90c3218c43051e58eb602e28f1cd69224e35528f0cd5323bf449c6b347ff90e61ffa8eec6f515e5476e1248d98a3b30d646b350fb869e43ec3dd51d78d8a15ac38c51d381061bd437c91d2a3ab062c1a451d3848e091401780d1222547460d88246a24f062489351cf8076352a8e6c2b9062d471e37a8299230f116c34347618ec221b439f4a899ac619146b748bb9176459c6e386a50d3a18448c348bb8e561aa434e86f9053206141a491c705f622ec6c28209025a349245dd133030a1a7435482990df20d2439591c705f6449c8ba9185068a0d2c37b86f515122a4445d86870882117c22d8461239644940728de91bc214946b851cb829215dc6b951c78df20a640c283490e560bd46a991c70d4e1a7426f8dc51b7a131c5a651c98dea1a1a8e3c6f5238b118434351c388b6035a8c2c27b04fa36028b6c05d1b4636748c2817f22d946e637c818f05da0d228d1c0e7234544be37a86828f3721ac3cd472b8df20c04897472580be09fc05c87570e561e3c3a987250f561be489482db23720d028b0c08505221be437a82450492092c0d89160a3730d2c1535193817245068bd9128a263216c3c7474190b61d026a6c05f041246e2690d13122ce464c6908dc70dee1bd46a6914102f205ec6af91430106444c8ae80d5052200c48ab8d371b0210541278d8d0c8a2daa8c9c6f90dea01dc03d807d1abe36040c59192a283459c6a6914100ba371c8e0827f0df202e43ab872b0eda0d6c1a082db023d47062298d8aa37f017405c917d0249348607081371a41)) (q (ReplayFast.packedGroup 6 0x36246ab4771828e447c03d817d08da1dc41a6920f0506016c05c875310d61fd40c882891b3646e46e791651b8136261278d369a7f030c159434d8ee236241a680e101b6038c6ab828b1a7d0d360a3877108da362490780870dee1bd406a841506f20db413c911f02fa01ec02d80b90eae216c3f1834d051648846d685f91a410d360a3920f00b6372c6c3834d1b9136263b88d8901c2036c0718d57229a34fa6c4c46d028e483c1418771223e05f403d805b01721d4c3ab886b10b61fd48cf8d89244134866908d849b131e3c141808703221bdc37a85691afa369420b8457082a009c1b680d71b1211e43398d06a443483c6e58d8b244636ba8cfc147223e01ec0be846d241e0a0c02d80b90eae216c3c7875310d61fd43b881911b36467c8dcc1910df235f48d0cdcb068a0d646de519f9b4a376a8bbc1910df234d66c38d350689375e16d83489b37021c37b86f51b353696141819100b61be46c78dcf036e17e41a482db03e9366e22b80f9244210526bec3cd244d11b62368d5da3fa459c6cc446d828e483c3b88087223e05f403d86f70dea357423680d504f20a4414384151b96361c6d583790bf20384104922d1b9111b66ae8147241e1dc40c886f91a7211b4398827f050a0d146c18d3586b23612236c6f70dea021c37c82490066105422b81bb048a092c34e86a50c22447c0be807b00b602e43a9886b0e921fd469b8d35014215a48bb846d1b1e17e46ed4d5d8ee2051c88f817d00f6016c6d28d811b320a146be8d39234235726bec1471b4a36041428d991b3a1dc404386f70dea0354145841506da0de46eb8d9a9abb1db40c886f906920b6c8b68d4f2372365a69fcd3b083a36ca69cc08703221bd437c80d901c2036c0718d390492009406b84571b66480c6a14d378072023a69acd431a6e34fc69a83cd0bf208148cf47718a4a051c88f817d00f6379c3b88d7d1b3e373414a828b1aba48926bec7710a4a35f26aec0e124511dc60a385251bce1dc46cf8283223e05f403d805b1aba02e40708db1247345346e64d5d828e14946f387711b3e0a0c0be819100b61be43ab885b0eda1e3c6e68349068a0b6c6998d5d1b191dc60a385251bce447c0be807b0ee2038406d8db124063502912cd8d1b62488e10487249afb0a446e6477180b61bd437c80850ee134ce02d9129041236fc1ac8db08ee330341248d8d03760a146be80b9040a00f43b841479a66051c22f92252391051e69992252446051a91bc0e1089646a20a3cd33244a1bd40a386868edf110c02d83730edd487e02d876f879a0eda0a3cd331bca37a40648ddd06e60f346e981471b461dbc90f9178a46b44a491887328edf1be40c88349079a34cc6f283730886016c37a876f076e48c62f88682a4130d646e25193817248c43a9476f85b6379422180e300f6016c3f187e510b6212c3ab876f01720a046c98d5d85ea47dc6ae414783221be41a482db1bd2038c03d805b0dea30341248d93036206ec6bf8205007a01c439e886b0e4600540a391929a6701ec37b86f502fa149490480c701aa09e4146829705320a4c6998d991b9637346d58417082a03841b68dad246717c43404dad80b611448d08d889a77038406d8d3a9b13016c3f1878f076e0f1c6c48dad036e08240f84d9b82fa01ec02d8d391b2a36746c08d9b01b600e42288209078e065e0cb80b8a46321ac917c7f508d548b61e3919ea457082416f52098dea461c37a8687245614940be807b03221be4220845f1bb237349048de10692357407182db0202131c8df827b245148ae292817d0dea1a1c03d86f50df20324220845f1b9a37846cf80e3181a09246c681bb1afa08148b09229a29a36c2913c56908d1489614c8dd2a447116c8e45221804e035a699c07b0e161bdc38486f52442021c22f841506da0de421f8089244609e414c8d571a66372a911c6f5243a48862928dcd0532450c6df521fa37237128c9cde900f6110c90f8da30502464a90fcde908860ffc03d870b0e1245846da92030875487622f8686a413373414c9208a4330a64343521381d2035a904d1b91b7d45d637c80850dea0a4c12480330dee117c20a515188b61bd414986869baf01ec699c0e3079a45420cbc7570e8201c20c8c6f501a2034c0c0819101b6038c0cb8d331ae210743439218832f06140cb8dca86ef16d423d4197830e06140c1819101c6036c0cb91fd06ee45d46cc8d558d4e1a7426f86f70dea374c6aa8dd71b9e34f4263841d241233128bac187030a064407180db1aad35166a2841d1bd1355e6e98dcf1a7a14946ab4d399b4634e46d08525083a367a3aec75d017106460c881851b9535766ae85251ab106460c0819723fa45d40bc805b06ee484c0c88d751ac6487414180b8a41319146e6419183220ddc0cb91fd0dee1a7437a86a7030a061c9048d991bae487c6aa84df098e37343228525198946266cc82831bad064690983770302065c8fe917502f2016c08e818f032236646eb828301721d5443687ed243e46246e6521f8302065c8fe9175242605e402d83771bae366414180b901a6034406580c50dee1bd489fc415227e0de46e4521da4260ddc0cb818101a6034406580c50dee1bd490c8415227e0de46b5521b898e356290cc19723fa0604544c797151235d290bc645080944fe3ab885b0fc60db4019805b078e) (ReplayFast.packedGroup 6 0x355c144908aa2fb48c48bbc75710b61f8c3b78dcca10f1a1c90743438d660d0a6abd14d1aad07ce0f980b8a10b0a048944de79a72374a6abc1471aae1e246e5920f1b0e1bdc352869d0bf218446784d579aae373c6c381470dee1a9434e845b1b96184490785f919e1369607c90849aaf355c220844508921e246ef4d579b0e36940c886f71aae163c2c58789097e16446e583cd210e379a6abc14700f6118422e8dcb241e37342fc83731aae1dba88ec7e1211321b43f65085810a0a1c06b4de780b60f346f3507f888e37726f5c05b01721d4c435873d00e2001416f4da59b9601ec02d8445079a36943c487311ba605f405c87530eae21ac42d87f50fc611bc2b58de7876a0eec1b683731bae46d46f34da5879a111403d805b1ba6361c0be8da5241e1cc42fc80b90ea61d5c435885b0fea1f8c237856b0775369606a8445028e01ec37a845f1b9a0dcc6ab8d7fa4621dba6abc7e110da1fb420041d39a7a355c6cc4147828e074c07080e31a7245346bf47258dee41fa0e9c1d322ce36920e9c72503a6483c6d2914d0e171a9434e86f51b161c2c6d74da58e4a372a6c8c0b922fa04820e9c1d30e4a372c691c6f524311c960a38d230e4a459c69c4c1d81721d4c3ab886b10b61cf43f1806f000e0ed2392cd23183a074c0a3807b00b61bdc6f5920f08a61c946c887e310b61d5c05c814920fe1a7435286111b1e17e46d24d398dee34e26f5cd2303a6051c37b91c9053234e683f8dce9a471bdc0a3819103a6162c2c8858f097e01ec02d8445079a34e48fe8d5d241e459c6cc82831a45357614b91c89a730f342228c1d0dee051c0c881d30b1616442c784bf00f6016c6f2920f1b22348e69c81491a4602e269ccd391ab937961e6844500b6472413c8299052636646c38dab036e08246f283b506da0dcc6eb8dcc9bcb1bd43f3881d0f2648cc0f84c1d828e30746a24de385ea0d226d6c289239130766d681910dee051c0e9858b1afa48e402d81d3028e1bdc0c8858f097e162c2c883cd088a307269ac5f11a6936b60a38dad1a8b1bdc83f914d1b9d1c9622986f70322163c25f858b00b61c941b683731bae46d46a283ba9baf1bdc37a8dc9810e10526dfd11d01ad1c9622986f70322163c25f858b00b60ed41de83d10bf21c926d6c1d30f12483c6d685f9229a361a6d6c05b03a6051c37b81910b1e12fc2c585910f12483c1e68d5d88a634d684383ba9a47114c8424c1d86e64222236c7f508dd074e0a386a50d3a1bd4230920f03a6372c2368daf22ce362c385c61104122bc43398af288db064406a86f92342074e0a38461241e1164352869d03a6373c2368db322ce363c30885f904122bc2236c19101aa1be40a3845903a6373c1a283591b81074e0a38461241e1174220807b00b61bd437c83cd03a60a0c23691671b9a19146108149232511b60a3846108b21c2c90781d305060f3422e844100f6050402d86a50d3a1bd437c8611183a191423680b90292308260ec19100b636c46c691b50412466a236c75710b61f8c3a9886b0fea0f3402d846c8e17051c22e870b183a37348b28dbe983b30740a38461241e074c37a86f90c8a308260ec14708ba48e4220807b028e118490781d30506016c0a480b90eae216c3f1875310d61fd41e6846d8dee0dcc236470b828e074c22e80d503221be43858c1d1b9a0d141ac8dbe983b051c230869d0d4a184490780d503221bd437c8645183a17e469a470b828e118490781d30506117422080d500f6064402d86f9029202e43ab885b0fc61e3c8bb81b70bf21dbc0fa8dd71b99074e6ae814708c2116438583cd241e117422080d501920504352869d0dea1be43088d23048a092c0e981491a72369637c8c1e83a7364403d805b03a636c46c682092245364613f82851b05348e02d80691b2a360410485f91a451c2e0a3845d08b21c2c6c88d57229a36626c8d14d1a791c2e3858709011210ea3b8c03906e602343a6874b10b621b43f187f70ee135fe37b907f1b651e2637a87889afb021c37b86f5082a0de401387090512366c06b80eb213935161e883cd1bc616946f047ab91021c523c4c28d0d0d1dc602d86f7079a11b61da84bf0b0a164423741d380f6016c05c875710b61f8c0c886f706e611b46c181d301aa163c2c584bf076a0f441e687259b2216946c741d3810a1d4c43587890dea1be41228249049606c40dd8d77007a083c0e9446d86e6021402d80b90eae216c3f181910dee1bd437c85f90ede0ef425f858f01aa11641248db3036248aa1a6c0f501ad051e0a3834d0e4a37742368d451ba61dc48cc91788ee337ac3d5828308a601ec02d81b70ee217e46be82de9a8b036c0718d449a731bd437c8673184111b60a3834d1bd6368c69c846d1ba534e61a68da30e4a038469c82871b6935f61048db48e4b0d3439280e11b6a45346e94d57850e480a392c147069a37ac6f2844f1ba611b46d186450e4a1eae8b38d928e4b051c1a68deb08da368c03d81410dea1be43b88db504121c948e58ab08ee3064437c828b24120d12236c19100b61bd437c8085181a0a448998d9304920d241a2824b050a06c40dd82db069635fc10281ef0f1a21ac3d582a3229a36d21a6c34d08da036c07191671aad11b62368147069a483c141911f02fa01ec02d80b90ea621ac3a487f50ee2459c6d58dcb1afa))) (q (q (ReplayFast.packedGroup 6 0x35c2384c3cd098e01bc1da81d3a2a61cf20cbc45b0f11050e03581910dee1bd437c8d691b32020c0a1414780d6064437b86f50df235bc6cf8143a32205aa035c191028e050c06c80e101c601ac0cb8d3b1b6602040e987091b5d074e14c845b228636fa0cbd14d00d7050c0708dab03a606440a3814301c6065c6e786f70dea1cac1448d9b241e37343228ae100f6051c0a180a703a6065c90780e303221cac1448dcb01b6373c6cd8dcd233e1fbc42d87e31a7235541b98dd300b601ac1da813109823742395c1d3028e050c06d80e3032e373c69e920f083a37343228d87241e1bdc352869d0dea18446e585f919dd074e0a180e11b56050c06d81d2832f050c070819708b61e246d5470b8eea1f820cbc14301c6373a0a1c14702861c2c0cb87311b8e459c39591c104121d6a398c1970e16110469141979b961c2c0cb84511bcd1cae8c58db88e17050c0a3872b0e621d546e391670e161d6e37b86a50d3a1bd457086730c222b7a122c05b041209123aac6f50e620a640cb81910df20d24395875504f61d6c8c382db00f6363c17a8d5d1ab624d43b8810102f645ea3adc72b0eaa09ec0c887310df20a641a482db032e01ec02d86f5041244a43c9881d0eb602e40be87710d0d1d5639581970e620a648e381910df20d2416d83450696016c37a8da1010a303489982491b1e092c0d8820904fa42ea398cdcb1a662fec0cb8c0b00f6016c39581430e6247f468d80b90eaa21b43f6875310d61d240a38dcf241e467c6e6841d1b1234f2699d1450e612fee0cb8c0b00f61cac0a1873123fa346c37a82971b9e116c34585f10c0a372c8d48dd48e63372c0cb8c0b00f6016c5fd873101721d5c42d878f0e5634cc6c3920f041217e48cb4d3397f61cc40cb8c0b0e5601ec02d86f50df2361c6cc920f041202142fc8d4497f7065c5fd8c0b9a7246625fdcc0b17f6050c905872b00f6016c05c8d870eae216c3c7845b00b61bd41048d21a466465a605cbfb22a236625fdc1971b9d1cae0a18bfb0e56369a384d1671b0636e437b86a50d3a1c2437a86f90bf218446778c0b15be0814690821f0c8a089c6d88b53083a09ca690cd95052235e20cbc197088211142248ddf1a4611146e5470b841234820cbc197028634d469991670e16371a6a2d12305be092c8e84d35832e064437c8d3305320d2469a82eb1b7934d60a18daf1a46064437c829906920b6c03d805b08c2362c6ee820904fa05f48b080b922823672699cdcb032f051c352869d1a8a065c8b38dc70c22354a0cbcd45032e0f340a3819100b61bdc6999199241e163c2c58d53097e164469a4d339a8a35248fe8d329a9335140a386a50d3a355a6a2c1970dea48640a181971aba064437b8d452332163c25f8de49a8b0f340a1807b00b6351490580b90ea621ac39e8bfb1b0e08240394d4597f6351413e8d869a8b065c03d805b0dea02e46cc9175052648348bb4bfb828636aa0cbc1470dee1bd40cb91fd17f6459c6a29199241e366422e8dcd0c8a33d26a2c19723fa2fec8b38d33a31234ca5fdc19701aa064437c846117f646646f1917897f7117c230819723fa03541e68143028e064402d86f70d3a1bd437c86a71a8a0d2416d82eb05ea137c6a78d4904f63544662822917f535261e6807b00b602e43ab885b0fc61db46ac8dc51a92486a6a8cdb5098e35426a7cda31b3e353c1b9916d098e1dcc3f483b49a8b117c06a814300f6016c37a8d45228a065e0a386a50d3a065c6abc611241e354e37b86f519ea19cc6784d3380f6016c05c875310d61fd43efc3cd08d5065e06a83cd0286064402d86f50df211840cb80b302fa46646c98db5068a0d24104834b05b6091491a8da2848b035406486f50df2092412281b1049642ea0cbc1430fbe087c0cb91850502360a0cbc7df0322035437c819706920b6c1a2845f00f6016c05c875710b61e3c6a48d331b19352603d805b01721d5c42d87e30dea35fa3efc6f901aa065c22f80c9079a050c03d805b0dea354c12481b10376355c6a4827d1b1a35dc01e820f00e21cf443587df1afd352606a814300f6016c6c18db11af20dcc01e820500e21cf44358723002a03fc6a44d578dea035406486f9079a06441a2834b1aa60914125845f00b602e43ab885b0fc61e3c6ab912f224a17c4104876f1b19355e0c880d50df20d2416d80c91b0635e4102918e9aa71bd46ca8d8104fa08249188dea832f035406483cd028601ec02d86f50df2354c6cc82490376361c6d58d7b04fa082401e81969aa7117c06a814300f6016c37a8d45a41645f405c4143828e064437b86f51aae019c1448143088235148e4911f241e113c6a980f901ae19dc4d54d538dee37a46f08d7d0b15351622086f7088a110c83f858b1afa37620a1c1431aa645346a29198926b116c6ed477188c2116c6f441439aae0a24033814700f6064437b86f91b2e354c8a680f52332035c0408087126a372c69e8dcd02861dc26a9cdad1aae064414486f906920bd416d91651b2e47f437a8d53210d36b66e58d971aae0a248fe8067028e01ec02d86f70dea36b48c480b90eaa21b43f68d99241e467c6e68087227d36b66cb8dad1aad365e8a6908a9aa701ec02d8d97050602e43ab885b0eda47dc6a9519f86e6485a6acc3b500220dcc0928d58a337131c090519982fa374a845cdbb0186) (ReplayFast.packedGroup 6 0x12ae35b84aa909b413c82645e18d6a17822ecc6b50bb1176e35a85da9097218c42a480990c620223dbc8630f6d20c64318830908f21cc43847a590e61e923c0c8730f011ca642d8728907b216c41e476390b61d8a414c86b22691c8e43587228fd721ac42347d590d61faa3e9c7d50fa51f163ea87c48f531f543d447878faa1e1a413c829104d20564148814901720a44054805905220123c2c8290f09210642788409077213c41d4833909e20ca396c87f0e5920e643f88388f8f1f1c426481f8f8e207a3fdc7c70ff51f763e387dc9037212c40d480d90962032393c86d0e4d1f6643687d88f1721b43c5470590f61c1243ac8790e0921c6438870490df21bc382485990ee1c1242bc8750e091a6e42c869a90a3215c34d472d90a21a6a00ac72d00291ca639480148e4f1c9c00a47238e46005246bc05f210922ee080805d22bd21f6368910e903b021486947f3810a43523f6c0f7212907e603381f88cab1bd432a420180ce08020fec06703f907ee03381fa83ff019c0ff4249810a0922120c0850481090e0428242848f021412343238df20c8a29dc6f70a75196637a86588a7b1bdc29e453f8dee14fa29cc6f70a7104ae032812a8147020405146578dea195a32dc6f50cb5194e37a865280eb018c03a43258df20c92190c6f906411f8e041905a82cb020c0b241638106058a0b4c08302d1150637b854081e703cc84c47df80ce410a3d3c06b1a591e5e0358d2a8f2701ac694478f80d6347a3c6c06b1a391e260358d2e8ef719ac38947718ba200d23b6c0e123fe35323b2c84f0f4d1d6e0708d4c8eb310bc2d447578e3e41a23aac66f04e11d4e38f906a8e9716ac85247318b16163424a853e8e5719a413947098e1e0daa20ad14d02850d362b58b46848b1f1c3f941439b7601ac0a1419780d634920c8c18301ad05ae0dc81e6828f02148394143826e349a05cc063009e01d2059c759017102be22c80d680d7050c03581910df20a541a482eb22b501ae0a181910dee1bd437c80af010e01ac893816b0062105406a91b680d702bc0438197028e0294059814300d6064437b86f50df2357c6b2834d1ac60a441a2834904920d2c16d8033048a10521a6c19700d635946af8209015e35b40a380b5014a02cc0a1879700b61a9434e834d1b8e18448d78aaf1526465c8ab8733083a0f346b8434d82861bd414c921c815f050c0c886f70dea1be4057808302d600bc8c680af0322065c0a1806b0f2e0d346e3873122ba455c45d87090c8a093c6a047098dee1be4041819102d603ec8a4816d032e051c0528d470e1200ec8ff472590961d921a6c143224e0a648db40af832e051c05280b3028601ac0c8805b0dea1be46af8d65041202bc0429133052209241258345069206c48b140af841201ac6b781470286064437a86f9069a358c14c834905b602bc3c986870d06207422d85f10fce35c43b78d6c828f050c3929167028d1c963928142828f051c04381910dee1bd437c872b02d600c420a80d50e951cae0a38197028601ac02d86a50d3a357c6b68d65041209f43aa8dc70c22114c2fc877b11ae45820a3c143028e1c963a9914d0e55051e0a1872503221be414a834523fa051c3ab819f22911d5e0a1806b1ac609ec866414782861c940c886f9052a0d14033805b0dee1d6c041914902d603ec0d180d708821d5c05c807d00fe051a3abc14303221be414a834905b6016c3ab885b0eda047c0a181910df20a541a482eb00d647823adc1430e4a064437c829506920bac0358d668e4b050c354869d0e4a1d4c893872b23e648141ac82fa8ea703840a1806b21991c960a1872504f21d4c89391b68ea71be40a1819104f20d140358d5f04fa47646b247258e4a050c03587970ea619dc6e347538e4a110469181428e4b1c940a1874b05221d4c03e807f1b3d1d4e0358797032e050c392874b05220a643988dc700b602e43a9886b0e7a1c2432292231b191d2e89391b702851c960cb806b1aca35bc6af874b089a110c6b987251ae11d2e104806b1ade01fc0a1819100b61be405c91610eae0d346b1885b05321e3c8d88348832f050c03581910d521a7437c828b068a0d241ac91df05f5050e035819100b61bdc37a86f9032e35a48f18083224e05ac395802f006203ec3a58dcd082a372c06a844108be115c22e8143049246246e9807d02fe1d6c05c474b80d6478c6b486f70df2020c0c8816b01f6008c01781970e561e5c03f874b1b0e47f46cc8d1b0c8a483c14b87890ee205fc6e984611ab91dc602d877101711e262258dca8ee3016c3ab885b0eda485408f474b80fe01ac6b481911a9645240b681970e56473c6d58d4d0e7e21b43a5915d011a34f23adc05b0ea61d5c435885b0fea1db43ef8d5b233637a23aac6f500d6064402d845f22ea375c0188379222635ac6b28d6d1abe358c01f83c701c20824038873d10d61e3469047319b6236543228db88e5706448ae8d3a8e1336546a38d4d1b01065e03587970322016c37b86f50df2065c6b491e3241e020c0b591cf00621c2403e82830c8a373420a8dcb0882115c22e872b1b9e374c1e6817f10f91c260a182871b310d360358a88832f01ac0c886f70df20a340cb872b1ad2373c041816b00460d3403591e3239e016c220845f08c237346e98dcb06e61c22395c06b0322036c0718d4322ba)) (q (ReplayFast.packedGroup 6 0x5da90dc6d10ddd212e4258882a25344a42554ddb8d66376a90bc6d10a121c743774f5d9eae3b740b78f069e1b3c347ae816f1dc5485614781c103f5484e34786950995483e330920d8ce6211c44091d8a4171984113886f237a0c520e4c1c703921ac2904c6b103920c9a902c1b903f5480e2d3858ca3ff017c0d98722a3f703d41b182aca3ef113c1b985f9077947ce0808d90a3c701fc2268828a3c308547cd51df83160c7c0b151d98d861c5a8eac0f523a3061406b51cf81ea472e0c380d6a3930a1c13091c7837609028ccc185233147062df9070a37341bc36f51b5865e0d428d8c06509b9416e24a905aa35f157427cc4f9211d46a62df85dea3431acc8cfd055065e2e1a6d3cda707691a4e8f3852885d303dc0748eb285c30b8434982e8a3371914201519985160cfa8cbd1db08d546568fc808a9ab7036c01c8d5b232305b40464d21809234828c7c0850522035a8c6c6670ca91d861ed84a700de1d8408b518b821641928aac7270e7d364602e8d90829b03f40b7817b029a4554090518980ae00d28c3c6d70d614616155866f013609ca8bec27b036a0934117517b83120414095517983160c7c148833ea2ef0c7c3f942b58a96165c41188250ffe218425784ad078a1a4436e42af856a0304157516d8aea19dc38a473b8e7641528b3c51b21814596516833117b5458e2de85daa2c311fc27184aca2bf417c8eb515d8b32456e4138886a2af1c7438951518ab236fa8a6c5590969452624a853aa28b1a8c8765143896a1aac2f45141891e444289fc291068d44d61948318a2671184344512fa25212ba896c6ad0bd944a64028874a24f1c6c3895125861e1bba891c8870e31447e2b491138a8a1662887c553091e12da6e7c65f1b9d43563ff882f0bb21a54255452f8ae614ba869c6710e2d433624784baa197078416b50c385820b5a85fc30b05b142ee2aa80a12157056c0bb50998aaa1aec2e284110a724264329412982521b6426f50a5874212f284cc6710aca1c5284ac85910821922847c48d096d422e1d384bca10f0e9c2f6508584760c9a400c8010f7d41fe2e28652a0e715542088538a0d7155c82dc15b0a75413e1d090caa09b172401a452b8ad214aa821c4f11f9b1aec3708fcb8d761cee39d885c9deb1aec3704eed85220d126f5c5550ef537a62e485c7006937362a68dcc9bcf13c42558381087e118c2cf4de5891e14e26dec5471b79378e66d83509bc3218482a4ddf8cba1c4a6eec23b0ca9376e5c386dc9bb308ec1904dd78476374e16083209ba306ec1214dcf80fe01f46e24dcd80f601e419881709b9747d44098dc790c21b826e2c5bf0c9136fe38f8712863b0ae418e4dbd890214b26ddc291063e47526dcc05f0fce467489c9173001607c26dac07f089e20a26d9c081242536c62aa853e90a317ec41d88509ab703dc6ad4daf876e074c03840af830e03dc0574dad80ba131c43690b9024936ae2e586529b4f074c0374da39b423f441ed8fca9b430f1c1e88fcc9b3f3bd42fc8eec9b3b0a2c1ac8d709b37160424a85389b33062408281629b2f19bc21e4d958b961a1a6c9c5f30cf5363e08582c102c503c60788051211d363624a85510af614e26c5c1e705860b523a7c281036e1d3a69bc6651a6d36260b19147021a14e21fac04f07ea01d26c3c5b30e25360e0c9858c8ee3174c3b84d81810205da6bfc5610e2535f61b487129af7130c090436586ca1c4a6bcc4810a4d35de0d99211227a07ba6b9c2bf05a535c607c82b29ad701940c780d69abb00e41ec8d5c8dcf1b9c31d4d698cce19626b3c5c50bd1359614682b0832301940c84d5d9a5e01ba6adc5ab035d35662af87129aaf0b6c1a34d55868a0d1c6a9c2c7064d0ce619c80d69aa309ac32c86ad05a934e60c98d389a9f1a243438d4d8b9619626a5c4fb1a9312348884d4786de0ed26a2c7c70f29350e1bd83ac9a7b118468f4d3b84fa17d433d4d39853242aa69bc5c50cb134d689d81169a671d340464d259a4a0452697c73f23660232696c2db067d34ae2af84b68f2304843c881f4802b048485b801485fb03a417e4d29a37a21ba693c1211a4b1da43af4d23898e0492690c4a7022d347e14c86889a3b1c9400a4d1b85820c9a677c1b722b21e6c0f7823105b63036189833e98171d04038487381c20f844394bfb86de0eda56fc7d30e092abe33387129527179c1d64a898ebe045249ac31306960cfa43fd12d011521ee3a080728e9f022c3a7822e90f31c143e9835086fb156c0d7437b86fa0dec358487782fa20a2439c44908d51d6614c834685fb1d6423d42f985f21a8c17e42df80be0b7a0f9c05f03e521c603f92368e670184399486d889a4652435c07923f5218e30990be90b71be48614855888a487a427c0791a6d0f7e1f083de80e3016c038406d80b601b2037c05b00dd01ce02d80728bbb1ad42ee45df8d6a177a0a6c07b029907be02f81ee811f01e4047409380f2024a117c07d045d053e03d814e82a301ec0a843b980c20ee21dbc061076d022e03c808a880701fc20143b580c20ed21dec06107790eee03083ba83eb017c0fa41f180be07c2092c05d0249048602e812082470174091411f80ba047a200c07f0801023603c808c812301e404844af8d6e12ba256c6b7095908c603e8230880b01fc20246df8d661b7a371c6b30dc5) (ReplayFast.packedGroup 6 0xae40f586cb2492274c35a88390b7a19a44b9865712021bbc33886370a0a1444428899b08fe25fa41cc9d313ba0204042923d107220b447f9162907327744f285c10d96237c0f58839131b19cc2fd496d84a625b49248634930f3e047c986451f3925b630f80c7005607e4185892911be27740f58f9a8c3f25b4309830b11be277430e861f13da259c28e90a092db0c2c06380c512da1b3c1a480c70192021c04289ed11be3f7431189d31f6234dc4f286870c8a3f9a4b6c61304a60c2c48089ed11be188c92489d292bb1b3c480c71d0dd923fe0e6866f04e922be38e85150ddd21f635984f50a9a494a129c93f061621f438f8253115e146c3778973120218f406480c7018a1b3c47f868b069219cc7f348af86161c7c0d380c7018a02144b68987115e089c4ae496d86161c7c32080c9018a020c4b68521028a146c37789730b1e3d7c4c682270ae626524c6c08501063d424b7c66b075925b6185871f12da089c4b78987a0ba25ce06480c7010e021434f86cf11f525be04380831356154429f86a120b925b606380c5010a25761a48fb084a7094c4f649238ab61c7c557487d84a621f44f649118c5a17a247cc54b0d6e23e245ac5eb0d5a0b4a452c1d10bc121f60cf895d12220c2c38e88b5249a21f449188a4916b244418588b5242e229245ac95d12220c2c45a9217124703240628083130e161c49148b586161c7487088b492bb021c041856512ba155429e495d92220c2c4b6921712b925b690b898692bb15a44c649198a0a486a488c4bf0616032406380c51222161c1a489191fc5248e0a28f5e923315ac2b989a2922f00ac0fc4911897e1c74185924d116b22d437686ef0aaa021c040891107e20fac21b4911819202ec0438081005a006448883ad08f610da488c0c90176021c040866b246122d606480c5010e020c350858d0a81224635782d48c83140490d42539252493c18586411122067c488924d116a245c12991511345094e3598081010a020c2a4814505720cac7a88ec504a648ca48bc641033e22d415c832b0d66197448b85492469245e4488911249a06b44d149118c82067c45a891112fe0ae42a792549223224406480c7010e02140d689bf0cce491247ad05f0e2d23ce04380851a6e020401680190cce4972454c6ad03ce0b4a450c805095522460cf864111220c2c47988a1003200ac45481e705b122a692688a90a8a1acc15c8087010a34dc90588ae9143067c45048ad8ac610ea450c8f31142152c27882b906561acc0438085241622bc69b88ad0cc63782479c19f112d2246320832b0d66493c04280830a9a22444799227122621bc926880f123205148fa8917091a23d427f89111ea6089c49149118102021404184ff1d963d4c1278f550abe199c6be48f589c213d4888891091e722442a685910c820cac359830b11e6198c38288470f8a217c47a905509d625b44ae922512c705148e6495d810e020c24a91ad0a8123d67ae830b0c82224447a86b30a9a0cac479866310de417c38287c505721b0418b8145249a25748eb898692bb49342c880c9018a021c04284ff0b16429c38b86710cb523ee344865a91eb1acc2a6832b11e6198c38287c505721b040b688f5249a23e4921831691f30ae490548f58656198c4378087010625e411385bf1a521cb40a2847d1b6225ba479c6c10a9a164419586b3010e0214479884710be1b8427084f509d623e447a8d3712e625746a4898e91f30ae42a6920a91eb138491189951a92258a479c0870102021432e866111e634dc4bc855f074e10f2479c591019203140418973249a269c2c581450ad23d7a448c54d0c820cac359830b010e0214278889111e61b04370885f10ba211c82f865d0cc2198c4e790d30cad23ce278854d0d66020404192271242211c42f86e10dc63c3435f8621122e141c4884891810e021469b84f10a9a0cac35988911251239e423885f0dc5224682a885f2482211a320c30b249e239c92f88f3243e22442a7832d05721b0432088fb0e3e23ec2a7832d0d821acc2ad8ddf2472211c0a2885f1b1a1b8427388f48c831acc043808509e21b8442f88470cba23e442985bb0cb2240432086431f6923e6043808308fa12046d888f8a4bf0c2c0408083249a23e42af925f018e0314041814506923d5a92fc177112148e63599238a4bb10f421d8475075948e691c8704a4930204042866d2491496e3119070a4b30204041856102ed495e36a84da89f3156427c52558d66482a929cdc710ad3b66128824d1db148ae06480c5010e020c915858d0a793b36766824f1ed949462df85daa49f031c06283490285490e92188ae9bc3378442b524d810e020c2a9848f0a7d492e08e82e48bff17fc3584d61892a36c2694c08501060c6c6b08d28a493078413a4f5da43e3d7445a524785ca1ce436f52459a9e195a905c32b24153d7606280c706923d72921c1451355363604388f91b1a23ea920c9e50cc2241a7aec12f0102020c7ae523f8c46237a91ec9d30cbe279291dc7bd0f6948e63e291cc8e731ce44345237836e1c8a91ac145246734a418b5227810e02143308663244e248a918c47b087546b62b291aca45b15a4294522b810e020c24a853ea45300e403791f9109d489e69b8920a44b25bc27889a2a44725e427889bea43f0204041921ea44319c432b521f8ac6)))) (q (q (q (ReplayFast.packedGroup 6 0xf441e68f270b56169c7904f518baa3d4293ed10f0b1d3c9e79385b51e45381e0318e0724fa37f41df91111c060f2409d8e04a4fb018c93e527f8dba1cb442e527d8b4e16ac93dce050792380a15ac3bf019e02f4031859103aa0ad423d8e02a4f30f14739521b8b7e197c2ed52178b8617aa80ac6ab0d3e136a7f8c63b0c72170c2f64fef819a02f431d866d05613fa63718867104e1672307c1f105b6405215ac1d5077e033c05e82b50c1e0f4c23d8f248c1f07541df80cf017a3fa2305c60f0d3e182a15ac1d5077e033c05e82b51fd311ec78c42b583aa0efc0f683c722223c4c90b83d1077e0f1c8888f1300ce3c0c0f68a931df6081415a4fb39f660f941e88ff89f673fd41e990089ec73d8c1ee83c71ff13d8e7f483d31fdd3d667f983c71fd53d4601e8f629dbf0efc8884a93804e005c54948c99ed6486a15ac8e1056a23220ead10303aa3c240ea910300c6396c1f08ff524da0f8c7fb80651e72119423383bf03da032c01d80fd24f21cf439f87450ed246cc89d87af1fb63ecc76f8ff11ea205cc0b68f59022e05ec24f8121097e147a7f8c0651e72019c7c880bd00b2005c7e1915104fa0a9412580a308463fc403f882902f605cc7ac4fb380c6396c01d80cb00ca0094046884f02da05bc1258f5922ee3d447d9824f1f8549e60318e5b1ff2019c7c892111ee6179c31d52758bce09a40f341d583aa490c09d83e1019e032c2c6926a83ab490c1ec83e12206119c1df8027002e49dc0ea83ad24e949de06784ff24d6443c85941d583aa0f641f092758276406a0eac3e307c2075409d902e83ab175425f85e7027607528c8c4310e253d8e0d9820524221cfc3c581d69b37222c41441d580ce019400b8f471f4a3c6c7be803b01fa06cc10292110e7a1cfc3b491b30f1604840ea817b2022092c7b1835b1b36426c8c88ef0a4e71aec38a52718822194a921c1ed2486138427a84ef09d226744c0925d8abe423a921d10300c648f609d8e7ea46b14d42c5521f8cde028421f510383da0f241e583c113d21b8c42f885d0ffe417c881897b0a9612ac3488718a207157c88181ed07920f041e683bf243e13fc90b80cf0196018c73b84bb091e161a90fc3bf00c639d490bc3a70c75440e1e583cd00c6440c73251f389fe1632881c3cb079a018c1e4813b1d2d43e62b084baa1b30dcc200500d82f647ca74cc0cb004641dc0b248a580c601e403f8df1084639720f6d23d24c607b445286e91d32145406680bd00ce40347c888dd05664542806c3bf019a02f40338063004e005c1e683c11c6639641d688dd0bce0acc90f4f3da4da396a74cd2630a3a25926d7c0631cb60f2c73249d98a9616624afc013000a36ba452c1ed24c6033c06680cb061e48d41a385090b1a3f8a0f6c30d24c6145438e9263247a07b437686cf24ba3a644528ff700ce40347cc48a58a3a257a446c663114907b6931851d03da498c270923d004e005c446926f075a18ac284897b138227644cb854b08fe440c86c9160911b07b493184e112b62554284854b21f2255a0f6d24324c6147491e8027002e07b431583ad24da25920f6d263248600ec93880650a12147491e80e300b249cc7fb8f3d079a03f4446806f12ae257c39e83b10e4607b490b890ea4e7033c065858ca4e3498c28480cf0196019c2c68f98a487498c06780cb00c61424921526fa4de0f341ec8f10a4df018c70083c11bfd49b61e683d91fd140362fb900c860f1b4c18389009d33018c74c903107c63a0274cc3cd07963a62935c0631d2a0f34816526988fe12aa933c30d24cb1c7437786a321cd498e0328063061e04fa90bc6d30606485a930c06700c60f241f08e38a4bf497c27184ef12ad497e4ad84e5131140de3d682a4a02b032c81485f9202a1d6481b524f819e032c032858d249e162a92ec0cf01961b442c648d58bf2080c46a52558fb20e226cac60d1b2a183a91ec30f247a49548038ff700ca3cf426284dd132d495606780cb00ca16342c586d1249f125426d52438b1a398a807cff70bf2403a91ed23d0dd2033c065851d0a12163406780bd08f6400a91ec30f246a032c06785090b1a033491c83471fc548e68a28900a46b0334065806700ca0be436982fb12020b1c1a25233a1ea489e1a792258fa62222911c0cd017a0aca90fce2d0406393290dc06700c638cc7c2820f1ec93dae10482051ed544b689682d2a42f019c03282bf05f546b62e1860ca2a3018c72d82091f85444606780bd08f5429e13e82de8e671ccc0f84fb5858e0c8a7afc36f07860ed27aac28503e1302e2348c0b0ff1007e00f8027005a00cc82584b88fb71f6c3f7465b8b96196a7a9c0c301821a2a7a8c0f506be06bc2d3813e9e1b03fc0b7814e8a6714cc8324ecb838a07e26f0c52502a1366e0748173014507d614081f48f8f14840b68313028a451c71347a38aaa10246cd40e781ce01d2117c22f0f461f1c33d4ddf9bc61b8a6c6c06703f600ac06b4d4d8df21c4a6a4c6d90d6134a61c289cf8b7e17624dfc3012201269e0c2918e89471a5425185de9347104421e49118b8624424cac2c505ad25fe2a285690a4d25b633780a104e524a61c983a50069097e331832f03a20a7c12f48ff8a1e443a41cc087010a353230fc61f127e094c185883912d921467198f8f078e3e4241cc71d010e021449488df13ba) (ReplayFast.packedGroup 6 0x1647d29011204a09f43ad835b0e7a1cfc8d98d5b1a4e40b2709cef307ca3bc26d1c8ef01fa038401d83bf1c0e223c3ad873f236644ec47e8da31dde0f847784e078852381a6d1c025011a023c0b78eff0496093c7bc8f4d22ee3da2693c17f23c523f6549849f023123be070803b00c61e4c1df806700ca005c0128f331e8e08241f083e51e8a01b47a4873f23660bf4760808f0496095474c8f2e85fb033c17e442f82ea10bc09d8d26885f37d406680250276368c76f85b10b5612f48d88e13085e19ac33786670486265c72888fd11de0e14272901a9ca325ec2728fa31de1384e1df8e07819e02f423d80630f2616a26fac36324450f766fa83d907ba40aa6fad01907c64072693cd2707c20f6c80c4d27a0360f64814437d819602f42b1837c913f12242158f7a882b019c8a88f9082eb018c15a8e5b082a05d2218c267014510b603e81b70e4d05d6031923d00c60efc06580bd09c205d424f84ef094e13cc738842d0862156c0d78311138d10c64b780630f261c4c1b3909b0b5a1c6c8d8899c885b0efc0ba849f00c6129c738896f09e613bc2b184e100c61e4c389842d0aca46c40d0925e885b018c74085ad24c6271a0bac0630196008c7018d271bea05d4712817302c905d603180651c26380c6938df509c203f43c980cf017a005c0bd81210ed61dd40ba80a30cde227c216843112d6260c25e8145084639ec6f087131d0216b485144318cde019426e871306ce16b484d442d80c610b42188e7d07aa39c244fc8a324ba227a0bac06300ca384c07e817b02421dac89d87751a4e37d40b68117029e012473884231cf61494740843300c61e4c06780cb02ea1c4c2d6858a9a4f018c0328e1301fa381c712817b1a4e3c12703c04100c6019470980fd019a032c011816520ca05b408b875f0ec61da43a681211cce029418f808b1c8e092c12791fb1ca1380e2708065221e25ac26e85650af607b46c3c97109ea260220ac06300ca384c1df84bf082a361c73e8e031cfe130c1ea8e811ce216b47034f05808205bc08b4e078ab6018c3c980cf01961c4c93e896e9c07018c09d8e5a9b0f105403180651c2616ac2da8e81098639fa2d9c6ab097510560318e5b00ca384c91e84c309d213b40f689c6856b033c20a80bd077e11ec6c382b50b65105620a813b056a361c20a80631cb639641e085b51cbd1e3603386d50c191ba61e592788b67018c9378e02856b105437482b50f1a16cc2d78f1c8f1b033c15a80bd077e11ea15ac78d07b20ad478c46e98f1a0f7415a8415077e3c1478f86e91c0d3c163c683d91b0e10541df8ef71eb13bfe12a808e9def16d4888478d856a361c78842b5879a0f1c15a8d87082a0efc06780bd1dee1e347ac847b098e140c4cb478d856a0efc20a8d87078e0f341e98ef700ce3bfc78b8f130dd2156c281878d119a3c12789d1111e253bde0328ef68f1b018c3c68f099fde0d961b292229d33179c0f34d879b0e04ec20a4dfd844e41126c3cdfd077e3a640318197082a44442148d869bfb3c2c7848063079a37f274ccf151d323c2278ac0631bf93a6603181970e220efc20a84b30e1e155474c841f084e0ad42b28065079a0f4c79d8ffd1eb64014263852515260b4c4c18e018d5e1a8c26f4415882a156c7004e058d7e1b82700c3bf22223c8220acf2100ca38040358edf082a0f1c1e88e051efa3d0a702c2b5082a131c2b28f14882b0ad42b291b100ce019420a8fa51c0a3cca20ace011dbe01ac03284151e8e0f6c7be8f40882b0ad420a856523623c6c7028fd09f47093c7de4f1b9c02082415a856523623e8c78d4fb581c2082413e88291b221cf4001806c919b131c10488cc9f47130c4664e01856a159403280631c0239fc70c84c71e2b46c44cb4e01856a15948d8806500c638047098e058986265a700c565236213044cb4dff898e265a20ac3bf019e033405e8063082a3c8478a8e011c0a0f0c6ff8d71085236fc23d4f159e4210541df80cd1f460f1c1e88f15222235c42148dbe9f473c840668f0906c635c2790cfa31e423c6c1f08f189e430f441e68f209f47018c93d8e009efb10a42d44efb9df63df41e883cd20013df67fa83e11fe53d460318f2b10c63d441e48e909ef73dec80d83e520393dee1ed83dd205d3cae1e88f2a9ea3018c4318e969e570f341e990349e4b033405e8f249e5306dc16f4f278502469a792d09705613c8e2148f1d80d61c4a780cfcb23d53bee0318e5b1cc20f2472f4ef982b63ed24b7c027002e25ba703c66b0c751dee01380170ef60eb24dbd2811efd223e0338fa524c23e8a245cf7d07c23dea244c48907c20f8c8174489a0520f9481542b5856a381c0318e011df63c641f18f1f1e120f8478d86e90916271c44783d901c649bc0338f0100b23be493b83a7131212244db4ef980c638041f18f1f24de019c78083bf15264a0477c448b9c0e018c7008efb1e320f8c78f83e11e36038c93780671e020efc01380170a1e2a4c1d68f511df1122635f86dd10be217441788072426132c2ee8489091600f40d9915524213bee7038f1d0b563b7a703c3bf019e02f470383cd07a60f4477d8f291e4a3cac2d2847a9df7381c1e682b5077e3c9c8888efb1e453c0e10488ce9df70efc1e383d1079a3c4c79080cf01963c0c77d91f315253c0e0338f03250308144674f279c0e)) (q (ReplayFast.packedGroup 6 0x15940ea8fe90299075603284dd019e032c17e414d80ce3ea454989b680b305d401383cd07a20f1c80f80671f523d441e983bf019e032c02c84c7099240cc36e858710ce443c4138a931efe08142ce88ce80b30ad4013817507a60f3401d83d101fa26243718867104e16742cf81d70a96153469a876a804f05d402c84c5004e07544c484f502990bf6887858a829b09b408b402782ea01641e183c900c60bf47398f51098a045c1df814d085e265c03380631c7a033c0668027002e13e454983ad1c5e18ac84686891ca62354749442f8ab6018c3cb8065133a137427c85ad0ef505360ba805907860f2403182fd1ce6156c15a83cf098a01942798e03029a13742b28f00829b032c05e80630046005c4b58983034212dc45181650f8e389c0a68df70846028c743852520da16b474742fd80b205d41e784c5022e0bf42d581ad034246c44a388a306620c3c4ce842786a210563e6836590c247aa17ec1d5131213d4136c30f1339075603284dd24ba15940f68d8709de13cc4e34059822e05d415a806305fa3a341e084451cea122c20a826d03aa03f403180590e5e01e403f8df908463a22136c063019a039421941d5877e018c0ba82fd1d1a0f0473a83650ab6033c065817f24d609b40ea441580c6045c20a80cd019610ba1b2c0cb00c6045c7358415019a355c08b817505fa018c74683c11cea0ad407e8445082a0d9406580bd035e109c24580590e5e05fc92183011235122e03380631c7e033413e8433a11a39521b2c0630f4e037c0728df91caa0df42198364884f01e403d8df902e638a220ac06306b639aa17ec117061602f415a8175082a018c07e80cd019606bc0b682fd1bf2010421384bf09161dac8d98093011a092c06e82ad1ca9122e03180cd0196048c217cd571cd5109e0318175019602f415a8415035e033c17e8df902da109c2c68e94884f0ad402080fd02ea34940eb441f904e1f4217ec0630f4e0efc17e441581fa032c03180230b2216ac8d88e9502fe114426381d70ee6068440f88a30af214840b28e2902de14946fc841d1d1109b64b7910f211e163a0eac17500c61e9c38985ad236237fc74a411782ea0ad40328063002e00940ea8e0d01fa10bc72f83c1088a36bc72c826d02fe131c2138e4d022e01040238df124ea38b208bc48b00c607541df82b500ca383407e842f1df6397c0ba844507823964136817f098e109c72684150ed644ec8d98daf00ce38cc0cb80cd017a016408b896f152638b40d9872706e6397420f84231afa37c406f9207011d045e03180651c1a03f406580bd093e045c0b6850f035e0d7c72b448b83aa018c0ba842f1cbe0f044528e58884f018c0328e0d00ce38cc13e80e5114a3642136c1d500c605d42178e5f079609b477d441583aa018c0ba842f1cbe0f2c77d82b500ca383407e81d704db398c2d3910303da3c044e341d583aa038406d8175079a018c0cb83bf04da3f1417e8ed684db075406d8175078e0f441df80cf017a09b423d8415085616d47f644158b6a3b8a136c175079a3d640ea80db1dc2018c0cb80cd017a0acc158836904da46420eac17507a60f3415a8063032e0efc0338017004a075420a8efb1eb23e5480292110eb63dd47e28a930bce12cc0f3826b0dce1c4a20ac2b503aa05d41e383d100c6065c1df80cf019a02f403384151fda3e3c908875b1ee23f041588d7104d611ec2d78dbe882b0ad401d81d500da018c0cb83bf019e02f42148415091623242f384270e2642f423d448b8852033c06680bd1ae211ec2138dbe882b3ecc1df8ef683ab05d41e983cd056a00ec066806700ca0164012873d0e7e1f548d981d51ec63e6c79f900501fa105c2158fff1dca112c1b98403011e10b431e824b04863ee20eac73d0ed21cfc0ba83cd056a01940ea842f1df63cec07e8fdf091610542d381d72005105615a8175079a46cc01d80cb0046108420f84231dc202340b6816f21363d6c1b0841489170ad40ba83cd00ca3cec07e80671f2a1cfc89d873d00760efc7fe807f06e647fc47e8f74885f0efc06780bd06ee0f960318065027d075e0bf84c7024107560ba83cd078e0f447f68feb0b6a05d41e383cd1dbe3faa0bac3bf019e02f40ba81d707ca0754936842e83ab0f940ba81d7077e033c05e81d51ff20f8c217c3771fe510566a6816283ab0f9415a806503ae3ce407e817500ce3e4401d83bf1dee3fcc07181d50e7a1d7c90888fd1ee507560eb817500ca3ce41df83e51dee3fcc07181d50b4e3fdc0bf84471fb610542178fc2882b019c7c88059041209f46cd41d582ea075c1df82b500ca3ce41f28ef71fe6038c0338f9100b207547fb817f088e122c7e1841504fa1d6c6cd873c8917075c7ed842f819a02f41af82b283ab075c1df83e51dee3fcc30984e10aca07b40ea89c7085e3f0c7ed835f12960d5466d86e2885f05d40eb83bf07ca3bdc7f9856503aa019c7818f9087cb01940eb8063027d075e0ba83bf1bea10bc09d81d71fa20f847038fce83af04ec1df842f056a05d401d80630f26009c00b88ef01fa0f9444f82fd111e082413e875b0e7a1cfc8ac913b0f1623f424581b303e217c469383ad0baa075a693c3a70c6d0f9647780e10196019c02c8da30912384c20b8e5107ca3e9c813827d0eb61cf439f91b320260d6c6ad8d272061394607080cb00ce) (ReplayFast.packedGroup 6 0x9d27e0c6d50d613d3632f8f4c9f7b1e1487e4fb38a2612da7d4cdf10b263e9e1a8922521e93e962b48883220d3e8e14f907a9e6719cc799913723b1327e5cd85451739296652c85450a92296a52ccc9f0a9a296276bced709a93e8632f91b9139d3dfe0e6925a9a4b198c4234835870a20d44e748a1870a349441ac8a1106929b62a78a6c9efb158c8844f7b8a8e152c6704a6d8a8e152c5364f7983f218327bac6f920ed3dce41887cc9ee3015c1d64f6989023d127b1c1d120e13d6635d832f24a53d5619788749ea313c45df4f4d8cc22ca27a5c83122c53d262b587149c33152c510480b8bde17ac1d5904c900b209c40588050d8a38627a3c56b2355386623f856b1c313d1635b91289e8713cc82a4f418c423492790c6bd1e4123f62ab88fc9e7f139c2788cc89e67170433986469e5f0a6c13843538f0e1f4c1988327028205c41a98089053609ca795d06f0dc53c8e24e81610a753c8630a86de99ab34042718cd49e3f141c26a4f1d8daa182278dc4e714cd3c66190818b02c93c5e2df865f1e2b42c42ed4f138d9e1842788c6d50c213c2667084eb198929460a28a509e0b15cc2934f038d8a15cc8d54eff81a60d1a77dc56b19853bde35d8dc69de713d42768cca92d3009c4b44ef1938215ac4cb4d5d8d7e3572777c02f0062092406a8dc89d1f03440698e8e9dc70a440c583449dbf13c46f386e29db311dc06b4ed78d5618226e2c65f1b893b361c0846312e13b0636387169bcf158c42f88670ffe209c6f34e998daa1352728c5c10d7a214c7284e978f8636f2749c80510693a3e12480331b910d961b288829d13126401a4e8789e213cc6444e6b8d561a7c26a4e55873a2442729c0f708f5394642f86de9c7b18ac2e18e2f8d9e1822714c6731a09389e3398cba98db13ac27a8c6c9c0712044bf86bb1c05386625584cb0782165a70bc035059e122624c86b087bf12241ef4e13a0be43d2708c0e52325381e32f8c549c07437c36f4dff855609da325c5c10ce6192a6fcc56b09c6475c8ad89d89bef0e148634df588ee0e7c21f4df19bc641526f0c3ab03c617b26d7c84710be47aa6d6c2870565369e30e8f00913b009c44e4da3804e25526d0c6b51ac5366e0e0828f049131f627784f109c631f26c9c181035d361e32f8a809aef197c67f4d75a39a35be88d87169adb197c65a4d638cbe16fc84a4d5f8d76494a6aec4eb24a5302e0718c0a8e771b1c39d4d5b8cce426208cc0490231355e76c8ecc9a6b05fc6d64d2988a6364a44fc0f5113d133635f84cc8edb118c3b6448b8cd2122a021c0431dfd10b602f842c8dd30f4c3744d2782fa3782692c65f1a51268e2aa89a299b7037c0464c1d85164752549c187240526de07c82b08a5f121c297452b8a8a14aa4c4c0df1ab921b6030886c90d700e4435491b8aae246a2dac4430b69161e0c68586856b063415a41d589f207524b8c563243d23ce2ad88f292df197c8d448af862222ba3acc1930eb123862a59160909f155c82d46a581b6213a34ec07b00fe35bc6b6807d1ac647f46af91751aea1a9434e88e092bf1bdc37c91470316050a4a5c0cd00ca019c8db81428c83199483f4533831a14ca073c71b0c81013602680e6928f17e4399491b82b614f247ec15b0a761abc19348ef88c20a4c06b48e18bf218444ed48d5837207e2467c6c50e29233628384dc919318640e8866322c5229614481fe8233129c08c48a3983a00040068da6913f0d8c0d7488f837207f2431c6ad0c19207e2e286650bd52076070873285f71abc17d47c785820c8a1dcc36f07711e5e22f82930c9e1a12399c95f0e6507d60db81f48f1f4594194832d14791e2e194832d147d1336273847f09991dee2ac84b68edb0f341ee46e78dae170c30444898912218a341c32704c2216a1efc4891d220f7c74b44899e5612222d4c0390b5114ce08685328d0306ec0f3460f891e14ea2dcc5cf006916d61b884008b630c9c1a445af838220722d4c0db232a01b22cec10d0a6e41922c3c45d2469132633385d1081e194a0c7c18f068d12ce34080d50d05122e11d827088530154051417582ea25c4275896a82eb13c42738988822f17e47aa4027819e02f403283bf02ea009c08b848b07a20f347a5847b022e009c0ba848b07a201941e68f4b078e3d0c21480630f1e16a2245c06500c61e3c70c83c90786385c70884170852385476f855b091646c470d84c10966449c4ce44b380ca018c70c80cb004613cc70189830a4a06840b28e0889170194031878f0b4110ce2af84ba885f04843b5913b02310df62a38481095501662a3848100b10bf638a90610dc1009e01381178276045a15ac53502c909b626f851e829b0b6c8bc406b86b20d1a02cc7ff0955009e15a80fd022e05d41df8067004e0f4401d83c7079a01640358f511f52407c0d68df51faa03843ad820904fa1cf439f9159227623f47bf8d770366183a035c14d00b216ac8d885b10b72009c0ba83c707a201ac0338fa120463c944668da0829b01642d885b91e46009a02cc175022e01640a68565098e46c4136414d82ea01641df802707a20ad41e6803b00d603f408b80cb017a019c0f68edf1ea23ea40a681af06fa05b4784876d1fa905360338fa906c63f5410488e080b30efc06780bd08f6009c0ba83d3079a0f1c1e883bf00ca3d4480f805909ba))) (q (q (ReplayFast.packedGroup 6 0x2ae687782a11a152a262df865f15112a3e79585da951b152c565482da3ae3bdc44145df89d613c459b459382b6213c2c1913e8a53123c63b42a18a520a842c990e7151914a616a830b0bbe0b5c42d8141105a20c42b48545039a15844df90eb0a522a3c3118f008a531aec2948ad5188a2ebc55bc32f23b12a5e32f92808a53198c2df8529152d20b62ef82d710b6056c0e689bf21d620b45aa8c4f17723c241978df0952f41c43118ab6906313ac6e5482da1d620b435f86c1175120b62df865f20e24044311925f1585177e16a830b157215a487782d70bbe31a45b68af5065e0a7c91989bf17a9177e2a290ef177a216c0ad8141039a1ad42df85df0bb63c5c416880f1669177e2df85690a8a2ef42b086b521d62a5c56085290c4a312461791f5213e204c1c088310bbd14a635a832f1eaa215c40a88310a5225bc23e8fe895730b5c42d815b039a43bc5768cf716b2314c5de8ae5053e4414418925112de0e0455c4b35a3ea43ac624832f169d2bb6629832f16b12a5e8759111152e204c3128831166a177c1c0909e95832b049308ad895732b94312909f19052a36278923520862ae45aa8c4f0cc60cbc911862315192ae627886bb0cbe4a2432f92352086188c5488a8d8a9613c491a90430d663d6455c4593a1ce48d494182a10d761acc2c98ca318762d0482d8569065e46aa2c9d23525060a844df85bf0d762bb46318a8d193e164c7804c9f8d761acc8e081d123e62ad2631c6bb0c462ad4546832f168a15145654b458d761acc81a8b4495db1aec6318b450ad2327c57690511bb5327e39d8afc98c71c0c2a28c9f1be230ca576c62315d92d16359928495db1acc5658ab5153215148cf4a898c463d8a4e4c723151126c61a38299052a182a33cd0e718c50a8615090ef23f6344a15dc6710c150a868fe90ef136234242df8b61177a2d1435a8c5b065e2bb48b08ce522b6211c4409103054226fc5e342a1865e211c44087b513921b1c87a8ec120ea45b483d8f030aee19e415d82bd053e0a848538d9105c12bb687789b116c2316c19782c1177a056c193821f15da074414f925b069d26c616090e7136133ce2b48e12936343bc5de89bf13612ef6331865f16d926c61608b4521de48b44d88b59161233cc94549b1a1de2d14916854b05821ad44d88b8b17aa2ef47aa8815234e33ce0a092269363152c35a906f245a152c35a816d19e61f1c6e98141043e1b1c635832f108e1c1442c8d632356430c94588810f5220cc03f85710ade07344d88ec104ba09644b7867901ba01148d24cf3a45a152c16086b52186073442d814102a60d1c14c82952516314c197920f1e2e33cc309860aa517152c2b491a723ce43d25a2d1fd21de32bc5a28c3f065e4a0c35a922d194e15142b48847110243d44df8ba6a513308c940506f98d20cbc83d829f15e93dfe0e8906f0dc52a3616b8f7f15194a1e3ee8388a50b2ce4619832f20f60a7c56552838cc6197c5a052818dba41be83792509d2720bc611925090373a4c4b740b38166206c2bc527d8d8a121c2b986930e3149ee3f78400a2bb457438c5279859e409293bc5050de1413682686610cbe2d9293ac5690ad6331a64fc54b193d0d362b4834ca413145425b4c9d8df248248124c778aae056c835853f193a31da937c54b0a8a3292935c54b0a8a3282931c29f158917ee0f585faa4c347d440a8f54a4bf0e6c84f525b8f961e9412c5243989a0cbc5a84ed988e23b6241ac4ef106948f614b8ecaa46b056c9135231818616327aac6611ea948b60ad82c1244f216c16b5063a0c61b82911c6b70a96239a6e5c6bf1b95487e24b9078a427439c62b5211892e0dfa903d05f21a5480e24b86b0a3ff3f2c37151fba3f647f616090e6a3f743bc390908c86af0cbc6e38ae90f9a0d5a8f9c32f1b5d410e2b49042a1430c0c88043118a3a0c44850513f864e44fc19151d9853e48ca8eac1b90c191eae42387aaa373219441d85faa36f118c2b28596a35306d4394879f0459461e2e19186a34f12049165195997a19845a151918d821af45d051758daa162c2308610a2cb2f1c2778b96a2c3152c2a38ce4a2ab455461a515b99ca1204657515589ea309a84acb9d09e62e4a667c54b0a8e312a64ec0c5212931f622c8409086931de22e858c98df020404380bb019248c2636c083004244da274cc6f18fa31b42744c75a2120c82637cc6f18ee31d264ac545194d31be64a8caf09da31ba63bc4e709e631da645c0830056409263acc8b09ca333a274cc9d09d231d28a8c6b324a544de1918325010a4422894c083010a0c92888cb5923ea2d3a884c2cd059e00d26c0c0831b012e0636086bf1701441e1438242a20719cc8ec50fd99ea19845ab50df9a3219845b750d78c561bc2858c661160d427e2b085130979426e9138716919f15cc46750998cc22d7a84ac0d10326435a72ac66b1ca942363358f74a0ff05042964f05890e3c12830c51d213d0fee8d183faa0b7152c2a28ca2a09b343c3318b6aa06b15a48d550338a9a15145394efb8ad23bea818c56921e940be67685451a01409e2b98569199d409619383230522090a811c4ff09a940765df8545176d404631084f51f9e176a801ca410a8a290a7ffc57319913fde35683209fdf16243704fed89da33227f4c38109753f561c08fa09f9f41bc36e4fc3846e) (ReplayFast.packedGroup 6 0x1bdc8714fb580ae3572622c4e71f6a3bd2034c06906ca311240ec27d1039455611e82330541452e0c0808301ee45a23cec18102c502461b9844b00c201fc0bd875d240209143ce91b3080208b40a28090a223039423548bf830a452a137c085010209bc45f510d82fe130c6a4510588a23d7a864c445098a3d7a853c085051e035a84fc44b06e60ed2082c10505691d8601d8760a12b0d843894d2382fe348a847c36f0786129c1c450878b8a1952307c5530c1d41d62e58ddca0df1f9485b8120a0c748946764fe79fce17e47ed503587fe194a817c02712ad40860a291f49f6715847d9501d88fe132a808c3c72041260e4e0856b0ad2260a806c56b12ad3fbe2a584f11fdd3f5e0338f91098e3e627e4c2b70e593f1e15c82e29f6b217c7d6c7ff24d13eae33883429bc3377411d8ff69bbb19a46ee49c7897e05d44c084e3138d1406368850082b3155c0ac4bb981422ee2323c65f0c8d29b62b0920894b329b452c4d518cde37824e7c65f139d33be33590868087037402149a38cce268a2e4c66d0b911cbe02e872e84c309846a84439850233ba21bc4390e2210da7cfc3d9007e01ba7b5c07b2019349635a8d249ed30b2c87642ab85560aa406b45018a021baa7b3c12b058a0b527b1c0f723853d66287877a9bc7378c36f4f55851a473a6ffc54d0b31025e04b8dfe9e570204043843c9917020c043853e85930b246454d558d421a8c0874c6d8106021406280c71aaa31b278bd109006a055c24c8126974f151c7b44b8d971a2e9a784c1851dd917262e481db0bd53bde01a8157226d049e093810e8db31b649014ef383ca332a74ac7c7030a44fa4adcda3004e13c44ad4259844e0962728c399092212ea244c6d5091139360418085064d355e6ab8fad1da609547b34d5d810e3572709c1930645372e0ab81769b2f11642c64d6f8a96167a0acc15902ed336e0228cda9ac706ec1234d5f9d2a3eac1048fd69abb0de401a4d4981fa04825c6d09509ea2e32668cd4919a1327e1978c9e9a93322c90f4d119cc23f1c1048f968a5302fc29445238f7a214c29183169a130a643454cf3898e4032473c6b311cd33b6194835099cb0ca48e64cd1857e35225cbc32b23992e4e2068434971b2e345c984f1172d332e16582d499831b5c16486b097ab2f547168f6b1ec9327e14f8256821304243584c9d83d618748f644d187960f8c72d44cf899e13440df4c8b8db21222165c2c3058a00d2164c2c90595318e3598e5097ab318c5ea42cb859600d2643c29703f5320e35d906285fb1aec17e48c580be3ed210dc05f00b6086c462431986521c6488d831898ef265416b82c3006931a623f8cc098c7083c1018e3298a70ca46f84c499cca31167e482091f3506560bb819520c90ce62b28338987f078413b48ad814222b261dc3291ade0c625d3d165174d30ae6158c2f187e13bc62d4c2ba2aa13cc2788c2a97ab3e147b58e4c9147018445148838f6e220a5e7cbdf0ae62f725dec561027612da1b2c3651f0a08347264bb98ac6365a5d7cac5191e18746494b6d857207ac8644b6783d63e7a5a8c10709b50d9610582151c650ce61b29272866f0cdc19c455d8aba36fa5a2c097055609ca59bc28705612bd635d8ae58d6a3e842528dae9583188c54a4649843e19222d4c2550b5119261ff86489573030405f83468c8f16fc323481b8c42188c562471583420a82349c623157d1a362bd884e8b7315742dc467990360df22dcc1411b7a0ffc0b984368a2f1b3c28b41a586760cf40d245178e36145c886457d8d8a15cc24386930e2914a6061858e834b322c150815b204a069401280d7081215f448d447388f211cc06b42a1854214a48fd8cfe8b270cbc7d14529854247ec29485930b7233a48778d1105820b5c42d8141106243ac66845b98ac2123c0ad85b90a7d164e8fd90ef054214a46888cb3245a410c67445298582439c16085290cf243ac15091fb0b2649aa33cc67921d614a233cc5290cf20a848fd8593158219844df868d15722cda560cb3d20862d4255cc6c10d66494c2788b448b271be40ad84950b26409419386d9039114a64df85288d1b2bd4921832f20862cf2294c679054247ec5b385290d1a1c0c80e8545189a2ae4661468d96ce14a433c82a123f60b5c42d814115821a343308b4b24fa2d42346cae519861a345d64b678cf20a848fd8b6716da1c0c2a58c371be22e7a5b6d1fb054219e45b68661167a410c91a8b5096db47ec150867916ce1acc91a8b370d821b84929885d19e6490a5b3cf3f16bb13ac64b4b37973e410c5db4af5986e410c6264ae58d663572560d2431062310c1978b4a8cf30a8487791fb05820b5c42d815b205e33b40a08b670cc219e4197868d137e2f3a346c5690d8e43d444091ab10221a3483342a185820a8255cc4eb1be116e62b084bb084605da1abc6d50d6217342dc42a185422ae435d8ae515ea2d74909856106ae138484784bd1de60e6c6434529891e056c560852895cb439c1508af516ba198c6558ab90d6a315c1978b3709ce332c16a8ae515d23dec3118dae966f2d7462b832f1956357c91a8f7a966b056c1914af58b7e197c55c86bb05420b5c0e6907115db188c5754ae58df2056c24a85930646409419382ef03912b562b98fca95971b045444ac3872a12ea560c85b064632742c982ef05a5)) (q (ReplayFast.packedGroup 6 0x140606480c7010e021404186130a0214f42a087110d421aac6a786088a03050c28086f70192031404380831171140604380830c26154429f86a10d561abc304860d07fb234c06480c7010e02143098d4f0e1a1bb44f641f58286032406280870106184c0fa83c5249a0ff42c685510a7e1a84355860911e64a321fec087010635821e2c6130a0227b2176c47507f907d60a18087010a020c30981f51c3e39247058e4b0a4a0f120fac5170c26050c1e280c7018a021c0148085010607d474582ed136216c409590e10d5e1a8c26a85690a06272a176c08705da39721e2c0c7018a021c014808501060f144d885b102564384357854113690f1606480c7115107d60d383730896050c2f880c500521de43f884010fde467489883bd076e12fc1e2812b05b60bd40fa8e368fe30dcc22585f1018a00a4041861311b204ac3f887950fd20edc1e28e230a4a39da46cc373089617c406380c5010a00ac04184bf0daa0ef43f391390fe216c43568f788ef3069c1b9844b028617c406380c500520214041877911b20efc1db87e722721fc42d8812b0d5e1a8c78f48d9828617c40d380c7018a00b40148019010a020c1d688d90fce44e43f885b102561abc351902291b30dcc22585f10192031c06280290c260ef425f812b11531b5c17a8d948fe30b6c17a81f51c3a1494720477986e6112c062802d0052006420087ef233a44c41de83b7097e0efc1e7812b075a0b6c17a924d03ea38fc28a89b48a2f069c0438081010638246f78e1b1c2a1494228817d06e610043f887791e1a37ea0a1c1a713da22a428b8142917315543984501819203142c585010b1d050e2f88087010639a471081431c1e04047364517810a020c1928f5c8287021c04086cf005a006430981430e36145c86886eb075a169421b4143810e03240a180c501062732080c17b0202131c837886c91531b3c06480c70176021c0408019010a00ac309830706061bb43868d4f056638bc13988a88f271c34139470b810a020c68d461790da1c2c6934311820234d47254309920e2794113893e834f184c18483111cb6069c38888390c2e279a0d3c7931172322c4da80831c4a0324062899f0b1e1b5446c81a71ccd2366063802b1c9a1ab41638f789173031c062808501061a8435586af0c1a22e473348d3818e0314042808311730bac2d841a7818e03144a18345028a069c45c47938106389404389aa8c2f021472380871cf6191474280c9018e353a188c0831c4a021472380871cf61e4c06480c7018a184c367830f0dda1c34387871b1072353c3988e85243e14f44c843098c262364740897311a6186430b80c7018a231c1848e6706220d1a469c973018e00ac46981fb1c7207ac18189209d03275430c88e2933f1e4c06480c5010e020c4e5899f139b1cc44dec5550b15267e0418e25010e3a0490f856b136a267c24a8540935714f490f89b492e7020c71280851c8e021c73d87930192031c062861312e61bb4386870f0e36353c398853d1d0a195c90f89918c8a26aa4b9c0c9018e00ac4b986d30d1608044b0ce850bea38e246cc0c9018a184c4ef88d9061e1bc486086d1137a16344c8856b1d01236646c89cd0c4a14744b0480b8cd6202a95dc6a305a533be33585e88b67157c1d385b319dd4ae631086bf1f9d28b695c8a330a9628b295cc54d0a9e2fca95bc031093647ee6d891fb0a714ad661a854d14793f3e7e789cea51f188494752b384c60a2c193818b01ad4ac6532854b14fd4abe2a6854b14b9400e8018c070a9a28c2801c5490a8a28ca625d0030a9a152462552ada26e08dc63a5137806a058489b52ab810a021c69b5033a06629ec2a48ce0a5530ccc2a68846a54f159483952a5835a147a851c5352145048e07e8122a54708cc19052a183a6427a94fc73d00d93e7e0718f9e9bc71b046f1417582ea2672847c049211d4a7633486cb8b9619522fdc6cb0bf54a6e2e686b09e5f0ca4822834f043e3cba94bc32920f5070e0fc81c305a509661958258838b1ac430881c5252d4a6611b8326a52f0a5494ac2f303f14a4e16182d2a52319b40f092168bd719b42f544b58abe0e9c25a42c9859200d27aac4611ea9246e208891a8e731b0430e92910e7247aa709c18d1c254a460f58fc68547482410782a2a4e715a4939426584ca0aba947cf4109e63f3a86dd26908fe436a18ac2b906294a362309218a51319ac2f74f63810a0a4c7b15285881a0dfa4a3c453128d4a0e06d8070a4ef0a4c12450fba1f64112930c55f0979496e35b854f108d4946929925115ed494e9298aef0c2a2bc2929c61d0c463432928cd130c32345a921c6251a25245e48b80d6a41300f49045235842a01ca916c1010241489e31189f8a447062c18f8d88a43f3a042928e7aa42714840b247ad83921fca151c7ad0545483e36d863aa413083c0365203807201ba5c7c6c10d7e2e3a8fdc18d02c53b0e03e807b1d851d463ee8750a3e7170c31585ea851f070414781f8a3db36e41db9083801a004c16f4d3f851a34fc84151d988aa11242cb50878cca421a8e1c05d00be0b9a8e0c4111b61444e2b391128a031c6c28051a58da249da416c4eb1059212e28984b89033212c38c457986620d420a7c579029e1dd440c4885907622128cfc4130a7145b617f9100a2d315248b2c32d108d456e17f8d72a1c7) (q (ReplayFast.packedGroup 6 0x24aa4eac17f1d3a04b44b0c9611bd927368a989090fbe3abc2f8860507760f4c75c43e98326193c1f4858e8fd73aa48b58ea08c0747dc30187eb1d61272e6ce8eaa936b0f341e88eb30b4a3ad24d8c12f1d5126ae13e82811d4e3694752499fa27a01ca1bdc37b23110bc675482f11d39266e17a8ea291b3030406186888c5309f4072846108be3adc3148eb08f630f2446c462980fe1114030856d0c5246743d8917293230edc2fb8eb892c315b40308ea701ca083c01e80710e7a454c8ac89611d4609f40d9883d03de3aec16d846108be3adc75891e3213e05fc0be84bf1d3a45ec74f49618ada3a9c072820f007a01c43a387fb0e8a1ebc39e915312c217c44b38ebb08c2117c75b8eb1213e131c2608e9d12e704c475a49679d4e083c072827f242a0a941268ea492c31104072876f1d62117c75d817982f211ba4a1c0ef05d237b42b6820f007a245a49fceab06b23aa2495c12b1d3918a684f8629098a236248bc0e300e115b61e683c911b237b2108c2951d5505e61e6845310aa1dbc1dd82111d6215b40bc8eb6845f0a0c117490985d63aa245dcd9b063e22ec74f490780fa3ca2079c20b0406082475c8ea11bda23ec0798eb291f720f4479cded11c704dc75448d99d6a04f4754483d81ca0a1410483cd128d1fae20b8eac8f6305fc314c12d1d39108614c8eaa82f311143f5845d010e019c0bc827f01ca111433d863d08420edc8ce87f908de16442c38e9f02f63aac74e829505ea035c0d4818e884305e4698836d06de42bc7568555084214d474f817b1d563a7414a909505ea0d1a2d7cd4503e10846006827f01ca111403091928027004c10582111d523a8c7508051a2d63aaa009c5f30796111400983b7233a0142009c3cb088a004c028c7f92221004e1b78ead0026001c13f80e50f620a9412585f3079611143a09131107a01c40f886291bda3a8c2ea805102d63a841268ea50b5e18f469487eb8fd61fd488847b1879611143d887fb2221193614c864d1a11180e2fc836f08a60ef22ffc6030bfd0f1e1e38e75079a407a1e3c3c1078e3a32469cc5509e230da45cc4f115f922a62b1843490c711bc8ed806e8fe31e84235479382be1f1a109c0110769081e109820d040e38b2109cf65042638ca3bcc32703160c82379c36518911936356864d0b611b9e2c5922b01ad1b5e08581628d170cc41948a2a8cb70cbc1988a0289bf0f341e08e7887bb156c893402187ba008472a865a8043137c010465b8042237c30e89dc8c130c046b945018cd6140228bd05521ba4112280c55f074e3caa26fc9670c4e237a1fec50b0ef50f764e9923f00410f1604080850e550c4627f925c8613021c0428d68860f0c3c8d2426f8aa21c4a115c66f20ed08a63e1852c834f021c042865a81231a8c356860880d3184c1e983dc8043024430989ed0452008403486d3018e02ec040808506060acc3c986ec80d3069c01086d30452032406380bb010e0064042802b0c260ab415f830305a61bb403481e70e1a07ec6a786e6834f0084114822b018e03140d38344845708a401086d30192031c05d808701020064042802b0c260c0c376870d04560acc6a781fb04de09cc71e816a80430c3c010426f861209ba010c021018a032405d80c7122e08a411540698c2601a2115c613018e02ec159806911bd08a630983070e160c2c4ae861e8287031c06281428203036c91440918122040430989ed0da608a438d91148453184c36982290e1e4452114c66b18de0e7479541a7810a020c6a940918202184c1e28091034e492408041a7818e02ec156870b0c3d024604881a70e16031c062861f067d069e04880c70056184c0fc80c7018a021404183fd0b61024608092ab010e02040428083034e0c444f391291eba250c7338e211c8a37cc7348e4f1c1e08a4113822b01ba0242188c101034e137c4ee80c702024aac064868b00560804188896089bf4aac06480c70d0e38f2188c5f70621069e0d384de861302040428d56834f184c89481a70176006403a851d026e1bca0d3d2ab0192031c04080850e1a09cc3438e3d010a0c244ee81a713c9137e38589431256238c01080c5019202ec06389172556279c0428613078a277c0f58f83044e492448443c58176008406280c9018e245c95586870c15040608083c513d90ff63518862878b02ec00c80750a3a0c3c1e243e98b1a154429f43c5810e020430990c10de61c34387843b1e560fa463741a78ce63eea0a1c70b0689040608089dd0e16050c08081a70c2617dc2f983c50c32238c18380c7018a0d1406486891cdd0f1606380c500562754183834503f638d20a1c101034e0c442fb83fd078a275c38580c7018a0d240a143c5810e02141e243fd818e03243444311818e00ac10080c9018a021404183110d1607d435685b11c690c46063802b0402021c71d80850622390c2f989d7078b199c32b41f58192031c043808511f5050e06380c9010a18f434581f502850c4671886451c8507d672286451cdd050e0438e688203031c06280850106050c08086a30dae16c2080c501078a07d408e81430be2069c06380c5010e0214041861307fa182435586ad0b96137c2d882db13ca040474584c71335040604183110c8a3a6c0808e2a8623021404183111c3d0ff630985170286031c015929507f9145e06480c71b29) (ReplayFast.packedGroup 6 0x3dc515845b022e074c752873d0f36064475182970219091607b845b06ed074e4718ded00e60f4475741919406456479385f11d560a641ad86850c7a10e208bc8e31bda03dc22d8a03010a0a4c7b18191004e3a74757813b1d6a131403981d3213e3ac43cb85f1082e279a086ca0300ce181485392050d0a3a94750863d22f9041e2608972816304ec75440af815e3a940588eae815f0a543b4844f0ce20ffc0e080af1d4e0a3c90a82db05ea091445d8e9c815f0704042829500fe0a6c51580af240a1f7c17a899b1d3a20a40bd8e9f063e45dc12480f38cd209da057c29500ce454c5018d310be218043038eaf06e60ef41db84bf020e3a744368eb70ada02bc75940b186e61f54227919a801b280c01480231d5e045c74f800d08a6114422584451d763adc7588eb30b0e1084239400d804600a4501800d1d6e02c40798ebb08c2035c08682e883e71fa43a38072821b3abc1f48ea30ada00a401180f31d76003475b8f551d4e04344718ded103a17c46a2410d81e63aec1f48ea3001a3adc011802911c63d546f682091d4d03ce05880f31d4e3aac1af80fb81ea0aca079ceaf07d23a8c0068eb70162008c01488e3015e37b441e8eb2816302c41f48ea31d5e108475d85f91d560a2c1488ea71d4a03cc1528f271d661e543f4860281633abc4d88e9d126a3aa2035c45d21450036017806b1d463aac14a89df00d63a8c755829513623a740bf8eaf098e045c74f810d021602c407d802f1a62348c3b987e903e646fc03e807f001a3a9475883bd063e17c46cd82010ca20bdc35841f3805e163c0d9c5f103f501ae0d9806b1d5506ce0f98ea71d5e06cc75d85f91a3626c474e817f098e02c407d858f0f2246fa035c1f31d4e346c50182db00d63aa20d9c1f31d4e26c474e817f1d5e131c05880fb051a09946c881171d3e00c4017807d00fe3a940d98eb083e726c474e817f1d5e131c05880fb14560a0475d8d91005e01f403f8ea51d6207cc3279276850328ac4d88e9d02fe3abc26380b1027b17e4079813c83e7045c74f831f1d5506ce22f864f049205846e4413d9b72420c1de41179d5e26c474e80b100f6045c7538a2b027a3adc2288cf2827b00a408b8ea7050a008c5018a2b0502035c757813d02a31114174413d9d5600a408b8ea7050a008c5018a2b0502035c4d88e9d02f601ec0a0805d016203ec018801b24021dd409e82db06920c4c8848151021e1484294413d80f60fa475189b11d3a05ec08b8ea7145606cc2f88eaf016203ec8df8ea903e613141048eb5027a37b208bc1171d7626c474e817b00f63abc05880fb004600a4501828d04ca0a0406b80f91d6611147548cf30e5e3adc16d82a28503045c75d89b11d3a05ec03d8eaf00ba02c4220845f08c2116c3ae8eb11d6e3acc3f482808367045c75d89b11d3a05ec03d8eaf00ba02c47538a2b0d061d743f481b308be118422d8eb11d6e3acc140c373098e15b41da41b38b6a3aac16d8285028200c400d80230052280c30b89b11d3a34c450181411aaa045c75d8ea7050a16d416d8eab03663adc014802301ae28ac0bd80b100f6017434192010eea03ec5018f530692193c1898280836700a401180d70062006c0178f530c9a0d248848e1703660c9a341c5b51d560b6c14281171d76050475780310036008c0148a030882112c06b8eb11ea6193c30bc349221216c22dac2851d5e008c0148a030b6a110422282e901ad16d67538a2b022e3aec4d88e9d02f601ec75780b101f646fc25f84c7098a0cd675b8eb508c22a4a142c285022f0fa475189b11d3a05ec75780b10bf2114c08b88e31bda0cd475541179d5e0fa475185f913623a7407d80230052280c2da811701b223cc51580d71d663a9c22c84571d563aa475b8eb106b2303430b41179d5e114c1f48ea313623a740bd807b00ba02c48f291390d063a9c07988e3022e27746f646839d523aac69485b59d5e114c1f48ea30bf226c474e817b00f602c407d82db0e5e163e75789b11d3a03ec01180291406036447980d71d66116422b8eb71a6a3ac2294c4990a510fa60178eab052a24240fc433585160a447538ea51456082448342eb863e3a920f7c071000a07ba142c4211d75099601180291406036447980d708b63aca122cdab0cd2099419a8240816302c413c802f048a07e2140cd271d61091617580b0824b049485c909e83670fa424e858e81633a8c755827d1d4e00a40588023183902c6751827d1d4e3aac13c88bf050a3aec22f8eb11d5e0dcc2308eb7004626ac75982811d4a09f47538eab016e02c405580fb0062006c014831322120c7c74f85251a4e1ddc3be919d048a10142da863d1d5a1a0c75081b30e5200f46f680f10f6226424d5c2851d76280c22d89aa9337017402f899b1d39351669e8eaa9a53280c0354d1b85163aaa4e5c9cb1d5123ce07188f299170f046a347538ea611ea637c32921f507260e4824898931cf40394a2b81c223ca501c1851d550eee3b987e90775279e1dc8eac86ef0fc41bb49e5a4123a824efc2db03f10b7e16f89dd9052001494f49d781ea3a9a151c2a31d5524d6262813b1d690bae75482eb1d550dc6221837108051e46004800b0f210a9614a88fb1d4509362e5918c821309ec12682a4820f0bd4095810702110a8e1ac8758845b09ec12682a3126a08b2495c4bf098e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9961d48432845b125c26d4211809e04fa107c1df218508061988329146107ce043845d239507be23a909c83a749d467141c1990e19520dcc3c707b239fa0d9c0f92125069e24684b483470b148654191873649820bcc66d0bd905463389086829b18ec305413d85ca130c87a4125865e349208fc66904761962086c2ef06ba0d1a084c4111ad1041e0ec8fc281e7077c16b40ed8146030407690cf048502de958854f0a9a32ba058c03520960e5487c40afa2c2325465740738e1e1c3421a843d00db03b4051403f8df235fa009c66f1159003e14c91d0801b0a243dd916d0559001e2aa843e800b12cc344845f0cb1000e3338daa8003000400380f51d4e3aac13d8ea504fe3aec13e8ea3016e26c474e88e31bda3abc001873d139a12fc0e984c70669000e00380f51d4e3abc0008eab04fa3a8c4a187ea800300047578151000d000675580051d460004484800711c637b488c82651d41000600080730e8a1ebc39e915313623a740bd8e9f1d56001475180131d4e000c17982f71d5e0034750800f1d4a070418f917701e6366a007c00701b20422006c00705d2030405e80bb001a34c40dc803f1d5a06cc0f74003800e0004039873d0f3626c474e817b1d3e3aac0028ea300263a9c06c80c111c637b40068a03001e3a9400187ea801f477c0d19178800706d411640019d560014751800113623a7400380d911c637b402d9171000600f43978ea105b607ca000c9b11d3a001c06c80c111c637b40068a031a6201f403f807b015200040048ea51d623a7c03681c1063e1cf48bb8d9b20ca1da43348531023e42546964005815e001c06c80131d4e00141a5800f0e8a1ebc153400f815e01ca002c0131d4e02bc75589b11d3a001c06088e31bda280c007800502f605fc74f8eb705d201cc39e91591d5e20f475d875905b60d1446b82ea80e7001c17480d911c637b4039856d1d5d00160098ea7015e26c474e800701b2238c6f6805b105245cc8b888c50e7a44c4002807303e20ebc757400f93623a7400380d911c637b403e807b01523a9474f814d001d02be00388e31bda08244eb40718b4e01aa01fc1b906f500de27584f11861004e07a80079d5e001c05a89b1006d001e4718ded06b6001c751820904fa004c759803f14561ccc1e880b11d69014622c8a92807f17e42fb810d1d7500de0098eb306b6001c751827d11c637b41048a2b14063aa401b85f1007e3aec086845b0c26008414b84511d6e16ac7558d390b1a04ec80a878c807f238c6f6835b000e3a8c74e80131d6609f41048a2b1406251c229813d07a212fc2638eb51d6e16946cb403786b6001c751827d11c637b41048a2b00b600dc75d85f908a6276c16f403780263acc1ad80071d4609f44718ded041228ac08685f707a621c475887971d4a267c793401386b6001c751827d11c637b41048a2b140620f408383cd088a3aec39985f1006e3a94042829301ae019474e803f1116004a01fc03f1d5500de0038ea311c637b41ad820904fa111451583cd0e6617c441e8ebb020e06dc7558299006e00fc74e8d6b0106021c74f8eb106e634240c8863d0f3e1fbc1188149080900fe0bf8d3d1d6d00de0038ea300fa11144718ded079a0d6c13e82091456004e02d916e800f0844033835b11c637b450180071d6646047588eaf006e001c759806706b6238c6f68a0300263adc22c90a701ae3a94010810d1d76191401f83bf00e23a8490281a711b500fe22c88e31bda11ec4da88c68027001c759835b11c637b400983d307a2043475a8ebb054a09fc1b9844b00fe28ac4718ded00b600345019173233a00fc43682a3077900fe13f8a2b11c637b402d8db50e7a17c490289e48027001c759806706b628ac0098eb9021a3aec13f88e31bda3aac0578c4880270d6c4718ded1406008406b845b1d7617cc13f887106ee3aa2003c06706b6238c6f68a03000e3ae4010821507c6035c01f8eaf00263aec142846108be080475b8eb105b60a0417884c7024a427c00187e90e8e0bd201fceb91d5e17c44718ded07c60d6c51580131d76117c758876f0fd21d1c91a400786b6238c6f68eaf076e17c43028ebb04fe05e40038037841e0142003ca2b11c637b417a8037000e00fc01e88551d5a3a843f385e703721ebc1ba81e682f311144718ded079a28ac39e874722a61fec0bc43b79d5e0d6c14d88e31bda280c9028ea1007a083c17a87450f5e259c0fd82851b190dde097817f1d390d6e753893f1a360aca17ac3cd122d0a960bf81311d39014675080511d510a8e178892a852f0f4c39941f3a2323aaa0f7c44507822fea083ceaf1d46041c750829711f63aea083c27d00c223cc22080c3001a280c47d8ebb08be11847588eb700fe0dcc2b6810723da479441491730bee44e439e919d1d720ed449584c105b63ad40f783f51bd9041e0bf8e9d11c6041c6f681f3213d0a5e14d862912c10a1614d8ebb08be3ac42308eb70ada0dcc03f806111e611040068a03037207047508ea504f627548b9919d076a24ac26382f0850305fc1784265841e275a0e9c00d140612fc2628e9d05ea04aa0c8c209145621ea08bc5c50bd901c601e827f1456251c0388ea30e7a019c3cd8a0304fe45f44a38ea5214e3a8a086c9cb1d4e3ae4754845b1406238c07b8ded021a082475182970c0a3632086c2451d6a) (ReplayFast.packedGroup 6 0x24ae24e892a926b0ab424b8e889257126c01a491789e22b42484c4dd092a162a483c66f03dd23be27384f115a51a4e198887888df31843498c6a8893112423748718c6221c243fc5c510ef113423547ad823e117c6ee479da0ae342c66e84e3197d1d8667f856b19a51cae11d872a8ebf1acc5f2475b82c212740874725810a23ba391c07b10ed10b638481a9001d09ee86791b720e505a62248e10809b0d04884913e801b3c2c00690e5009a36647ad806522020b6416a8f5d037a0b140b48fc5222e47243dd8ee11f6e3e54020816f036e017c13d836d006a015c7f5836f1fe509ee07f807b139105a616a82d9009a43948808f5d001a36647ad80651e163f7c13d81df22320b2c7ca836d02d210b4070872482d33c2c01d80491cbe3fac0b4838f00e910b612580ff0e463b841338fb7085a1cfc3ad8725825a397a391c0ff02de21fa13dc2d5009a3f7c35186af05b23c2c00690e51b323d6c07f8dc10e461eb47708fb7008205bc06e824f10fd01367858f3b0e4a1d7c7e2910105b21c8c1258267009a3edc80081391cbe038413d8fdf22323e543ad8209206d1c9616c8f0b1dc2010479d80fd001a4394392824b05aa0b143ce8f5b02de1d7c7e280dd10fd1d7e872875e8e4b43943928fc50ebf1d847ef4725a1ca1c940dd87f31fbd1c967708f0b001a43947db872502de3d6c3ce810b05a91c9612780dd1e16010479d80fd10fd1c8e006805302d2028a36bc1150ec634ca02ed0e522020d02006c05d001905a687280c1017e44041a48fde82331b5c0b480cb0aaa1e6c165408b871e1a3a026c0fd00a602040458063009a0efc665836d071e3fac0248119094e4a1c3b3408b89c2047409f405da1ca3c2c0b6910105b20b540968f3b027203f4800805d1dc22424020824b022a1d7c3b187690e9a022c0528d49098a3fca02ec139200204b479d80fd00ba03bc05c83bf058a06f40278063010205cc01a8f5b06da01ec39282671f6e1c8c7f58fb51ffa3fcc262909f21721912391c07b009204643af8723125606dc7ca472580c6013c040803506da079c4948e5505463fac0fe8fb7009204647ca81b71a39003672f87251e1600ec16a82c505b206f4880816d00ca00348bd8173026212fc7709001120e1dd439e873f22a644ec08d8feb1f6a245c7fe47259e16397c01d82d9220205b48728f3b01fa067c08a87250e8624ac7ca875b1fbe46647e2492ba2323f7a006d10121ca3d740328f0b1eb603fc03d803b00b60b5416282d9037a05b408a875f1256036406d80e11dc23f140298269001a472401a8f951f6e0db491b492b9e1600ec0b68f5b01fe0454392874300de241c0989000922f427c7f949099dc20b5435186af21ca3c2c0968f3b02da067c48482af1f89242607e80dd0082370408a87630e9a022c1278fb70f5a3f7a483c3d11fe503e607c847a91f72a7455284f1153123ce3ca911d213d238e11d9086885310ec214843491b7104400148d78a260642463c5132281231640f839d0c7122fe2b48718917703746c848ada39a48ec5b6488b89fa069a43dc7bd10220c5c34c90668f871f0c2954871873a1d42436c0ef0171215635e861d0dbd17ee2e085fa906b009c7d3890e9053197c2da444d8cfe36aa059c07b0a4a1134059481da56a153c2a58a42900b381c62b47eb8aca3f323f3cbcd0cbe2f4a3efcc610cbe319a3d8c6510d61135e24a91491b32135a361c6a309b505a608581688a531b0c2944605887218122fbc4e50bed0ab636a82ac8f5f1b147a444df8796137a3cdc40d256d096633082588f2f08248f04795889643623c8c44519151e3633790e28efb099c87b47778abe2b0a3bac0db24051dbe01c92828ec30a2c45f475d8982441234bc02d0d2d1d662a98de48ea319946b3474580f23b0a0c4c18922551cce32f8af48e5f12548ba469b8a9620d234bc01918d91a3e2aa8b928d0b155463e46838a8e469a04ac0951be919362ca8fde8c8b05ec91646298a6a42ba1e3c2930c9e374217dc6a105f506e60dc83c707a20f241e18e72837306e431483db07aa39f2314d01907c239c20dcc1b920350fce79e8ff287df0fcc1f789708c2f308c2f046078a264292302c2a10c0719bc7ba45898b123812300c62f12b917de2a588048be70adc42945cf8daa3b5a2dac6b31b5d16ae3378d4c8b4b43d49128578837306e4814458f8c5e41822b6cd170ce63462298c65f0cc62caa294c5c1131912d635a86b718e109262e585cf049111ae32c865305261a2214ac5c31f81072e11f81ca83170a3c6e98327052a062c1a34459860635ca227c2d30d461bba220c2bf19a110e63338f74822f199408b44218572214a202c1cd23d10fd624a907287d31a5c1714389888a11aa022c04507121d4404643e38b761a3c869865487b3042435591c0876f3bd443483778fa633b21bac4eb25010d6e2758e04868b16f4364869a81db1714084866b022e268c0dd805304ce03b219ac39d25110bde17b8a01065227fa17bc32f065628a2179c33306622c9a178c6b7225d015602a8d42814f1f8439f83b5014e01ba08dc4a702350bbe07f876085d7014c0bb42e99bd207840bc42df893a126c83c42ad8a0e136a153c659084609d2152c66724e10a8e0198241048e0a4c264429789e2376a144c02f0036079a142c669047609d2140c1e52185)) (q (ReplayFast.packedGroup 6 0x24aa067c3950f71033607a8dac802f03fc00b90e1125e3bc40f6406783c219b445a40658cd61d5a00bc01711b9018e7fa8f970bf2402a013c6af0d85005e00b8969125e033400b80ff00ca018c01384bf0a3e0c2c09f4027802e40bc066801701fe019c032802712b6033c487830505f61fac09440cf938203fc18586c11b463fbc2b288b705a9033600b80cd205e13fc0ea40cd925e12fc00b89c109d6009c8068fcc8197457c42e401781fe45b4090850709c2005c49780cb02c63f32065c1210a0e03fc185892f113a270406780cd019616342b590e506923f8a090c92f01fe0c2c19f812102ea01944668017019e032c4de41638aaa260a090c0ff061603fc03380631a220d7c7f0401792820cfc00b40bd91620b5a012c2d70d5e43e2011c2d70d5e12da00bc92f0196019c49886b902ea255c00b8215041a008c44f841e8047019c031820705620d9200bc06300ce03fc135836706d21bcc49789310d72255c1028017004a008c0f385e7017a028c3868175087e0fc4688402380c6019c07f826b06ce0da4379806506c21ae449780cb019e16344988957040a0efc0f086350be2008c7df82091e623bf47c880fd02fe3f5c22881208047018c03380ff04d60d9c1b486f300ca0d8417c86b9125e032c067858d0e1a24c40ba89c1004625441f583f121ca0b5421a816311261abc1ff854d0a761664411882510222184457899d208226ca457c8af0db909ae07f830b1296019c0318017004a2564389826b0de6179433781e684d7033405e826a92b3252c79289e6840b033c06580670046163485a82d302c61abc29d89831f3208147bb49578d7224bc4ab8931019e032c03180230276439416a81630d5e163429d89831cc50ac607f894b019a02f46be826b84d60ac24abc92f0d7205d403180ff061639820bac9c702e91ae603286b9119922de0328e008d7324bc06780cb0b1612542b289c100ca141c156924f0d7227a47f78da712e9224e45b873b1125254607f89d706c6401a492c92505ad250618580fe9263067c07f492f835a03fa492c6af0ef5240e2a990cc91631abc25d41af8cd21c4a07fc0ff060206bc4b244ad89d616220d7c8d7035e25ea1aac6c10ebd06be0d789510db60d54256894b1162237414f89030e4208aa458c1a109592246050866f04ed0d5644883550959107e09d8f8886ab033405e82b301fe04ec07f830f093e254403281a11382271c7e88f35098e276420f8354912322440d7489d8a3a141c4ce4891924a12b44cb86c100ca23340d085651fde2702256c925035e2544458833100ca12b427383510f92417c87a8565119a265a256c95107cb0cc46f840a5814a01ba0d7c1af13d10d6e3e5834e84db153c4e541af861e03fe07f895107ca224425681af138225ac1ad88690fa64394676892e835f06bc13644ad867e09b21f2c0ff04da27fc4c0833f8a260f9207fc26d095a25444ff80ff04da0334065806500c627044df813f21ca13842838941067e26741948f371fb60d442638a0281ff03fc4e0889184da12b628c83e481ff26fc278895104da03fc0d788af0dc221a43e990e519da24c20d7c50707c903fe23f854b09e2381442f87ff095a49a40248867104e12fc2c880cb017a019444e859f11223e7c39f913b035e05b44c4811501fa03fc75e81731e5922764578fee912301940318e0d098e396a41ec2c1166920d644890f884db26fc41e89ff12d2009c4a8890f04da068444e83311be2138441a426d93fe25a4360883d1b4601944e08fef0aca0b541f286af0d4609b241ec83d070227fc4b480271452243c1f284e10a1e13fc82a89c112ae2804433848f104e444c4ac4a29907a0e04033806505f62804287914c9403032c05e8a00907b26fc41e4a03883e27624aac54f188920f641e83e4906b25548d88565106920f601389ff12d2243c36084e10dc2217482f883d0a1e13fc4e091d712ad20f64ff8969004e243c36084e10dc2217c3ff8da3107a147c4ab81a124d2153c44e483d93fe25a4013890f0d82254427086e110d21f4c4338827019a032c03380630a0627041a3854b1906167c7ed8e571f1a20f41aa4a01a1f206ba4aac95509e613b44b5495592ae139c4aa49ff92ca0194031851d027d2596013896493cf019c0318bd493cb16f48dc49df88fe49fa4eec65f1d25275e03380631abd275615286ab20e5272e2739268939308fc1934915891e1f8a457c6bf0d822452306c60d115e439c16286af139242fc185855f0976015c01a8e511b15137e26f8e91202240aa306c8af21ce0b1435789c9217e077c4e540918d5a1a8c35486af0c1a48f404848af939a144c87386a3115e1ab435486af0616440487280c704a63b2c30f92490c7618324e6d0e70d5e34aa3b6c0571b15137e3b684df1d05272e3bb803493930b0c87346eb873a33ba288c63107421444375870d0e1e450a34fc69f0d42144482745df8bbe2d242738b3a936b147c4d8c4e9201126ae35782d68f531ea412c49919322267e40d8c8d1337189c57749919926490c57b498d9a163a1c6564883910643d24b9c66b242d0eee03c807f1d9104861dd812092cf051493e496189ce335a4a3c29f16dd1e8635a86b7196d023e22184690f42023a36cd04b09750b2636c82c8928749543f0438d894e01241c6493f89823ce21bac6bf06e9) (ReplayFast.packedGroup 6 0xd824b1cb0706562df217dc99f05f6153c2a5854714fa29d4335896285f7184c4cf862718560bea617c61301220b4a615c65d208e485a17dc62705f627e41998a94983f2c1c1998a2485f713cc31389bf05f62a8a574c2a11a0e31645e28b5f181a305a570cc910cc22cca4f9c54f0a9627ca558c54f1c310576495815d1b6127de5748ab113ee21ec5704c1d86520cbc58b4c0d844e145a5fdc39719dd2fbe04d843a97db2b4430e8cba95eb23bc30e8af497cb2afc30e8c6497b30e9c67743cb8796436a5c9c6b91eb10fde1ce847507ed2e4656884e715ad2d763368c3e966b18745b44b2b9656245e48b8aea9657187468284f119752c7e3099288961b2c2c30e8cbb0a963412585caeb0a962b4257ad049152923be68a866116d1186e30d8ac50c3a323a30dc6270c362bc219ec8ef0679263627a898c838348540e04ac9964a0ccc5204a5b97de13ac5f94037806e31042738c348d0b3c6c52d458d8ad637fa27fc6850b19069e27f81a6941b0cbc1988a0c94532ca41958be285ef0bdc514832d06662c2a561cfff19bd2a9605f9230922b216c1508914945f0cc45174a559f5a2202528cb5d19510cf656484eb15990cee19d833d01ad293e1978b14949b157c35c83a9097928ae51785731461015621a8055087528a619882f69433151c2a58c0694070cac60f4a01a1ca2aca4ffc29f2241259e2a4896693d3153c2a38a6e906305040ad883119d5279e3388c8293b320b462149d78ad613ac17e49cba55e153c53c44978662496a1abc49706ad064e13b91fd0325271e16091e893830d0c2059220937b486c41ec381039a00920c9cc2d1322064c8f588690fa615e4529419384ee1a5c160883d02b6064a41ec991107a2e5464091eb10ba417c87a90310ae632248d78c7a907b264413b8c8d172a30b48f5885d20be217c41786971d8219c46408c730a8e430c0e6921b192217e41b28b33065e16d22fcc2c1041e42140ab85f88c0b1c843024193907a054489f819312361c524d9c1cd218505460ad82c1107a05440c9913e90f70cb48188569028a21ec440498383be00d24b1c6f70aa236fa4adc3331a49183e209865284ef09dc649433fa0be46f487a8565239a05043074277932209dc3068b95067e378c61644d7834212d6390907686bf02844ad433f84ee2fac194860d185909de649899118e60d7c19f8277096a13842738e8718f615442bd84d6896b2fac6468c730dc6217c3de8b95239a0c540a0821f14a6496c1ec841e867f2644639833f09e20684644433f97d60d7c2ab8277096a32345ca86bb0dc6217c8ff87bd0aca473418a8141043e0cfc29d427784ee26ca291c6710aca275213bc27717da0ca40cf8c2e84ef26441af8beb065209dc0cf81a1185509de6468c730dc60cac19487030e021bdc8ff8565185a2ccc115866f0e3e09dc644435f992626444de898306be148c63981ad1d0d148e25a8b950d822fac15c86e310be1ef48e6896318e6148c64049bd930626ce5f5832d14a52676338821f2319260e0cf835e8a4747fc36e885f0ffe0df42a385230bae16d217cc3810ac60be21afc99106bd258e5288c7e86bf260c649835f23d6217c3de8b9517d632044b18a5293070d044ce89831322068461589a7884e324a4c1c9910c7606844c1499d868226444cbc63b202e04ec7f249838e42375411582b086cb0d94646495792ae29324c0c67d0cfe035a4bdc10f04ca00d24baca190a922e42345c4bb017a124c24881df03b200d21afc68b06be2f624b5ce5702023b724b4c0c1212125960a982aa92b7158488784b709260652058c561014205dc0ab8d81041e430c0ec80b08e9f3b9401c80db0e9d0ac61588bd9065e2c324acc1650512430a4abca5509ce293a36cc6bf0ebd005e00b86d88e4b005c392492b802e24aa164c017059124d600b8934885b005c216460d802e1832026c0170099254600b8c7685bf005c16f42e9802e0ba20f9c01703e50d5e00b835686f7005c1bd494b802e3ed2007c017001d02c600b80b09283005c9594931802e4ab2497c017198124a600b91368dcf005c373490f802e385a47ec01718e90aae00b82aa91bb005c8a548cd802e3da245bc017199522d600b8ef69163005c78b48af802e357244fc0171de5110600b8440866f005c19b42cb802e0b2a239c01708e5227600b8ed89127005c884480b802e202a3f5c01712511ee600b89a68f53005c8e74771802e463a3abc0171b651cc600b8d388e1b005c83c46c3802e41f206bc01701ad00d600b80348d73005c825465b802e41622fcc1631bb916262b38588883f197c64843f18d7e139c6e343698cb628ec1998b1e86cb198c5994259853e09621b0c32b22a10d7e194832d14750d266c4853c867f0f6423e8c910b7e108213bc0a10aaa217c6f3882f21aa11f434a83810a72176c4b88409039a03e413b43059e8a1a448a842fb8d82454217cc0a1177205dc1ff907e8297052c90d42758cde028413a414b8f5220da0a4c1490296453a158c32b06522c7a135c23b1fee047a11bc05321850856103831f238108362308730840f199c20881090cae172c69e41eda0e6246c35581ec840b056c8e041ed8aaa104408492230a79075600b892b233e00d20bac6b102c7005c3b84151841e03fa094c21f02a1048633390e281ff005c47e906b046e))) (q (q (ReplayFast.packedGroup 6 0x2c3e1978329161d2c3659e832f186d2bee50b833315f5290e1798a42948b16fc5224af596e20cb450b4aed94860cb45f04a798f162f72522c47f1f92277251acb21066628f2308c6ad0d461abc1bf921d0c2128066ed83552075263636d898c912f2e445009057112d128636e885d09420ae46f88be689431acc2df8fa109421cb2500c2a1172125be5e2854b174925866308cb5092e2a0244bcae90a9630f45d28cbd168630345fc48319956153453045e1839a3fa42f048139026153c2a38a1e90272e6c2a48a1a8fbf1abc3bb82648d7f29142a68c548bdf288c2a48bb68b9329142a48c4c8b132e7c2a58bbe85633dec15844fb93fa1534580426584ca0b2a1fecbf10a8a2fca1d2d26b19510ac682d8caa834730c492d8a3e81ff1ae41fe4067912e153448f402381fe068c01186130616019a011c1a300460ac457a8333033e31f2158cc2f01fd068e07f82b109f619b4010861303c217bc1d281a289f703fc01182b11caa2f941978af487e3298c1988c3c81ff03fc0d680ff00461b6c23783310342322a1b0cab30c46306a07fcc770db649442c485c9033e16242e486230d82008c38182b1137e008430986db06b62bb460e846f06522acc160820f218607340ec84fb06c233046578d1b0dc211fc1f8885f1026209441780ff12de0be457140ff8aae42ac04e85990aca03fa2e4c623004617241858c8b065a28022e6ca8506662daa2e4c6db08de0cc4645458999fe008c38182b1137e008430985c918360b042e68a810542083c86181d909f60d846608d1b10620c9c3be81770aae162467545cd866247f463045c986520cb4630819f150113ee35c8fb286c31be436a88b10cb64a6a173c2e7146a0cc45f1435b85420d8219ac2a114510bb653c833118a90b9e194832d14890aee2e6838f09364a120d1c5c903461fac1744023804631dc01182b11caa2f42011c02309f61b0417682b10c261b6c5769251066a197437f904d18ae497c0508cb51982415442e8de70f6611f434c847f1a36141c1568e99023a159417382fd03d20aea19ac6c124be2bb4660835b195d008e27d86c10562008419a80231caa0bb435f40238a26008a35fcb0d1656454227dc2ed056213ec35f88d70fbd1afe92984fb85da13ec66586b3066a31f417686bf0a9a211c42f86c116561b82176c96109f206840d686db05da4944176833517da2f9463e854f13371acc34949618342258415886db24a2235c17649618d760684359833509f60bb44b08c7d17da1b842a78b86804b009487c81e513352c7e4f18dcf13a12bd659a8a948d7f2bac30e8d0489f70ac41d08b1f03ba079401086b91a3a26fc57a84fb0d7e138419a91509a3b150c25d4af5874212e219ac2b10c26395457a81e10669346e56b862319a534462a48bba995f32d43118ad085db332c1768613137e32ba176c2b10a3204dc30982ed056133ce5a18dfd17f133465128a85142229246fe8a3899970ac472a87df972231dc3608cc122a230743ef8d8699832bb448b84f10c4632d2576caed19fd3076687862315e51f7e63b82b1137e184c8268c57196a33fc3ef84f120aa141c4338c1d104e3a642b28dfe8fbf31dc4df861320ae415443487d306a21f7c1858caf81220b5262bc6230cbe2bca5a8cb510d612e762aa866f087e10d404f809b08120cdc4984b999732315c5ce4b9989e213ac5cc4c95978a13c45d24c8ba44e2a02643cbbf0a9a288a63fc579165931f64fc861d15052f464df8bd1154531de4df8bcd0c462a8a63ac59f19fd2e465c88a630a9a32b25c8c54b0a9e29f24b0cb910c3a258465d4c71996a139c66946bf8d7e1b045d84bd18c3a2f42636d2a301ad317e6e98779068d2b0e77d8ac28f8f1f1c6e9815322aa035a62bc4e71755057e0af8c490a7a1abc7094c4982be14fa622ce13227d3076048865b03b20b5a514cc1d14512f0662a854b186d294679f8a5085f7283417d8a44824f05040934ba1978213c45d04c3f82c249e23adc2cf0eb50e8e1958be0872320d416a83a307220b2a617ce55056130ae615832f06522be2615cb7106562bea558cab1173a153450d4bd98e063ea25e5c331065e282c4168a0696fb2df4581865f16092df63308663179514c62988f4d18bd2ca68ea865a93971b548d6499fa55e272c65443d78a164502158c2b10c350d6e2a5915085630f5c15889bf0db6184c1ad81929337077435c40238ac2394401184b712e7124c386471f96660ccc52943e587ca2f32374c66f1ab118862a48cea87af184c1eb835b05610f5e310899a80d301a43748e7107ae39f2268c4d11cbe0f4c7f9435b8b862f62182cdf118a90bee1998b288563184c4cf9291056231cc158862715a10ac64cf85c305f61c7c1ad81a10c263a1c15082b115c233bc64483810a960c121adc2fb0e3e2b841b48c2d1666294c562925b053e0d6a38fc99f0e3e079418585c30042184c5fd88b68e3f26fc1858c2e85f7267c4df86130c4e13cc61582fb0e3e077455f8a9515462bcc60691a11566153c2a382c1204a27e40ad8ae28e3f184c4b9899e86c30d84194832f16350d86596832b17cd0bee17d8627133e0d8438f8a95211a2acc1958b7d0a8e2b8c33590e296fb26fc313899f15461b043098c2b09e645421b0c62716160bec1508613133e189c61584f3137e2a545518ab30d82) (ReplayFast.packedGroup 6 0x1ffc5f980a118a60cd418281e1019a2d72182c66f17ea304c1828bfe866b02842b182c1041e430c85d8dcb219607640098463066a0e961d2926b0a8e337a19ac59f1952332466f847f05f249a215bc2b724d10bb623f81a38a2e190c2104143a3ae2c5209dcdcf0c8e371414191a8809b22d40268034804b007c01180250276156428784bd074e008c36083811f4241340d08a0d03461d7a09dc5590a1e12f41d488d7074e3d648368925217a07645c98143202d009601280178b6614042af83a703ba079400b40bd8cc22d2c8eb8b5a804b008c00f80251bbe0cc436086df10ba417c05e8a6923ae0bb2012c6c1003e008c36f885f0f7a20f4058833505422e6c36080230dbe217482f8024816349643bb826505aa02c409d835e895b475c6094369993613b463941ef8cd614641ce847503de468c1fc430588fe2c82174c8d7032613b453485491985068e47f8621150105e60bc8cc909ea31e20bcc4ed23ae3212012d1d70609007e3608025003e068c17480230dbe217c0bc826c85bb151c520426d86d229220bcc1790d821b7c0f0866d05ba09b42e185ed070230f44aa8c4684db09b462342dd8cda078492486c10dbe2174403886510760b742e185ed1aa20e5c4a841798d821b7c42f8a4902f20da65fd8c3d109a496a174c50f0ab2422a136c1e110ca20ec42f87ff0d82144c13682b787020ba20d1cc610d8216fc011865f20e2073436f885f06d2009435990c305ae0adc42984ad14f2068a256c47f18790da600f80250a1e156425b84bd11fe1b041c0849100463e844a785c90752293401b853105f61d7a01bc1d912a1007e00f903d004a1b0401186b30dba217c43384ad0972207401b8b87181a28d452185f706d100de62384ad03c20094360801f004640f436e885f09721b6c5248c3d12aa0e0401b4513984e30e42e08ab48973154c2898c7d1022008c3598b87097228022a9cc4b074e240a289cc7d0cc223b41d385b30eee25cc21944b998fa0bdc521870b0582430c42d814123ea2b242a981611ca21c32256c0230d82007c81e84b90dba217c41784ad1852310c7a08c30895b009425c8023003e1b0481e881d095a1b7442e905f10be1acc52291d7186912e6360801f004a04d681e80230a2604d4298875f017a0bea09ac023026a40f46208c29188628fc32f80bd10f904d60118513207a04d425c45139896240c1c08fa10d7d12e60118805140104d636e8867104e02f462a894f05ce444c87290c3041e31340ec910f026a1d6c3bb8034817b1c042df8fa1151e0e040e6855f0179007e40580250046007c40e86c102f230344268179a492078486586ad058a05e200fc80b004a1b0401185130742231c66586070972007c6258bfb0e221aac35784930ebe17b438682f7018a2452405cc4700461b0446b8bd10dbd201632f89d9100912b662a856b09590b7651d8a3f147a0b745234025834200923f5cb350e1a202a01bc66b1fe24a22012cc59137a008c3608025006e30f43358ae901422cac23f8c4687470e8c593417985861fac0bc49bd804a26f401186c1006e1b7442f883f105e1acc61a8c4118aa201423f85bf139e486c2108381039a2f843248714937b008c3608025006e26f45458c37188609fc23f865d1e9a2c860508b2a9517008c36e885f107e197c5f9827f05422c846458a8a937b008c01b86dd10ba217c35989bd05420cd45878a4517ba0cac59149bd8e021b7442f883f17e202843378c37188611fc5954025804a497c81e4025804a008c36086dd10be20bc6948c55137a273a694c02313b21b0441e4025874e009241eca97107a3e82693c6c1164230dc5448ab49a470e9c9304d1d865e282a665c1e107420ba2660caf323ba2daa3b6c66b072e1a3a1ccc3990ed9322e3308f7e93df2a7461789ee98fb07842d94abb938637344594aa78d822ba2545cabb156a2a2c553832b04fd2ba661e835b15d120d644880cd819a09d21ccc83524b20e6444f4c638c6a4022294c1eb0a51315e33084968b8317040f583af0bf901360ab8185009922be88c828f1ba508261048fbe802725c445780128edb0b643b68834985f15344734c1d80620d5a574c023165a2ba4330827e981b1d7c5fdc6611659128636084a097e7197c5f842dd88fe1b0416e4bf1952e16fc7e78bed839a0e043244be5a342239c1948b10899b0cc41978a0485bb170463183af0bfa0b742664bd180461acc42e885f187a29146304a1586620ca450a49fd86620cbc4fe4b9b969637f45ff4b87964628fc6208b718cc24aa24cacb4d1bfa300a174c99505d205e435680f284cb1abc13241938db6064a2fcc70b0bf122b619488ac88930394224480b966a202a012d25900490e4692c8390939718b44e549238dea248a59ec55721551a7e318869e8f3715543cd4b358b8e2fea1ddc07b07751e8635987a08eef12443bb4b2b8a963b7a09ec6c50279295e2a58de6921f1ad442b43538df2243a14bc54d06a509fe2a5829682d309fc0b44941810225020a7c17d029d1cbe355872e8237012408d43458d6a0d12494d129125128de27692b88d37197c34d42e9a4920ba2498d129126123f689488fc913f227c16c464984ea19245dc46858d0a13c42758a56945f0ccc5a04a0f941e0ccc1958a36941f2c641968a0e8f171e2c5178a78961f2c3c590832b17b5)) (q (ReplayFast.packedGroup 6 0x9b482682dd092e001c14b83110f7a21344b08cd102f2050a16ec00704da0a5c188904d00461b0436f885f12c22d0c5658ad0852f0684003801f04da1c54875904d04ff1b0401186df10be1ef41ad8cf304fe305c6fe8b5e84db0af400386c1003e008c36f885d20be217c3de82dd05ce0a5c32f826d18350a5e36086df0cde0c4414b905305d20d04281885f0ebe0bb47d0817909523c3a174c6c10dbe21a43e982e8852f1b0436f88690fa6217c3de882f052e0cd482983550cbe35dc60d833d89e2314a19ac78f1ada0d52174c57914c50b9e16e86c1003e008c36f885f05d2127c1738335084d0bb624f896085cf008c36f885f105e0b9a174c2dd000e1b0401186df10be20bc1888d6d12c20b9e4d9921a85bb1b0400f80230dbe217c3de85630322028416e81770282339460d42dd8cde1b6c37c84d684db09b48224297933e28b414b921a84db18fc76041918cbe033200fc01f0322001c18880230d821b7c136885e803f06840c88bfb000e0c443608023187a007c13f8c58803f001c18881910ac6360416e82ed05ce007c55342e783ba07942b18d8106221b0401186db0df20a8434682c110b622c40ab8b35072e0d5c36f863910be30f423a88110b72314216ec6c1000e008c36f885f05ba0644188826c85bb068416e81910542001c18886c100462ba4469801f02f10b760c880070622349a0c8c191057b078433782d7057a1ab48c142bd83c2492416b89510d5a354215bc54f05b9086e6c782d48323001c15b802318c21b0436f88650f32217c41f882f062219bc61e855b04961acc2df8191251e3e8490d819307020e1c1c181cd08ea10d41ff8dc5043e1d5414d82e710a6108415e821b02750b9e23a81cd013e0204337848118a2022c4a842b78046001c1888c3d18c21b0436d87210f1a314424081a309e231620d1c6b30dba068c42f41ef868618fc18a41a38b7e17cc4ee40cd8dbe217c41f882f019906469478fa103260e0448340cd8b7e3e845f6921a804b1204590401f961e13c41d18329149d001e36080230db6007c36f885f10d21ef43e9800709c200940668d23032206840f7836909ce13cc4ab8c57166106462708d230cd6078479780bd17f2139c60141798cbe2b92066c023003e001c01280cd02f2064401181a3084d064600f8007034200920bcc1790cbe31c20bcc6c1034205e43af8c710cde1b0436f88690fa6217c3de85bf1f4241c425281cd1e5e430c5fc417986620fc42738a6a819b009427086c1004649841c08fa1019a06845068179209a0d520bcc4e1221e0ba2066c4e10ef6124c35786a70d4249840c88925032607641bd84ed131d009627086c100461b7c43487d3019a009469185df23ba0cf2066c17914a20334360817914a216fc32f9071039a3e841c086df10d21f4c42f883f0f7a19bc3248f2f0d0a125c8618a5a82f3138436086df10ba417c0c892611faa05e20d1c331065e13342738a06819b177c565833c804b31f482b4007803e008c17382b7000e00942a786c10dbe21a43e98a1123ba27e2012c2b7004a1b0400f80230dbe21a43e98b4323ba2b42003c1a3056e0b9c00380250d82007c01186df10be1ffc2ad866b03de0f94330919524822b845a690c70702314c58d86f90582430c140871310b601cc0a0917b07fe03343ad840d0e190f9636083a9909a1d7a0a1c0230285068e011801f004a0b9c15b904d03461c0c6f141a38d821d7c0d18a0c856f0b9c01286c1003e008c36f88690fa6217c3de83a903c219b479782b7017a0f942a78a3887cb1b0436f885f0f7a19b443487d303c20f9215bc6c100461b7c42f87bd0cda21a43e981e11e5e1ffc15b80bd17f10ade0f082b72186300a1d4c2e7004a1b0400f80230dbe217c1d487030dfe12b44b08143094112b633786c10dbe21a43e9885f0f7a258454b8143039a0f967978bf887530b9c012801f00460ea4256865f07ca361a256c6c10dbe217442f86b3092e29ac5228a8087531b046b683f10ebd0b9e0d08006819b1b0401186df10be20440668dbd21fa46845ab40cd8d82008c8ca90510ebd001e011801f004a033400382e71bbe2f2c00f42e78cd61b0436f88690fa6217c3ff87bd03c23cbc05e8a2d17f2300c15bc1e1056d02f60f090c2800f001c01180bd0e061bfc4cf82e713e6153c2a58acb14150b9e1738c2f159a2b2c59d42e793e22b2c50240bd8d82008c36f885d20be068c50680bd0ebd068e36086df10ba217c359865f024a0d5419884cd148a281a003c0230cde001c0d186c10dbe21a43e9885f0f7a267c5168a97052f073479741a38d82008c36f885d20be217c14b82e70ebe0ea40d18c5317fd068e23f84ad0d821acc0d143a998a62fd214bc6c10dbe217442f86b30cbe0d543c78a450f15001e3608023000e267c0a1c9b3152d001e160866f0d82008c36f8867104e217c3ff88692186073454b814307521d7c6c38d7719a631d414b926908c6444c1338381000e33aa1d4c6c1152e1b7c42f83358e0225820a1cd6d14ba0cc41aa40cd804a007c01180cd112e050a182c6f709690bb633582d70d5a0b1416185ed072e0eac01a41438046007c01280cd05421b0436f885f0f7a1acc0a1875f0cc2465458d82ed1329050e15086c100461b7c42e905f0e020ca4197814317c9033636086df10ce209c42f883f1022) (q (ReplayFast.packedGroup 6 0x8c3c48065061609fa051c2dd051a07940ee81e10616003436d85e70bca18e40d481ad014645b407c81f903721c2421f41b9801a1b6c27487a703c217942f390950a86008c0dc8b8f05cd07e60d480a3035a066418581f91ca503e616e800d0db606b427487a7051a17942f381e1004603e46be85430d7606e4173cae10e3e376a16ec00d05631b6c952428d8616003401186db241e06b44da427f80461b6c4d841f98192035422b843d116e07e46e886110e12155401881650b6103e631d81e1136e03540d680f884b3252c1bc81dd0759086e88c825304ca003c7894001807600e4000406980d2137a0e9c6ab0d422ca20e2c0d511a906462688e65200a0f347fc4149a4ea0712006c1ad001902de2a7854714ed0036185800d0a3e13a46e180b71926342c5438cdd197e15ac36285f7200e2a9484990010292344c0d382bd10ea0ccc5b7414988fe1a6c1c283ca801b499c8b684e10e3a0c2c006895d0c56184c0c8814903320dac16a82d90352086c35786ad039a1eec789828d243a47143438d650a8203240ef8a5905960dfc1c08c89195a096467f4149a1de052400641c5999a15cc0e9419186161c740c8819906d60b5416c821b0d5e1ab43dd8f13051a48748e2854124ea3f8a0c8d0ef0293099490c830b0d9e0b5435786a90d5a0712006c00d09660c2c7148ffb1a0a33341d78c88801b43bc18581490e3a0c2c37686370c3e04e416a82d9032e1abc35682c50e1a17942f381e122ae064413f800d07e649b41e08e5884ff31cc5ca8beb11f22cca132c0d523750966450867918d10466633811904423462111c6cd1e8d088628e926683930524377411998ce046468c41a7857a437a08cc1190a2a273208cc30b24720c2c08c926482931a8c16a41199922046428d801f0c26438438e90ef1a0e2a1466c8af31a1e32f461083851bee200c3fe8833101e22348108b6b0f1a33d208cd16d19222a14315851b0e3a0c2c87782d505b2187c35786a90d5a0b142f381e50bca0784447870d0e26358c1b68191001a341c4f189e117a634545798cbd16d63084233846503d63bf47c090e30232044c111822119ea05247a7419188320dfa0a5ce87131a31ca09acca50a92298a097ca3d0a9230ca066c9e91942152452e4025912209d414381c8800f001c0128bd280cf07342ee4025804a001c0338134804b001c0128023025e0af413690b10b69019e00b8025800e009403380cd026b04bc5d2854f144904be0d08024819b150c28788ff09f212f41c081a10bde235c4ba8a371752152450e4067800e008c03387e70b69019e012800700ce2e1419881a11445019e3808025000e008c2df81a1052e0b0435d8c2320e100960338025000e005c4b740b1944215245da4067804a1c0c003802300ce033405885890e66009400380b115620a8409a80230db62bf45b988fb03a20a7c0a540cd8046001c0128067019a1624097854b1602322c54e412f95fa322c54c40cd8046001c371885f004a019c37f8703019a321c27d8c8b13dd03363bb87a5105e4964150826505ae073490d8b85153e2c0c12c8b7880cf019c0588ab10b121aec0c840b18622235c81d40678a861b8c066885f016220bc6438067139e0e0434540cd8dc6217c41f882f0dfe2ac42c485bf151e2fb44e74025800e008c36d8025002e0af40d380cd171a39545d086bd0ebe198413f40cd800e008c01282bd034e42c44734025819a00940038023025e20a40a14135970613c45bf412f804a001c01186e311ce21a432f87d306a22e12066c025000e008c18888d720761b8c47388670cbe2df44138bbf175a02c42c68a22804b001c01186db0e02069c09a802502862e645c682b109e22e0c48f8331065228845bb80cd041e430c872812f0d7a076449a8ba085631c045bf891306620ca450d8b73019a083c86190e5025e46440ec8934804b1b8c42f882f004a2e0c5df8329243626cc5bb40258dc6217c41782b1004a0a5c16082dd0662277451142dd858227745c240258cde2c84012869103222e145db832921762de2158cb7f173e0ca490d89b316e5069e0d3826c826b0c4438080b102690a5e50a8af484ff22e4580426d93fa2bea09ac007004604d450a8331218628745108a23039a0dd209acb8111ae04d20d3c2a11855050e7a88b9e803f20c42a5854f14f5001e00f80070d82008c0a186df10d21f4c660401f800e007c0a18a850d82008c0bcc6df02cf21a43e98578803f001c360802302861b7c42f87bd0ac602840bb814102ce339400f87011bc5007e15e80b10342219c413885f105e008c00f81a704da306460a84f10a9605e476690d484db0af40d08563014205dc6c08023041e055c86182c1039a0764009803508c60d5c0bc8cfd22c6340a0bcc4f11add007e2b180a102ee19bc433882704da05e485d8c01003e30520bcc2bd014219bc42f8811105e218401182b104fe009424082f902f109fe670801f198909b664c8cab04da13ac88941a7a1d632cc0d38bf684db2fdc0ad8ca2834f43ac4bc86f921860b0410781cd03b2458c4588c1d197105e667e890f0c2e0ca41608c148287001c633401f88fe295a003c01f04da001c011884d084d001e0d080070286069c136801f02f20a8436080230dbe217c3de8cf282f30a8413f866121320cf458d41438d82007c01186df10be) (ReplayFast.packedGroup 6 0xd0c2e484551e01019e8f58867104e217c4178bf909e2019c19c82a5092a19c44eb8c0287b347ac433882710be20bc5688ab309e2019c2ac420795d60f6460b41ed8476375c10381ec87b3156439c85cb1a0909ee8f58867104e217c4178bc504f6019c270910f192909ee19c82a5092a19c44eb8bb080cf1aac2dd86ad04f60b5c1c08066842b155491585b523d6217c69285d50b1a0d8c54a821509c245041ec42158aaa10442da86670c7a47ac433882705fa17241e5815f042a0256214810906720a9411f892b012a260210ac6ab0ba2174c13d8215073e24a22e4d1eb10ba1ecc42f87bd0d760d0c18a82b90e7208bc17145c18b8215142a48a7c8b83338c2a68a748b732d7c2a68a108b6721ec55945b18a8a287a2cfd1eb10ba417c35d8bbb117e2f122c6d1eb10be3494583456fa3fa2c4a19cc2a520e619c419c4559a3d6217c3de8343133a0c522a9c48f254d150611d90750cfe317a179ca4305e634721f1c66904760f8a298ca2f14c114661ff897e806f0b3401b413da0be1ecc09e45178ce21f144448ec08a271b645a445118b9624ba273c28f2539072e3068ad0806f174c0e5401d803a00da062c01b0189124633284e6832f17440cb40cf8922033a26fc69f0a2105f63bb897a82bb25648a341518e160542059c17d01650316062815c83ab137c0ea4215842a07b2273c0d510fd03ae0758940864b1acc27389de812f19a42458285012e020404e8325066e1eb4356816302ae4212280c03112a10c9611d826b064a378422f896489f719a411d8ddd0ef2260400244ed95822d92274cb030e722c5a26fc083010e14f2047c0df011d1346338903483ef07dc00244cda1d631ea1a4c411054a155408f846b08c2034c1a442a784760a9a101cf6f1f1a080c7df413f827e060c095442988220a9423588d908b610a21f9c2bd07e50ace14582b287e71824861866b07e600341ce830b22590fce25d800705460fcc16b44bd88fa356a25dd2ab04fe001a25cc613103e008a0bac6f502e912de5af854b168512a62548af6851b0a3457944ada5561c3408b423392620e3c11944a9928e31aa252d02504861f8a251c2c1064e1de44ac44a18652442a1d1c8e707461d7a24bc6c10572491a249cc17065a29f2233cbfd065a299a10dc1d1043507f60fe888f2525119666a8cb688af231408b443f86d6312c3af442f8742212a0d4c289035110b63098751004508ce337870b1ba624c43c98233113a1a3a203cd190cbe344a1f9c66b0d5a0b2c1d585ec862f0c5c60b42f59002411201ec03d05e90986130808502c6183c01a43f188c211aa09ac1350a9e151c53a43e58a4e40fc2408c9687bf344451243d986c6198c2788b428797306c3318b1a878b339416e904487471af43608ba0872f305c2a58bf8870f2f842a58bda86eb49bc671854719590dae596866318c10bf68ec856f05f90b7610f814107b10ade16e8b2f05ba0ada121c0d104861de21b4c15b188a246a07cc0f916dd0d562b18258866b0d5419a43638cc62d7a1adc5cb089a471c32c427784ee12ea1abc66314210d56195832f17d10cf606a8efe866b2c741948b2e85f3389c65e42f198d60ca461242ed90b20bc47a2883309450a8e2e882a3032d0ba62de85dc856f0cc450940b7816e329c2a48a64825f0adc09742658cce35a4132865285cf145425b870f0ddd0b76199832f149509de35581f50d71096637a8aae84a70b0416582a30371086e35a8f1483731ab40cb82ca83671e6c2aa922b0069065e2078d688323297c1998b3e81f3198c689400d8372003200cc2d903be22da006c19f035a0c2c0cb800d21c20062016c83905b900668b6860d00320ba41858639217e00b402b81e521ca09dc034800d01f21e8c729402d8c1a006418590e505aa0b2c3cd802d01f3003484082e6805b183400c82e90c7242fc447830b21ca0b5416287eb05960b0c0f3866f005a1bcc13b86ad00d20f7c12c84e113221e6c0e6800d01f21324235846105cd00b6185800d0c7200b40d982e681f3296457b80f90d760a3454b8ddb13ea0cb4556402d8616064200cc019005a02ec064870b04a649243a9863b075a086a174c30b05aa0c2c85f800d0d5a0b1416080910c76179c38692110f36101c00681990b160b9e16a86af0d4624e216ec6f50b960ac2117c1b7045d0ac6244835700690aae07e842e851b197c577400d833e183400640a3814638ca13fc70b04a50646872819104ed06e618581b8801b42fc436800c83531a04130400d801a42fa051cf91079a3e52006d1fd001900160028654801b0c2c00681a901450996149824084c3195432b808702c5086e034827683530c3491c400d86160034051d2a50145003638e8261061a0dac00686f503524aac0ee81e10bc617943f990950caa196422f842c8353098400686370b961c74186836b035245b4876826504361ee433481df078a196420782ca84c3003407a91c904fe098431d427f83c209fa130c0f506c60664130427f9aca421a130d16d21da1eec35682611aca421c789863684c319a40f082610caa18dc043867d0555094618692bb120107e61338326837321b416c41199eca3b3c1288f8081f327dc550400d86160b64436800d0616028e8b681991ece04fa006c2b1001a0d2c08c400d86160b64436830b05b2003414682dd0146))))) (q (q (q (ReplayFast.packedGroup 6 0xd841608540812b0514250408186621b6c2ea92510b9631dc40d80eb0096027c657888106c2153c0f68d2509d9015636d801f000e02c404082c10a82172c2ea91eb10be217482f805509460a3c04a872104b2150c09780c51d8243d409286711e220d3417983630a2503168f588610d7610fc1798fa51591025600f80b10baa001c04082c10a820154251823d23d6217482f885f105e199c41c81cb1d8219c400181ab0816066c06b40558b96199c41c86f50db615542088339024211340af86a1091e1c8404a847300a902c600f80070102172c36d86670dea47ac42f885d1022417c062815d0e4202c4374859f03ea068c3c78aed02760cb45ef848104f507d62ac83d9040d02c60ae80c5003e001c04085cb0baa0bdc058855920060f2c2da415d818a47ac42e905f003e001c04085cb03ea057414b821506620ca476090f5145619c42738f10842b007c0ae81f5018a001c04085cb06863c04338929d051e3c445e7878b065a15cc520415d803e001c04085cb02ba15646f18be682bb007c0ae41f5818a007c00380810b96175417b81f50ab20f2c2da81351e0213e45158549181d07d606283df025d031600f80070102172c7d582a481031b6c00f80070cce1bd406280810e42425c0fa82c11bae08ec010833d1a3e195c14584250e55020600f8007018a1aec36f885d20be217c408882f0cce156c0fa82c11bae07b411d8081210a0f8c19e8d1f0cae07340ec81df028217741ff907107021c0413b842718a236f461e41f5803e414c0fa8de3003e31945f38739157d07d600f829702bb109c5c440c5803e213400f80070db6031439082590a8604bc09086bb0baa378c21f412f803e09b42c640b181621632062c01f0baa031409782c10336057489f41cb8baa128c00f8007047e09b42c686ff03ea204a097c12f003e0bdc6f1801f05ee03141ef858c825f031400f86bb0dbe217c41785d5000e0dac0e584a3047e07d409783a883eb1c2c2ad90c30a1e29342f041cb85ee1d7c524854918a103162ad801f000e199c062842883470a5c1988329040240c4519418da0be012a075d1410a16063204fc3c50a2e0a92040c23b09160a140cb8081013e224c47e833d01d504ee5209031142d031678086ab254d019e04f83ac80973b0429190f4804308ec62f401f8db6175400f80210c46008c00689230d7631dc4fc925115d6172c2a680670dc2217c4ad84ed00960854045c5b315c5019e57584f10395012e2e586670aaa07b41cd84110f3611340018109047200d40628981113a2fba00fc60d03ea007c8f5885f105e486c0e6824b0116271c8f5885f105e486c35d8fa1009620fc6e7865f10ce209c35a81ad1722211c8b2849312762acc5fc85df09e2073c1c1852105fa019c0d1408b803e00348f5885f105e486c0e688650b7e20ec4fc8a250a522a0c04590c31471022e53191eb10be1aec35a82b90842125c192847d023a0ab45354067890a1ca493d813a803f07d403381ad003e183404542338e16003433782cb04fd022e0458d07197a410c67a408b8e160034337878d0596022c5ce839f04660d7487242cb8e160b04006847108ee0cdc3c98c6c803f019c0fa8357035a0b2c125860d23d6219c413801f1a0e32f427882fd18420cb42e48af2859717540d682cb065a47f45bd435780ce2a12165cbc30fce15342da427f81162e720fac06723d6217c41786b50baa41340fa82cb04fe486c0e681ad23d6217c2dc9165138e2c6a13fc1f50596019c2ea904d23d61ad442f885d23fa2c64507916924b609fa165c00d03ea1754033904d23d6217c35d86b50666256c954925b0a920b2c5448ad115c60f5c57542cba3d6217c2ea8067209a07d4199925b0d6a4aa44ad800d035a40cc4638caa84ff2c645aa8b05067e2d020faca1100ce2a1435d8a8913f1019e8f5885f105e019c380835708ce019c202832d0e02248c006827f0596199c0fa883909a107d62338067080a0cb43808923001a09fc16581f509a308542ef446780ce1c048f5885f105e119c2dd86ad09a1119e0338405065a1c04491800d04fe0b2c381866723d6217c40884ff1072085460383430ce236ac94e83ff051e3c44782846689ff248c0fa8c17042b0b0410a4405880a019c3808923001a09fc16591eb10ba417c35d88bf14e910164918a7c859747ac42f882f0aaa48ac0f6879b07360b2c20285bb09a3308c2ed440582120ce411c892a8737027c1cf89a284ff248c03391eb10c209fc1cd8333065a10147d2856e880b248c8fe8b14873747ac4308a7d1f4a29d213fc27f001a248c033870123d6217c41784110aaa0e6c199832d16be0d5c19c82a5092a19c44eb8b1102be02521cdc92323d6217c4178a7d06ae0ce415284950ce2275c53543578b761ab420285da84f749cc268897e812b15543338094842b08ec6ec87ad230a0cda033c923001a019c10a85c0816302c42a685b0842b2e440c6c4110cce123c6a5839b0eb247040c684fe80cf0034491866723d6217c69285b500ce167c13d83570ba2177c38582148bbf18341ec45d1a3d621743d9905f0d760ae42ac903105c6172c57181eb19e10f6635d8c0f17f215a47f743578baa0d5c5ab887b23fa0f2a13dc66716be271410382158476375c8c289c1066d019e10a827b03da081c46391eb10be349431e83d900ce) (ReplayFast.packedGroup 6 0x11a460587f717aa46cc352824b049e05720a7cf9d044e03dc7ca81a908921fe43a080ef029d00f67198bd5007a3d9213dc7970edd09d60748ece84db38cc01c805b1f0a03dc7ca844703520364060808f08d2302c125824f0fea2f547c08723238e3d3c18f8f8c844f03d47c241d5827238ca0d4c0f701de028a099c1331e6105761e38f80829f1dd47194129863e3e02081c4d31e6102be057810304d902be0ae80af0252089c13a8c6f053e2c2a094c129029d05765c880af049604a4150839682a30abc1878fbe82532e44057824b025204f41ba412984ea05440d48275020602bc381815d05ba0e94363827b053e31bc094909a8353040c13a82db068207540ae82dd057633940a082750206057436385d50cce02bc1258b910a861c0c13d829f03a20abc84d8f6d0ce20bac0d442bb8206057405787bd0f96477413d41d584ea05460a884110cce1c0c0ea867113aa195c2b2821f21ea446c18a415184ea040c057838702a24774912804a84eb26fc4b7426193fe3dcc464420388220d8a0a8caab0a962aa20a7ccbd0a96341a057c0af0207067c5c840b1861a180400640af820612dc05889bf03462e443378305015d02c615e814f17820e944df80b1000d053e65b854b1a0102c65c880b10b122f640258c1311021ef41e24103820612da09ec0b10541040e1ba82bd07562c2c1fe8b910a8648ac1bd81510dfe09b41cb81030a96098465e85bf027a09d41bb8836827b152c2a1922b0c32189465d813d05760c3c00c410387fa09b45c8854324560dec0a88397057214840b686fd0e0632b436382611a0e16fc101905f237a1cb438b8719062e040c23f8677029d098605081590cde20d40ea81df03b219c413043fd9722150c915896f06f702840ac86f70da6116415f830303b20dec00c840d177109d62ed85d9039a09d21d5ccb50a9633fa16eca1907f9075636387030e2e22043de831505ba4732039c70d081a01ca076cf2301da1714084823f07560752202c63100190fee35b907a83f3083c16081571b9607e428043f19b524a5a002c6691bb208ec356800487c705843f543d98042376414c85f887973f8c7ed84c11fc10eb6436813705b10d961608c5e869b0b041a6433f89620eb2173c6bd13ca3c82153c5210b0907de17f90e4833b14240fb419387060b9a0c6c71b20b9052e40f875100ae19940ee8091005900fe0c68a5303420634529813d192632240a582a7033a052c09e8c93137e064c0118665031a294c19f8beb007e0034390433f827a324c77a885d029632244df8b9507b21cec19f83f0829732240ce8613027a324c4df819300461d441c08c730296152c77a885f10ba1ffc82f837d095612f464042a789d613320cec2a7027a324c1b2832f16660ea40ce4365827a269a0cec9bf0325063609e8c93001a30b41988427027a324c35d8ac5001a30b41988613137e008c4c88baf07522ccc14f909b0ce2182c1479086827b0a9c09e8c7b07c6322487783cb17d504f60c68a5307c6322409e8c8d0d6a43ac8708c73185a152c0ce8b3306ca0cbc931907a833b0634529824b137e438405090ef061e06741a082d9017225aa0c6c00d185a06344df8b94831b0f8c644854d027a323435a85a50af21a4c2b487c9083e063464043f18ad232021f1c51b0e3604f418790c10dde0f7e367863687b30ca4153439b861e039a153c00d185904f6850813c84071f24676413d861e2e548778beb057200341a082a718f6080c3e4905f027a475c7f0851b1911080e562800d185a43bc1a08beb061e44844ff829b04050a9e56290ef001a0d045ca830f0da2142486b839b191d045e33685c5054e045a101cb3303c219b48f981fd04050f5e363888305c50f2e83191d6875307841f9439b83d607f47c643838d5e43b20f1c2f718c1076e5ab829f15c500d60f181db00690006000806e86d71ac40df810b12950d2631585ea8133026405842058aaa199c1a4842882bf4214356811e8133155c37b86670822081448d815f0d56168404c43639a6e12448e34361873a045c2e28e550cd611ac69b8641018611c4097843700a610c20fbc6d10de1070690a81f703810d76147860a86af0f041c442138ed2454c26384510426075a1a6c3210516317a0b2c24302ca40921a1c66b20d10ce622d8688864b3e442288f9885fb3bb48f7827285ef2bbc14f8b6485e711742c542ed8cd6171421442cb88ea19ac1ce83fb21390ab637a86650ab90a5e2aa841123f509fe206827e850f171415242858bee221a13fc49b0d1e15546cb853884f709ec566854715b509ee2a28a8c84eb09d44488381050e35c44b84277a1fe1474006426d98b2152c61e42678d6a0bb211cc6631529086e33987aa842b29543d7406d80a601b20aecccf02b9083637a8510835f1bd40d742078abe065c1ca840f04ce10f20fac5cb13023c720d1c1a30342007a04cc6672152194c6b480990e49072e1f886528347056c00386670dea007c36d84b482eb103c01a415d9866151461a40b1840a1aac058415b833e007a09dc4771ef904be333840b08b622a2034c63300d1048635c817481d713248c6823f00690316205833681631bd42b18411054a246c0ad815f04190206331821a80ab0514341401f8db6175400f800700aa188c63b925108de27e40408ae30a92266c33184ed012a)) (q (ReplayFast.packedGroup 6 0x1c41de803d0ed64224201863d0be2011c7c684611a11011e7c880011f260dcc2258f3100e20ef401e876b2112100c3398f9c807b00047c98f911e6201c484f83bf06e6112c0288efd01fa018403f803d0246075c32282db1f323d3c7c680b91eca011c03584030fde1ca40da8dbb1f0101ae01e80830e62000403540719dfa03f40008f9306e6112c01e87e10fca422485b84030246075c32282db1f323d3c7c680830e6201ae6dd898680a33cc47c880011f263bf4719803b00a201c4035909e80e3014477e8e3300763cc407e80011f263e441b9844b00c201fc1df80a307a20f4c7cb8f9b048a3e743f68f9902fe075c00a876b0ee606c484487e908060ef431e89870cea364407080db1f0a3b3c131910680a338cc7988f91097e131c2628f991f2e061c2d380511b2e028a028cefd007600047c98f91089601447ca80e3232e01ba035c7e50fd242dc3a380a51a91016e041803d04f2035c22d8f9d050604a47c640438fba1d9a008d08f1f1d003e327814680030004767841d1f2a3e4403a8043088a01d4008808f001e3e3c0388e331f3e1cf43b4874101c6016c01e81d71f32169c03581f31e9e09e403d817b22e5023e77e80fd008501c609c80748023003c7c7807500221cf47cf81d4802312fc0078f8f22a61e447c8400180ea04e400880891c66036c71984bf001e3e3c03a8efd1f222144000873d22a61da46a380b5064a35240814011801e01d409c885100ea003c77e80111e9e05bc09c8e331f1e012406c401180f201d477e81311e6203f40388f9902fe004446e82791f220c94263808f1b21004603a81311e6201c47cc8efd01fa003c7c78f951f220f0422281d7098e1dcc3f48d46801f01d477e84231d9e003c7c884171f2a004406f816f1e9e04e471980a300021cf40988f31042601c47cc40759dfa01d47678f97083a108c7ca8f8f017e38cc7cf873f0fb2423c7c840bf80ea3b3c2118f8f083a3e547cb8efd1f22423c3eb9153219203a203acf971dfa02fc71980db00ea3d3c0b782ef01de004203ac0bf1c663e5c7c883d10eea1d0c406873f0fb21cf48a983ff00ea3e6477e85350186105c3a58f8f097e129c1b78f5f077213dc1c684530c2a0b9a061c3ff017e01d47cc85351c663e5c7c883d108ba036c7ca801102da041485980c31e6102fe7cb8f9102023e3c20b8f95079202fa080cf911f2e04b479883c31f220dbc77e84a7008213140808f5f016a0aaa080c4a70082250a07bd10d21721d7205fcf911f2e3bf47ca801101be05b40b78f4f025a3cc406185871f32165405f40c38b2202fc7cc85350b5a0ad42d1803104b242ba05fc445042611b203ace3301b601d2047c0db03a901d67cb8f931dfa38cc01d80751f2a0f842ca844710c501d67cb8e3300ea3bf401d803d1b0a107420c841708363b3c7c783db01b205b40b78f4f1b2642547c640759f2e38cc23a8417017e3e3a022d2a100dd004600880a3002203dc71940119f2a004401e804500ae01d47c883ed011e3e5a022cefd0186011407e80e88187030c7198efd008a03f47988f9510d60f840988f968187092c044803d01862cdc08c40459f2a3bf406f80410dad00467ca8efd00823e3c4c48cdb1c661d343b1801107aa0112008cf951f1e336c3a68763131238cc77e8041002201167cb81151dfa03f4099401199b61d343b180df094e3484008804481ef3bf402080d881d304b4798408f888a3bf402083c9011d030e7198f651f0a2f542d4400f81d2030c0078e3281873e4407b80df1dfa0104061806e801f108c76780df06f23e442228139025a12fc043803d1e62137480a845d03e609e47b58f4f1f1a18a43dc800f231903de2318f910792028c07ac1391f2d03be20b8f8e81d3105c7ca40d98eea036c69740c38e8e1fec1c440bf87b600fa05dc3d125421dd2047c0df0fe20232021c1311e6100f604780bb018603043d48f85017e1d5c76780ef1c6606a43ba873f236600f406081010086092c1278f651f0206f41608240807b09d406c8f8f0176030c04780c10f523e140778e33007a3e5c0d480f71f2a1dd4080873d0e8e092c12a824f0faa1fec7b28f8110e637447ce863d0c9e0dc47c940d98176030c04780c10f523e140778e33007a3e5c0d480f71f2a1dd408087470496095412787fb1eca3e0443980570d0237447ce85e70c9e053c2218f92807b03bc0748ecf01ee3e547c88445011e06a406180bf018202ec6c28e330b4e1ea47c2814f007a03647c780f51f262a4c2c584bf0a4223ca06cc0c301ee3e5406c83570ff2467454984bf0f2100f67c28f65007a47e402140f586f20fac2d380570bce3dc419f8a930b0e134c267817c811f023c07a8f90829f06a407b8f9501b2465c13d40f59f32053c7c980bf0182030c07b8f950eae3b3c03c80ef1c66016c07a8f85035205741258255049e3d947c083c71f3a15c40b4415d817e030406180f71f2a1d5c76780ef1c66111c0d480d90fe21a920a7c0f71f2a03d47c280bf0182030c3ab8ecf01de38cc22381a906e6053c352874d0e9246743ea909f0ace10020a7c0f71f2a06a406c80c1049609541278f651f02374431e84030faa48ba047c0f71f2a3e6422381a901d23b3c07780f51c663e1401c814f1f2609b4047829d1815053e0778e33007203d47c2814f01ee3e5422381a901b2) (ReplayFast.packedGroup 6 0x5de03d807d02ee270c0be8953127a155c8a483190d8a26620bdcd3b0bea082c2d74177938605f42b58557229226620acc29f00b1009603f802500f20284877807d1daa3c247744025804a02843a290ef02b247c44b641598142064a012c15921de009405081770da21b4c1a081a50312061a0bbd0ef004a05dc77681a5231616740bd86f50f610696050807b00f23b1a0c0c3031d8905de0508563030205da0c3c0791dd63b9c75f84c7131615a44c24159830e009487780a105e642b403f80791a820eec832918b0a6600bc358858b00f201fc03e8ed501aa1184124815913b5064e03c807d1da505666cf81fb1da100960508b3d0cde02840ac815505fa009403f807908223ba20acc55702ed009603b86f702b219bc115815505fa064c29b840d00321b9401281bf1305064e03f80791dd1060e03d807f00fa25344d08c17195a3a5c89a41038206276a0bec07b00fe01f44a9893d135a1f0c89a417b9d1e3bbc83241759ac6091c16182d682df2394363831882d324b44858ab7118505764af869c82b703644f5414f8cd61bd425a414b8582062a0a3c2c107b101d62758074819345b40ad4087937e007a042c085010e031c064924480af021c0ba404f80ae013c1fc413f8b7a1864040413d834e101a09cc28f114a09c2099c49916a104a601f84f5025104c64df8006825706b400341299fda00fa092c1e105a5048e194887881ef1cd481c40e78512065206fd16707be063204fc6a12249016604c8af700b243bc55940598626026457b830f00b22bac06f8abf011a27e4198854d011600fc04f8aa311be0b6487681cd0d5e1a8c162819315a21adc27780e715de0e141338239051a077c14b81b915c6087c17a837c81cf027c55182b900b22bac04689f90a9a237c0f081e5152a094c9058af2811b026457b808d061e0b543578a6c811b037c04f809915ee0c3c872808b007e01645758ad109de0d040468fe10a122b5a045c0df157e027c551809915ee0164575830f01ee2b5c6fc8ad107224394463808b13f1037e04c8af701b31c74186800d0a3a072204fc09921422bda04cc09915ae01644168aea8133016457588df01322afc006830b0c1a45b4568815b15de0fcc36181e5116e171c1c9837f085a0ffc701840d15c5026604c89bf1545026602c8aeb05b60264270891709ea43a4246803f003e10bc577409980b22bac77a8fcd10d215942b487d315c615e44fc884f076e2aca02cc8df035a06844df8abf13f22a8c198809915ee1b0400f809f15de2b8c1f983a903ba079454a8b9315a201641a792330f9a15cc4308ad70dbe140c30983f701bd02664df81a113f206b404f80e715c62acc2a4839b15ae49f40a082c11d290106363804080e3026403840398072036204ece4d013900a601481f8823319bc10341058a8e35e2081c5c3069100ae92484ba803b00ac00e41018d5e1292076c70b0f8d039e04f8ae3034227e40a28549061e039c93e8ad6813f03b4559809f02022bda04fc1ad157e26fc55181a1003e001c57785c5013d03b60d089f911fe2b440d68abf0aa226fc551833102022bdc00f800715de0fcc0f08a9500b248cc2b280ec820306844fc88ff15a2153c35b81ad157e154437b83310e36146c1879127089e1bbc8b3865d0bca0734367861310ae2bbc7a58af081ef0c3c8d289190e1e039c57580bb15de1b4416d83bf069602fc05780f721ea169444089f9024a43bc54a834107de02844b540f78c5e2bc405d85650ad22b8c24a853907fe41cc1468f3315e503d640c88810bae3eb2078c9bf034503be0a28229226903a61578fd281bf184c4df80230c36052c4c840599546237c12584a9000e03a433181e30b8a037c309842d09721bac1c0803f0c363d0c27980dd10be01640ed40e99546092c254832f000e03a446f824b09520cbc30980070346078c2e2842d09721bac1c0803f0c3613cc06e8ba703b503a636086df10ba417c2da804b0a8e076a06fc24b09522a8c36086df10d21f4c8da40dd8822199c1ad855511b61bd40f2825305be17fc1f1853e8127024c04d84090675036e185800080b707f402d40cb8c564a42061c30f05b102fe187819281730e8405c40bb8c620c1a05cc62d0ea102d63398529110a3b02053c2091cad02960178c3e8147345c56c83af158d027619b8320812736c435792991255023e362856b0d6e46aa046c28523ad020e36483b3203901d606586e280e319ac37b82bd027a157400382c7034a3be2035c4791ef90186231876c80b707ac0004051813a09ca023c1fd00010116202825080830cbc14f909a807b426468340118616011a000c041007a3e440008f931dfa00447ca812d1c66028c01d80e300890046020803d00023e4c7c883731dfa04b4719813100763e5c05d83d11d9e029c21587d90021010601e8131008212fc028801b220204fa028c4bf007a060c880812b008f00a401888b6808304b401ecf911e62014401e84c501e900f60288efd1e6203f40008f931f220dcc225806100fe01c484f803d0ed642248d987950806148431e80471f3214947a7805b02da05cc7678041011a037404987271f0a092c0d88225220e3e0202dc18102fe3bf407e80011f26112c03f914702723e5c07b83c9079e3e3c7ca8f9b01e210ac02d8f8511763b3a023cf9100023e4c1b9844b1e62))) (q (q (ReplayFast.packedGroup 6 0x138430986db24a2173c68d876118e215cc47f8cea8273007c540412f85b6007c3608179150101860f580608243172c1ae918c82332944232410d84760b0419381412515042e0ab8162820b00340984103859a272207fc105207e326a07bc6130dd6186a07ac29f01ee4772079c41523b900260bf8008802b07ac1eb400980120052077c4611b05037637a82bf03ca07742f192ab0591033e15885c303cd02fe4478138815b23540e140ab857a0aba03ec3a700f902a63e28314813f0cf46c1409385721ad4363847f0ad6475c27180f5044501fe207836080fb1c6c286809f229901ee8a280be80f315a42b98baa8037006c008407783b63142038c1eb061e011a030c30b008d00d618680b1008d00c61e0803e805333ec57381eb177d003e3638d7480170cbc09f4009937e01c44608071006200a444087cb00c200d476090f50ce2002403b88e3236a22f2004c02910be003c82a87b500c218f40058009015a02a4055867b109245fc89881f11af60b8203bc00f0052217c79088d080e3003c01a802910be249c030885513b6172c01888810f963b048ee86711bba2412018c93d124e01ec03e8035001e1aec61d802910be1ed4030863d001602b40558fc718de05ec8f5402980e20b0401487a505ae073401a807900fa03bc482402980e2430c030807104760b043bc803101e6375c03b81d921ca01fc2b085f9005206bc14c810d024101fe038803103b20b04079800f07521e044df807e80e300c43de800f00ee033c1d4809300e2230c31180dd03b2077c35c81cd0f7a024c4178061001e01dc08c81a3086608341c082e913b5037600782d7057e068a067c0cf0f7a024c3d2803500f201c4474825f1185024e01a807b00fa024a067c7a5006a003c03c807d07e6073403888e9193e230a038c7bd00e10326333840b025e194a03fc035001e01dc0d188ab172637344dc407182d200d2018c97d0062204403d807f1b7a01c406480cf134a03c400740cf806a0d2c00786db00ee07640ef878d12561c8403085ad20e5032603f807b102236f43de803500fa032489a90c31265032603081ed019226ac2088555238247ec08582d6819300d41a5883480e300c41d4800e80632044030800f00ee01ec03f80c90b8a00c40e680cf1b7a03fc47b8555050e042414991c700e2037417640ff839a1e9401a807900fa03be197815904ad033e3d2803500f201f4478832f04ae0a7c46540c993a21e9401a8079120a097c02c4093a26a24da030c00f006a0d2c0984035806a01844a94035801e00d4032c0590d761b7c313842d073a00fa01ac953006a018600780c913a100d642e905f10be2044430800f00ee00d400683a907e607740f28061135a0b7c0328d5b1386241400786b313c60a845b888b280cb1be40324061801e01dc03d807f1b7a3e944be80ff138500d649e800f10be00d440887bd0f4a01ec03f807900fa0ea48ad81cd120a0cac18d825d0d321bfc330852d13c6080c4d64035801e0ea43de893d00c200d4472406180f601f4195831b0572249a01ac07b00fa0c72018c3f3001f003c0ad8952801f003c482805901260cc403d807900fa0a7c018825b0dfe05c43c287d123b900c63b287cf23b9003e01a800f0062024c0308cad134215240ad894d13d601ec03f807d0a2a033c60b913501de49f43df847d0d221a644c587b706321b444df856509b2492c48e40cfa1de27aa030c15b13d6127c8778182801f033c33489eb001e0182067c9eb0e36024c018807b00fe01f4081884510861f1440a8155019e05842a48dbd02ba0cc46d089d082bb27ac38d800f02ba056c374894482c300c40ad807b00fe01f44a489a5066244d46d089330a8616aa0aac07b00fe26a46de852f12ee13e44c94103963e033e4f5871b001e05741a1406182ba0f7201ac031001e01ec03f8035114e14ac0aa8817112a1f1403089eb0606439201ac03113d6056c01a8331129242840aa890c806b00c44f5815b0206252485090ef121a21ec496403182b6254c03d807d006a024c6e6877f237a44d401881ed1279024e00788b2806b00c433489eb001e057401a826f138500c64f1803102b6024c03d807d127a44d44a9409380fe01f43e088411b9e192c4ed89eb01962742030c00f02b601ec03e8899226a226a01ac71b138500c60ad895313d61554007815d0cde449c018849d093600d2018c16f00c227ac0ad807700f601e4017801b00620b3c0b089291c2644fc049818080c305bc2b289eb0aaa003c0ae866f224e018405780350aaa10340678395189213f413f4061801e01fc03e88b31386278c55d803506621e1c6d0882b13a201842cd416f93d61554007815d0cde449c7918539081a00d2081cfbd1b9900d64f5800f00ee01fc03e88b31386278c55d83310a9a1e0c6d0884113a2192c01a8102801f003c4f5416980f601f489a400f82b60684007415580f601fc29591e72061003e877800e804b0b041b4400fa142003c1a0807b00fe01e47b081731dd1003e012807b001e1594850815511d624b4486832b239a446c87a4155a142003c2b2802500f601f40aa816906321b1c493415580f601f40b788e8801f003c850830f068201f47d8400f801e00940ba400f804a05dc0c9800f138605540be400f8b3a1944771800f23a60a940c4918b0d621b440c3419382e6) (ReplayFast.packedGroup 6 0x33c06680db016e047487282d517ea02460488613092d02de36a84db016e137485f81c50e5d036e567804703d632c2066c6c10dc2219c4138599223e15940668008819f1b042788fef0aca03342b48008819b1b6c24a8e9920e6008c63140cb8db6007c0a18b9f177e2a7c35d8fef0aca15a400484951d322f2430e8c62818b007c0978b848187007c1a5812f0286288c0b38ef481771b6c0d0819f137e001c37a8667096902de270890924ad02c6272803e80b70b6c02d8d168157378411d86690cae46140624033890e1ebc2be88810282204428c815e803b00cc00e409d8ce20482044c01b0616003445b81b3071e08ca03ec1d923d1012e4df804a80ef08f404e40758aaa002202bcba314362dc457e404b80e2015c00b804a80af00fc3138058809701c41d481050056012c1f981e504a60b52025d1eb10ba417c42f87ff00e20fcc015810505a2003401f80570012012c61e84f306fa0e0403881050cca17142f483f303ba079437a802b0752003436d8639019e2e2462385730e75012e025805880af0fcc16f8d5a809701c41f9810505a247ac42e905f10be20441f981dd03ca0ea40798b07168643d4760804b0ce20024320857307fe015c5a68dbd0932049a038c1a3004b01c400680070dea1b6c4c880250cd201d40228d7f06be16dc3904075800e051c022402580ea003436d899123d621a43e98025145201da012c00d0db62644022800d000e01c401290eb034204a45618fcc80eb003436d899100e22e1409781a121d6315403a8c4280e3003400386db007e26440228071187a2e1455e84f30d8247ac42e87b300fa051c6418be30ce20ae45b682e318ba07a40a6407d90ba1ecc42f87bd09e62af45c28007190619c403e8be314520c545b6821f049a317203ec007004a002482181a118a901de17b834e80e301dc00686db007e26446f1807080ef01dc197800d0db6001c4c88045161a28a40128009208606845ad40778652003436d803f000e2644022814706822fd4279899680e301140038b9f153e47ac27988690fa6320c8ee83510ce22c0c19485f916f1011609786bb144605e45c2400980e231440048ceb008a0c3c1a589bf21de0d0406180ab03c201dc7df4009937e01f4022800921de2dd2004c9bf00fa02c418980090d6a17541a58a9b06822bfc331829f03a227fc2c987cb0a861e9412f82af0112039c7b640b1862602c203ec34b05b6011403e8341016e01dc0a840b7808a43bc058c0090142158c05882c5032902c6876804480fb43bc022ccf9008a01c40984045816217140388cf918a2016403e8b57065e47743e68861008a47ac01f86130dd502c64df863d00e233e40048c5100b233ac5dd86230d821b7c42f885d10d21ef482f87b30fa63b0487a91dd08aa2d5c0a38c0f0e7241141178fc6810f0d9c44f407d875233e2038c19f001100d6163833b06420c8c11e815301ad004619b80ec801302dc18780b70012163c05b830f00220164678805b1775004685080b68013004467c803f00e2002401a84ef061e037c671403580f63292004c07b194a016453a803f00fa003401a80b118a21b1c2a78625070a3e9c2bc87cb0f9a20bc3ff87b71bee12bc255811102261a5434c84830bba0b948e181cf001101f603d8071006a29bc066800d189a26fc5db8add0d6e1a4c2bc87cb0f9a1f243de87b720be3b048778c09062a2db40438ce680e3004467c89bf00fa032c02c8cf100e22eea05bc01119f101f60088cf900fa00d431884df017621c472a82cb21fa02bc6528cc719ea33c40a486b70d8a086a03ec01100b2036c03e8017016d01f602c80db0b8201f409a40db801a314400880db01ea005c65340f5937e2d5c5dd8ca5156e222c691850d0291036e5ab8011137e1adc67c866b006a164c8ee90fd0f9626bc5dd86f50b8a1ef40208ab70ce21324843821f062a303c08183dd02921b441408352802303d402c8011181e26fc00f8bbb19d61ce406d40f581ea00d401f800d008903d64df83a9003e33aa043c21f0cba19c431f86cb19d100460438ceb0022041401191eb10ba417c67a910301b739546784011802226fc00680db025e2eda06dc00d007e00d41d4804481730fa42fe404580b231440ed8627082a0d3a008c04501720fcc0ee81e506c2004402b40b987e607342e283a916ae01646288e5501ee33c407a80b1937e2eea022d0e523fa04bc1808bb6806b011401a8cea808b01140438cf8808b29d406c833118a100d601a820101620ea40f080b9065a29040228a7681732f7c0228c10816302c4504832d162502c61958333146100d653a811702020ccc1988b55164a07dc332800d15fe00d45ac83f3115e02c408480b91222272c59c838112aa2d1a058ca9103d6036a01ac33306622c9436d80b1006a042208bc10105820ea40f08125022e29cc67b8331061a313a080c139020229d41988cf9058204941868c508273040409c810914ea00d6199833116b22a445928277006a07ac57f413982720ccc1988b5901622c9209cca0914ee0cbc0588a40820318f416086f90d760fcc1d4802303ca07740b281010dbe217482f91030212461c008800682132d4c1998a708207174c017823f059a040c0848f18825f0b6c00f8c6105b604e41988fa705b604bc09c85790d821f2490387cd10c2415416d801f0aca)) (q (ReplayFast.packedGroup 6 0x3b2079c059000e3e8c03e402f8582216c0178243242500be01782cd218a06ec3bc921281db1de4909832681d70334364810521b5037e8fe81a10c09035e06f80f301ed004e0d080128143039c07586e680271c2c160866f0ac60284301820f1b96041c009812108e211dc076812501ae1dc4145896c824b1ee43bc4121801a43bc39040c5857a036c35a866f00fa012c06281a100a212d437a807719da02642a28ade8233203c82f85cb00a2024408c83ff0ca619c43d7411d8186421c05a411980a24104048411780ea03d407c4113877e0e2a037c3bf00dd04461df83b4807f0f3401f410b8c4a00fa084c3e1007d04161d7803e820714842c541018a424192004c53b001103e629e800881ef14fc00440f588220022079c413001103c62bf800881d7160400440e78b060022070c57b0011037e24d8008811f155c004407f892a002203bc6f7001101ae271806a804b0304012406980d200fa039c54b011d01ae2a5821480cb0c24075405b81aa21da026c9bf007900e602d804d11fe00e202dc0090a9201c2026c0190a9e01c201cc0710a9a0142011c00d007e008c026807f0b4a01ca011c4ef004600e403283310e6e37fa01cc4ef093e02bc363915c8047008c01c807721ea2adc440806b0ffe016c15e838501b5016e277849f015e12ac348915c8007000c02d40db8006344a067c0030279028e00180a2819b000c68b40cb8006251a064c003056d031600182f08187000c07c40bb80060cd205cc003095102de001856c816b000c86f40a58006409a04cc003080d025e00189ec8123000c66e408980062eca043c003180901fe0018c5a80fb000c6354077800627ea039c00314fd01c60018a8680d7000c509406580062e2a030c00316c1015e0018b2e80a3000c685404d80062f1a025c003184901160018b08807b000c5eb40398006292a01ac003169d00ae0018ad88047000c5134019800632fa008c0031a31001e0018b6e800b0c7c771400380060ea436d8005000e16440158720800f00640d080b6800b006400180070dea08aa001c011137e03c45e68011000603c468680230022001400c809901e2215439c88690fa647740cf8be2804700444df80050006026407884e916c500460028019000e4aac00882a3010e0d52008c0190342001c00c86db029d001600c80070096001495586650b8a0fcc00882ad008a077403f839d019201ac01a804c8023001c02580050db6006495585c50cca10e41ce80c902760044390400580320014011819f055d008e011802b833e0062011c0f100061b6c92891eb10ca1e6431a8005137e012c1df8019062605b4003863d01321a5c0f182c103163e2c16b81cd051208740118dd306ca3ebc14c8279036e08c48c6879f02c61d0411b87751db5008e3be80391db50016003823b0cd200640b6800301321b6c9288635010a47ac43287990046025c5a2800500a20b048428025021613ea002c1cd0476092c31e829b055209a410b821d000a0d643a78fb88047001c4df81470031006e2a98008803326fc02580070032008c1ce807f003612b2012c0d500ed008e00c83a90006008c5b480190006008c632809923ba1f344308064804700641f981cd0006001c2e286bb00960efc04c861d10aa219442e879910761ecc011802503d60864070802b053a08140048ad51f9615d405c8577114500ae00c83a91422026442a88690fa631fa012c023013200641d48b07053e2e22011c09900320fcc0e683a9193a2c1c00c83f3039a026464e885510d21f4c8ee8b888033000c0788d0d01e22f34001809900c204ba001c07101e226fc01280070db6235c00c802302323bd442f88110056279c001402b815e0ffc208800915860f92011c071137e03c40d681a1004500660388018804704bc5e64007826218340118071000d008e048807d015e008c015803d011223bc1d18a0316d100f6015809100fa001c04c83a9004647ac432885d10761ecc01e8b6b00ae2db4583403d804600f4610873917a500f68f58865107602bc330803d0745015e2948af8807b14a44b1402b800e0ea402b809100fa001c0118099054247ac42f803d0b9a0a840158023183e02d40398d04807b0a8405786b3108e00f492080738df2012c1f9804520860e740048deb014a01ca02bc09100fa02bc01180990d6632b48f5885f10ca20ec04482a100ae0be48ca8847032217ec2984091a2da04c2044c3a9000f012c46b80f10122001c0618089017606b417d40c38112008c06185b5012203c42a78a80818703c465a40bb81e22a0405780f1004616d41998b6481134134003c00701e2343a003c00700fb26fc0954007816e02444df80f1000e01f400490430c1a32d203ec00701e2009401191eb10be1ef43598a81179a153403e8c1b065a07bc8b2407d93a608cc160839f00fa022205bc0f119fd02464df819f000d01c672a804a80cf0fd4004404583ca0fca014c66f0876019c21a401f8a72002200cc9bf017600640cd81ab035a007c0978921000e011454f86130c3a07d45e440198032235c03840198176030c062830b003e02dc00c8029008d006605d801f016e26ec03885070186031418580cb03321b540489257004e1374116872f23d20064108816a8123047487282d50122305a05bc0bb00e2141c06180c50616032c0cc801f015e) (q (ReplayFast.packedGroup 6 0x1114071804f00de233439e836d22a60442004c0d5018200441d6847b1cae04247ef4007800643b435686a30d5e001c04782d900ee159400f800906d63f6478380490aca05b400b917b1e6e03f408a913b1fb61dac0eb40178032000a003c00301aa03440088103002e007400a8fe30042001c00cc6d100310086023801d8006004c06a80c10022163c00283ad08f60d0472b801b9fbe00fc7ed4007800e07ac01640178006005c36880d101aa004408180198a120e0c26a401781a20354008810300f23f8c00ac01321ca0d02009c0d90005004600191450319003e8778340800f15cc2b48ad2800b43bc001c003002e001c00188d70009001e00780110026001a002c005132218ec80940118006235c4c88005001e02e431d80e8800f26fc1a040058022001c06f800f002a02ec4df81a1008a000c188800f00ae001405c92328023001c06f80db001e000c1888019019a0044623808704c200aa00cc003000e092c1cc9259003226fc3ef82d7003618ec0e9401b977a000a00cc8d70005004600188d70209001e01c80db001e000c46b80150192001c00d80110b7e006402c401b8186036c35a8003062202443628f03003646aa00cc10b0101005600a800311ae264200ac0150006235c31d4015802a033400780130006157c4df83411baa425c00e865b1eb21c8200ac00f002619bc00188d7062217c408289bf014602fc1a08b670111003e3068002800b0014030400b81a243ca002c56b0069000e002830b0006003c038832d21ca012a001c00323fa0012001c00b00a202bc00c86b7000a000c025800f00e21c14423886f0f8a2204407805500ea01cc04880210282473400a4021800a01fc004856521ea00568b6803c801f067c002400b835a001600180050072006403e86b70016004c091804a8017000c0028039003201c403e83310d6e0164065907a800b26fc017807d06260d040018005001602e415783f080170c4c0624005834202ba001c005001a000c0618019000a036c32f80110cba01f4009804b018a01c402c89bf0c7600f40058141028a045c2b2802301ea045c37a855b01ae1684014400b8e0222b4007809d01990016002800301b60064061804d01221b1423f80970cbe004437a86ff0cba1c04005807501ea00546df8475002642a4025809b057200846d58657019a087c054834480430ae437d865d0e0219c4760800f1102050442980f90b7603c43928658802b03d403a809100a2024c02580130156047c13586ab01de007a005c6f500160144049804b002600cc33880aa8017156c6df8013018a012c4b38070800b000c06d865f00221bd432e8701137e025c061803d000a002c2ad8dbf002601f4062804b012a01c2005c0030186006406d865f00221bd432e8051021a012c43d8071033e12d2002c07500fe03d403381af01ee03843908141000a08d402d86570d5a19c4012800f0095001603380e101ce01d444e80f500ce2fbc0504003802a002c001800500620af432e8021016900c6002804b00e2051402c807d000a012c15e800713fe1f2c3de8b9700990016009800480070054038800b057a00341ce8e550cba000c05a804b0042248c22b875100a2037443d803c802b002c32e80df057a00bc0188097019e0a8c156802100a215a4006808d113e395417f80cd007a0ae400a40218b8a1bd407a80671a6e09940e581c7004100c632e80cf0dea135a017c0df0095002e00580110cc20af4003400b8dfe19742e282bd0032024423f802f0ab6002c01885ed0ae6010433888cf1102204429383ff087a10d401b836280830af400c8091001615cc36285c50dfe197432983ff008203fa018c2bd0032024400586ff07020e7405892690ffa203c01883ff1e0900c637f8091070200641ce80b124d21ff482f82bd0016190433888ce80171bfc32e80f50062002c32080b107021b14338926911ea1ff2017c09100320af432e8051005e03d4320867100160e04035400b81ea19042e28659052601d42f6800b087a471c01bc0df00d900c607a8360805f1e740288019012211fc31e85d50dfe159c0178e55019a1b24018808309960ec401b92690ffa203c29383ff06c100de2b3847f0b32208c3ff881111c2149c02484030fb6044a018c809104a444a017c0510122159c3ce80190b8a1bfc32e851f006e0e046778639023220842cb8031005d00de02880910ace49a43fe811901d500be05282a7205900b62b98cd6804301fc14a4013937e00bc01680bd002608ec3348085006e122c0298197112600842a082990cae10742128423035e439439081370b6e0fe40344041902a448a01bc01304760d32017c02d1572004c159872a805b375c009c0bd0132004c01c80db0d6a01f434980708007037c001400b80ea03d421a4003805a00148b68059007a0c2c0014005805a0334160870b00721be406480b9055e00bc02c800700fa002c06d85c50cca0a040028441038200dc16440058622006435b807d000e0abc05c80cd0582052c01e81eb008241ec3388f87023a01940028291031e1264087402f819a004405a80b7096636dc906402d85821be407985c3052a122403f80ed005a00bc083402d85821994140823f0059041e05c80c900720c4405a801907f601f2079c03906221e8406191fd019203ca017c49900fe00bc4e340ed8582) (ReplayFast.packedGroup 4 0x3061e26fc00a8003001600240008cd7000a001c03d851d1fc2138c65d4007801600240088d0480030034003800b03fe000400280030a0a438407d80a7025a009c876400d81160012005c0030b1e001600380ad000a0eb472b800d000e000402c80a71ae2006a004c009000a001c2f881ff00023f9c1d68e570be23f6c01f83391fbd002600180070be207fc000800921c2002c87891331fcd002e001800921c201742f880090016001c0ff8fe70001002e00189190e0e141487086d1097e001c0ff800100be34fc344833901a60cf422f8fdf1fc23f747f18fbf1cd613542ca80e504fa04cc03f90e5016604047ab4009800617c4003800b001e499c0048689067a11841e54009801e002c0019267000e17c40ff800100223f9c0c7809f0011002e00185f10016147400180070022499c3448ccd06720cf42308fe30c9a3f82007c51d0005002e00180070be207fc0008fe70a3a000c9338185068d001e0018007000a088400740098002018c80784c3127d001600680050681001e008801312d2000c00890ed000e3f8c0058509001204b401340098006004400585091fc200240ce84bf1e0e0b640b680c71cae00ec7ed80171fbe0f9c7ec811b0086423a00bc00308c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32362 : (runProg 6 (evenMask 217) (s32362,get4 s32362 0) p32362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h90 h94 h99 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32362 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R Z7759 u28 28),(R u1 Z4 1)⟩,⟨Z969,Z4924,Z969,Z969⟩,⟨(R Z1893 u38 38),Z5555,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2643,(R (R Z6741 u74 74) u99 99),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R Z5684 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6866 u99 99),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5215,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2274,Z5841,Z2274,Z2274⟩,⟨(R u62 Z3192 62),(R (R Z7100 u74 74) u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4582,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨Z2438,Z6404,Z2438,Z2438⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3758,Z7810,(R u65 Z24 65)⟩,⟨Z1025,Z4959,Z1025,Z1025⟩,⟨(R u102 Z1956 102),(R (R Z5581 u56 56) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2680,(R Z6770 u31 31),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z293 102),Z4084,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1196,(R Z5098 u84 84),Z1196,Z1196⟩,⟨Z2141,Z5762,Z2141,Z2141⟩,⟨(R u121 Z2956 121),(R Z6887 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4348,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u94 94),Z5237,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7163 u74 74),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4623,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1752,Z5468,Z1752,Z1752⟩,⟨Z2482,Z6476,Z2482,Z2482⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z4983,Z1070,Z1070⟩,⟨Z1977,Z5618,Z1977,Z1977⟩,⟨Z2725,Z6815,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z321 71),(R Z4131 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5125 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z5789,Z2194,Z2194⟩,⟨(R u57 Z3022 57),(R Z6910 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨(R Z1601 u127 127),Z5273,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3353,(R Z7265 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4662 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨(R u57 Z2518 57),(R Z6552 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7689 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5017,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2781 62),(R Z6844 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5168 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2242,Z5819,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6996 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z644,Z4496,Z644,Z644⟩,⟨(R u80 Z1642 80),Z5296,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2393 126),Z6245,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z7364 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4709 u56 56) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1836,Z5514,Z1836,Z1836⟩,⟨Z2586,Z6656,Z2586,Z2586⟩,⟨Z3644,(R (R Z7737 u28 28) u31 31),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7764 u28 28),(R u1 Z12 1)⟩,⟨Z976,Z4929,Z976,Z976⟩,⟨(R u102 Z1899 102),Z5560,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2660 u99 99),Z6748,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z5059 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5690 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6870,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),Z5220,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z5848,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3197 126),(R (R (R Z7130 u28 28) u74 74) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4594,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u38 38),(R (R Z5440 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2450 u127 127),Z6420,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3488,Z7584,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7823 u99 99),(R u65 Z28 65)⟩,⟨Z1038,Z4966,Z1038,Z1038⟩,⟨(R u102 Z1962 102),Z5589,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2689 u56 56),Z6775,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4092,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,(R Z5105 u84 84),Z1210,Z1210⟩,⟨Z2154,Z5768,Z2154,Z2154⟩,⟨(R u121 Z2960 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4360 u56 56) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),Z5241,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2318 u61 61),(R Z6004 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3321,(R Z7168 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4635,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u102 Z1756 102),Z5473,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2488,(R Z6497 u31 31),Z2488,Z2488⟩,⟨Z3534,Z7623,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z4988 u56 56) u120 120),Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z5623,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2744 u61 61),Z6823,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5148 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,Z4439,Z615,Z615⟩,⟨(R Z1605 u127 127),Z5278,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2358 62),(R Z6128 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3372,(R Z7276 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R u121 Z2542 121),(R Z6572 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7695 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨(R Z2052 u38 38),Z5648,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2807 126),(R Z6850 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4199,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5174 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨Z3117,(R Z7003 u31 31),Z3117,Z3117⟩⟩,⟨⟨Z650,Z4506,Z650,Z650⟩,⟨(R u80 Z1652 80),(R (R Z5304 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u63 Z2404 63),(R Z6260 u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,(R Z7505 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z917,(R (R Z4722 u56 56) u120 120),Z917,Z917⟩,⟨Z1857,Z5519,Z1857,Z1857⟩,⟨(R Z2607 u122 122),Z6680,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3651,(R (R Z7741 u28 28) u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R (R Z7778 u31 31) u99 99),(R u1 Z16 1)⟩,⟨Z983,(R (R Z4934 u56 56) u120 120),Z983,Z983⟩,⟨(R u102 Z1905 102),Z5564,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2665 u99 99),Z6756,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z271 u38 38),Z4056,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1169 71),(R Z5065 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5702 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z6876,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z447,Z4324,Z447,Z447⟩,⟨(R u76 Z1439 76),Z5226,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2282,Z5858,Z2282,Z2282⟩,⟨(R u126 Z3207 126),(R (R Z7145 u74 74) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4604,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5446,Z1740,Z1740⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3503,(R (R Z7590 u28 28) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7830 u99 99),(R u65 Z32 65)⟩,⟨Z1049,Z4971,Z1049,Z1049⟩,⟨(R u102 Z1968 102),Z5608,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2706,Z6806,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4110 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5111 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2164,Z5774,Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6895 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4386,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 Z1516 62),Z5249,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2330,(R Z6032 u74 74),Z2330,Z2330⟩,⟨Z3325,(R Z7217 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z811,Z4641,Z811,Z811⟩,⟨Z1779,(R (R Z5478 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u80 Z2495 80),Z6512,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3551,(R (R Z7643 u28 28) u31 31),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z4996,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5629 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,(R Z6832 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),(R Z4167 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2221,Z5803,Z2221,Z2221⟩,⟨(R u121 Z3047 121),Z6965,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R (R Z4458 u56 56) u120 120),Z625,Z625⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5286,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,(R Z7333 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z877,(R (R Z4683 u56 56) u120 120),Z877,Z877⟩,⟨Z1827,(R (R Z5500 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u121 Z2550 121),(R Z6588 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3618,(R Z7714 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨(R Z1124 u94 94),Z5031,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2057 102),Z5666,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2825,(R Z6856 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1375,Z1375⟩,⟨Z2254,(R (R Z5829 u56 56) u120 120),Z2254,Z2254⟩,⟨(R Z3121 u122 122),(R Z7018 u99 99),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z676 u16 16),Z4562,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u1 Z1666 1),Z5418,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2411 63),Z6276,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3428,(R Z7523 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z940,(R Z4911 u84 84),Z940,Z940⟩,⟨Z1861,Z5543,Z1861,Z1861⟩,⟨Z2613,(R Z6721 u28 28),Z2613,Z2613⟩,⟨Z3666,(R (R Z7748 u28 28) u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R Z7798 u99 99),(R u65 Z20 65)⟩,⟨(R Z994 u28 28),Z4954,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1952 102),Z5573,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2670,Z6760,Z2670,Z2670⟩⟩,⟨⟨(R u102 Z288 102),Z4067,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1175 71),(R Z5092 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6881,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4340,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5231,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u76 Z2286 76),(R (R Z5869 u56 56) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7153 u74 74) u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z4611 u56 56) u120 120),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1746,Z5464,Z1746,Z1746⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6460 u31 31),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R (R Z4976 u56 56) u120 120),Z1056,Z1056⟩,⟨(R u102 Z1973 102),Z5612,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6811 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4116,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5119 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5779,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3018,(R Z6899 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4408,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨Z2342,Z6056,Z2342,Z2342⟩,⟨Z3339,(R (R Z7250 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z4651,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5484,Z1789,Z1789⟩,⟨(R u80 Z2500 80),Z6532,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3579,(R Z7650 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨Z1098,Z5013,Z1098,Z1098⟩,⟨(R u71 Z2012 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2770,(R Z6840 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z334,(R Z4172 u84 84),Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5163 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2238,(R (R Z5811 u56 56) u120 120),Z2238,Z2238⟩,⟨(R u121 Z3060 121),(R Z6983 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z632,Z4482,Z632,Z632⟩,⟨Z1637,Z5290,Z1637,Z1637⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R (R Z7355 u28 28) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4698 u56 56) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,Z5509,Z1831,Z1831⟩,⟨Z2581,(R Z6632 u99 99),Z2581,Z2581⟩,⟨Z3633,(R (R Z7733 u28 28) u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3878,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨(R u102 Z2071 102),Z5674,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2840 63),Z6861,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4224,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨Z2269,(R (R Z5835 u56 56) u120 120),Z2269,Z2269⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7088 u74 74) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z705,Z4576,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5425,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z6360,Z2423,Z2423⟩,⟨Z3446,(R (R Z7532 u31 31) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u99 99),(R (R Z5548 u56 56) u120 120),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2632,Z6727,Z2632,Z2632⟩,⟨Z3691,(R (R Z7752 u28 28) u99 99),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R Z7760 u28 28),(R u1 Z5 1)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨(R Z1894 u38 38),(R (R Z5556 u56 56) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2644,(R Z6743 u74 74),Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5685,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6867 u99 99),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4242 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1424 90),Z5216,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2275 76),Z5843,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3193 62),(R Z7102 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4590,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1720,Z5436,Z1720,Z1720⟩,⟨Z2440,Z6408,Z2440,Z2440⟩,⟨Z3455,(R Z7569 u31 31),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3759,Z7812,(R u65 Z25 65)⟩,⟨Z1028,Z4960,Z1028,Z1028⟩,⟨(R u102 Z1957 102),Z5582,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2681,Z6771,Z2681,Z2681⟩⟩,⟨⟨Z294,Z4086,Z294,Z294⟩,⟨Z1203,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1203,Z1203⟩,⟨Z2145,Z5764,Z2145,Z2145⟩,⟨(R u121 Z2957 121),(R Z6888 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4356,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1496 u94 94),Z5238,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2308,Z5984,Z2308,Z2308⟩,⟨Z3317,(R Z7164 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z798 80),Z4624,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1753,Z5469,Z1753,Z1753⟩,⟨(R u80 Z2484 80),Z6484,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3525,(R Z7613 u99 99),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z4984,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5619,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2726,Z6817,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z322 71),(R Z4135 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5130 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z5790,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6920,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z602,Z4416,Z602,Z602⟩,⟨(R Z1602 u127 127),(R (R Z5274 u56 56) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,⟨Z3355,Z7268,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4663 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z5490,Z1820,Z1820⟩,⟨(R u121 Z2535 121),(R Z6553 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R Z7690 u28 28) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R Z5018 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,⟨(R u62 Z2790 62),(R Z6845 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2243,(R (R Z5820 u56 56) u120 120),Z2243,Z2243⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6997 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z646,Z4500,Z646,Z646⟩,⟨(R u80 Z1649 80),Z5298,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6248,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3415,(R Z7379 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z909,(R (R Z4711 u56 56) u120 120),Z909,Z909⟩,⟨Z1837,Z5515,Z1837,Z1837⟩,⟨Z2590,Z6660,Z2590,Z2590⟩,⟨Z3645,(R (R Z7738 u28 28) u31 31),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R Z7765 u28 28),(R u1 Z13 1)⟩,⟨Z977,Z4930,Z977,Z977⟩,⟨(R u102 Z1900 102),Z5561,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2662 u99 99),Z6752,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z268,(R Z3903 u84 84),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5060 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z5691,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2877 u127 127),Z6871,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4315,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5222,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2279,(R (R Z5850 u56 56) u120 120),Z2279,Z2279⟩,⟨(R u126 Z3198 126),(R (R Z7132 u28 28) u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4595,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u38 38),Z5441,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2451 u127 127),(R Z6424 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3489,Z7586,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7825 u99 99),(R u65 Z29 65)⟩,⟨Z1041,Z4967,Z1041,Z1041⟩,⟨(R u102 Z1963 102),Z5591,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2694,Z6778,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z309 7),Z4099,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z5108 u84 84),Z1222,Z1222⟩,⟨Z2157,Z5770,Z2157,Z2157⟩,⟨(R u121 Z2961 121),(R (R Z6892 u31 31) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,Z4364,Z545,Z545⟩,⟨(R u62 Z1509 62),Z5243,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u61 61),Z6012,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3322,(R Z7170 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4636,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u102 Z1757 102),Z5474,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u80 Z2489 80),(R Z6500 u31 31),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3545,Z7627,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5625,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2745 u61 61),Z6826,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4151 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5149 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z5798,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z6928,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,Z4442,Z618,Z618⟩,⟨Z1606,Z5279,Z1606,Z1606⟩,⟨(R u62 Z2360 62),(R (R Z6136 u31 31) u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨Z859,Z4668,Z859,Z859⟩,⟨Z1824,Z5495,Z1824,Z1824⟩,⟨(R u121 Z2544 121),(R (R Z6576 u31 31) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7705 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1115,(R (R Z5026 u56 56) u120 120),Z1115,Z1115⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5650 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6852 u31 31),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2248,(R (R Z5825 u56 56) u120 120),Z2248,Z2248⟩,⟨(R Z3118 u122 122),(R Z7006 u31 31),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z651,Z4554,Z651,Z651⟩,⟨(R Z1654 u94 94),(R (R Z5307 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2407 63),Z6264,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z926,(R (R Z4723 u56 56) u120 120),Z926,Z926⟩,⟨Z1858,(R (R Z5529 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2608 u122 122),Z6708,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R (R Z7780 u31 31) u99 99),(R u1 Z17 1)⟩,⟨Z986,Z4935,Z986,Z986⟩,⟨Z1914,Z5566,Z1914,Z1914⟩,⟨Z2666,(R Z6757 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R Z272 u38 38),Z4062,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1171 71),(R Z5068 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z6877,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z458,Z4332,Z458,Z458⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨(R u76 Z2283 76),(R (R Z5860 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7147 u74 74),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4607,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,Z5447,Z1741,Z1741⟩,⟨Z2455,Z6440,Z2455,Z2455⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7843,(R u65 Z33 65)⟩,⟨Z1051,Z4972,Z1051,Z1051⟩,⟨(R u102 Z1969 102),Z5609,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2713 u120 120),(R Z6808 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4111 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2173,Z5775,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6896 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4391,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1520 62),(R (R Z5255 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2334,Z6040,Z2334,Z2334⟩,⟨Z3326,(R Z7220 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨Z2497,Z6516,Z2497,Z2497⟩,⟨Z3572,(R (R Z7645 u28 28) u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,(R (R Z4999 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2766,Z6834,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z331 71),(R Z4168 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5158 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,(R (R Z5804 u56 56) u120 120),Z2222,Z2222⟩,⟨(R u121 Z3048 121),(R Z6973 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z628,(R (R Z4459 u56 56) u120 120),Z628,Z628⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z5287,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6196 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,Z7339,Z3382,Z3382⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4684 u56 56) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1828,(R (R Z5503 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u121 Z2551 121),(R Z6592 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z7716 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3875,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u94 94),Z5032,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2058 102),(R (R Z5669 u56 56) u120 120),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2836 63),Z6858,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4216,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1378,Z1378⟩,⟨Z2256,Z5830,Z2256,Z2256⟩,⟨(R Z3123 u122 122),(R Z7020 u99 99),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u80 Z680 80),Z4568,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),Z6284,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3430,(R (R Z7524 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z942,(R Z4914 u84 84),Z942,Z942⟩,⟨Z1863,Z5544,Z1863,Z1863⟩,⟨Z2619,(R Z6722 u31 31),Z2619,Z2619⟩,⟨Z3670,(R (R Z7749 u28 28) u99 99),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7799 u99 99),(R u65 Z21 65)⟩,⟨(R Z995 u28 28),Z4956,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1953 102),(R (R Z5574 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2674,Z6761,Z2674,Z2674⟩⟩,⟨⟨(R u102 Z289 102),Z4071,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1182,(R Z5094 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5758 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6882,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4342,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1472 u61 61),(R (R Z5232 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2287 76),(R Z5918 u31 31),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),(R (R Z7154 u74 74) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z4612 u56 56) u120 120),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u102 Z1749 102),Z5465,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6464,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3517,(R Z7595 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,Z4979,Z1058,Z1058⟩,⟨(R u102 Z1974 102),Z5613,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6812,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4121 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R Z5120 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5780 u56 56) u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6900 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4409 u56 56) u120 120),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1590,Z5270,Z1590,Z1590⟩,⟨Z2344,Z6060,Z2344,Z2344⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4652,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,(R (R Z5485 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2507,(R (R Z6536 u28 28) u31 31),Z2507,Z2507⟩,⟨Z3589,(R Z7659 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,Z5014,Z1100,Z1100⟩,⟨(R u71 Z2013 71),Z5636,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2771,(R (R Z6841 u28 28) u99 99),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z335 7),(R Z4176 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R Z2239 u99 99),Z5812,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨Z635,Z4486,Z635,Z635⟩,⟨(R u80 Z1638 80),Z5292,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6216,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3388,(R Z7357 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z897,(R (R Z4699 u56 56) u120 120),Z897,Z897⟩,⟨Z1833,Z5511,Z1833,Z1833⟩,⟨Z2582,(R Z6636 u99 99),Z2582,Z2582⟩,⟨Z3635,(R (R (R Z7734 u28 28) u31 31) u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3879,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u120 120),(R (R Z5677 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2848 u56 56),(R Z6863 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z387,Z4228,Z387,Z387⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨Z2270,Z5838,Z2270,Z2270⟩,⟨(R u62 Z3188 62),(R Z7090 u74 74),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4578 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5427,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,(R Z6368 u31 31),Z2428,Z2428⟩,⟨Z3447,(R Z7547 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z966 u84 84),(R Z4919 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u99 99),Z5551,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2635,(R Z6731 u74 74),Z2635,Z2635⟩,⟨Z3696,(R (R Z7753 u28 28) u99 99),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7761 u28 28),(R u1 Z6 1)⟩,⟨Z973,Z4927,Z973,Z973⟩,⟨Z1897,Z5557,Z1897,Z1897⟩,⟨Z2646,(R Z6744 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3884,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5051 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z5687,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2874 u120 120),(R Z6868 u99 99),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4243 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),Z5218,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2276,(R (R Z5844 u56 56) u120 120),Z2276,Z2276⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7120 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4591,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1726,Z5437,Z1726,Z1726⟩,⟨(R Z2448 u127 127),(R Z6412 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7819 u99 99),(R u65 Z26 65)⟩,⟨Z1030,(R (R Z4963 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u102 Z1959 102),(R (R Z5584 u56 56) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2682,(R Z6772 u99 99),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z304 7),Z4088,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5100 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2147,(R (R Z5765 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2958 121),(R Z6889 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z519,(R (R Z4358 u56 56) u120 120),Z519,Z519⟩,⟨(R Z1497 u94 94),Z5239,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2310,(R Z5992 u28 28),Z2310,Z2310⟩,⟨Z3318,(R Z7165 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z799 80),Z4627,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1754,(R (R Z5470 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2485,Z6492,Z2485,Z2485⟩,⟨Z3528,(R Z7614 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1073,Z4985,Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z5621,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,(R Z6820 u31 31),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4137 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,Z5792,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6922 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z609,Z4431,Z609,Z609⟩,⟨(R Z1603 u127 127),Z5275,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,(R Z7273 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4664 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1821,(R (R Z5491 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u121 Z2538 121),(R Z6560 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5019,Z1106,Z1106⟩,⟨Z2035,(R (R Z5644 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 Z2803 126),(R Z6846 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5170 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2244,Z5821,Z2244,Z2244⟩,⟨Z3104,(R Z6999 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z647,(R (R Z4502 u56 56) u120 120),Z647,Z647⟩,⟨Z1650,(R (R Z5300 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4712 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1838,Z5517,Z1838,Z1838⟩,⟨Z2599,Z6664,Z2599,Z2599⟩,⟨Z3647,(R (R Z7739 u28 28) u31 31),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7766 u28 28),(R u1 Z14 1)⟩,⟨Z980,Z4931,Z980,Z980⟩,⟨(R u102 Z1902 102),Z5562,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2663 u99 99),(R Z6754 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R Z269 u38 38),Z3927,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),(R Z5063 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R (R Z5695 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),Z6874,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1433 90),Z5223,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2280,(R (R Z5854 u56 56) u120 120),Z2280,Z2280⟩,⟨(R u126 Z3201 126),(R (R Z7133 u28 28) u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4596,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,Z5444,Z1736,Z1736⟩,⟨(R Z2452 u127 127),Z6428,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,(R (R Z7588 u28 28) u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z7827 u99 99),(R u65 Z30 65)⟩,⟨Z1044,Z4969,Z1044,Z1044⟩,⟨(R u102 Z1965 102),(R (R Z5595 u56 56) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2695,(R Z6796 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z310 7),Z4100,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1229 u84 84),(R Z5109 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,(R (R Z5771 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u121 Z2962 121),(R Z6893 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4371,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 Z1510 62),(R (R Z5244 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u61 61),Z6016,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3323,(R Z7178 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4639 u56 56) u120 120),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1762,Z5475,Z1762,Z1762⟩,⟨(R u80 Z2490 80),Z6504,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3547,(R Z7634 u31 31),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5626,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R Z6829 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),(R Z4154 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z5150 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,(R (R Z5799 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3034 57),(R Z6950 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4443,Z620,Z620⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R Z5282 u56 56) u120 120),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R u62 Z2364 62),Z6184,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7313 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨Z1825,(R (R Z5496 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u121 Z2547 121),(R Z6580 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7708,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,Z5029,Z1118,Z1118⟩,⟨(R (R Z2054 u38 38) u56 56),Z5663,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z2816 126),(R Z6853 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4204,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z5176 u84 84),Z1373,Z1373⟩,⟨Z2250,Z5826,Z2250,Z2250⟩,⟨(R Z3119 u122 122),(R Z7016 u99 99),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z652,Z4556,Z652,Z652⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨Z2408,(R Z6268 u99 99),Z2408,Z2408⟩,⟨Z3425,(R Z7513 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z932,(R (R Z4724 u56 56) u120 120),Z932,Z932⟩,⟨Z1859,Z5530,Z1859,Z1859⟩,⟨(R Z2611 u122 122),(R Z6713 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,(R Z7744 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7787 u31 31),(R u1 Z18 1)⟩,⟨Z989,Z4952,Z989,Z989⟩,⟨Z1923,Z5568,Z1923,Z1923⟩,⟨Z2668,Z6758,Z2668,Z2668⟩⟩,⟨⟨(R u102 Z286 102),Z4063,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1172 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z6878,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4334,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5228,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2284 76),(R (R Z5863 u56 56) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7148 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4608,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u102 Z1743 102),(R (R Z5451 u56 56) u120 120),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2459,Z6452,Z2459,Z2459⟩,⟨Z3506,(R Z7592 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7844,(R u65 Z34 65)⟩,⟨Z1053,Z4973,Z1053,Z1053⟩,⟨(R u102 Z1971 102),Z5610,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6809 u31 31),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4112 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5117 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2183 u122 122),(R (R Z5776 u56 56) u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),Z4392,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1580,Z5256,Z1580,Z1580⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3333,Z7244,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z5481,Z1787,Z1787⟩,⟨(R u80 Z2498 80),Z6524,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3574,(R Z7646 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5000,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5632,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2767,Z6835,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z332 71),(R Z4170 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5161 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2236 u99 99),Z5805,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z3058 121),Z6976,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z629,Z4474,Z629,Z629⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z5288,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6200 u31 31),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3384,Z7349,Z3384,Z3384⟩⟩,⟨⟨Z887,Z4688,Z887,Z887⟩,⟨Z1829,Z5504,Z1829,Z1829⟩,⟨Z2560,(R Z6596 u31 31),Z2560,Z2560⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3876,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5033 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2067 102),Z5670,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2838,Z6859,Z2838,Z2838⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4220,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1384,(R Z5188 u84 84),Z1384,Z1384⟩,⟨Z2259,(R (R Z5832 u56 56) u120 120),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7026,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z693 80),Z4570,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1677 1),Z5423,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),Z6292,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z943,(R Z4915 u84 84),Z943,Z943⟩,⟨Z1864,Z5545,Z1864,Z1864⟩,⟨Z2620,(R Z6724 u99 99),Z2620,Z2620⟩,⟨Z3689,(R (R Z7750 u28 28) u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7801 u99 99),(R u65 Z22 65)⟩,⟨(R Z996 u28 28),Z4957,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1954 102),Z5577,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2675,Z6766,Z2675,Z2675⟩⟩,⟨⟨Z290,Z4074,Z290,Z290⟩,⟨Z1183,(R Z5095 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),(R Z6884 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4343,Z493,Z493⟩,⟨(R (R Z1473 u31 31) u61 61),Z5233,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2288 76),(R Z5960 u74 74),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3303 126),(R (R Z7155 u74 74) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4614,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u102 Z1750 102),Z5466,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6468 u99 99),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,Z4981,Z1064,Z1064⟩,⟨(R u102 Z1975 102),(R (R Z5614 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2719,Z6813,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4123 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R Z5121 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R Z5783 u56 56) u120 120),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z3020 57),(R Z6907 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4411 u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1591,Z5271,Z1591,Z1591⟩,⟨Z2345,(R Z6068 u31 31),Z2345,Z2345⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4656,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨(R u57 Z2509 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7669 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,Z5015,Z1101,Z1101⟩,⟨(R u71 Z2018 71),Z5638,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2772,(R Z6842 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,(R Z5166 u84 84),Z1355,Z1355⟩,⟨(R Z2240 u99 99),(R (R Z5814 u56 56) u120 120),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3092 u64 64),(R (R Z6992 u28 28) u31 31),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z638,Z4492,Z638,Z638⟩,⟨Z1639,Z5294,Z1639,Z1639⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,(R Z7358 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4700 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨Z2584,(R Z6644 u99 99),Z2584,Z2584⟩,⟨Z3641,(R (R Z7735 u28 28) u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨Z2863,(R Z6864 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5212,Z1392,Z1392⟩,⟨Z2271,Z5839,Z2271,Z2271⟩,⟨(R u62 Z3189 62),(R (R Z7097 u28 28) u74 74),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4579 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5428 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z6380,Z2429,Z2429⟩,⟨Z3449,(R Z7548 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R Z967 u84 84),Z4922,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u99 99),Z5552,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2637,(R (R Z6738 u28 28) u74 74),Z2637,Z2637⟩,⟨Z3707,(R Z7754 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R Z7763 u28 28),(R u1 Z7 1)⟩,⟨Z974,Z4928,Z974,Z974⟩,⟨(R u102 Z1898 102),Z5559,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2648,(R Z6745 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6869,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4244 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5219 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u76 Z2277 76),(R (R Z5847 u56 56) u120 120),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3195 126),(R (R (R Z7128 u28 28) u31 31) u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4592,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1732,Z5439,Z1732,Z1732⟩,⟨Z2449,(R Z6416 u31 31),Z2449,Z2449⟩,⟨Z3458,(R Z7579 u31 31),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7821 u99 99),(R u65 Z27 65)⟩,⟨Z1032,Z4964,Z1032,Z1032⟩,⟨(R u102 Z1961 102),Z5588,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2686,Z6774,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R Z5102 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2151,Z5766,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z6890 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4359 u56 56) u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1498 u94 94),Z5240,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2316 u61 61),(R Z5996 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,(R Z7167 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z800 80),Z4628,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u102 Z1755 102),Z5471,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u80 Z2487 80),(R Z6496 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3531,(R Z7616 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,Z4986,Z1074,Z1074⟩,⟨(R u7 Z1986 7),(R (R Z5622 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2740 u61 61),(R Z6822 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4144 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R Z5136 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R (R Z5793 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6923 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z612,Z4434,Z612,Z612⟩,⟨(R Z1604 u127 127),Z5277,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2354 62),(R Z6124 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z7274 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5492,Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R Z6568 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7693 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5022,Z1108,Z1108⟩,⟨Z2048,(R (R Z5647 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6849 u31 31) u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4196,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R Z5172 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z5823,Z2245,Z2245⟩,⟨Z3114,(R (R Z7002 u31 31) u99 99),Z3114,Z3114⟩⟩,⟨⟨Z649,(R (R Z4504 u56 56) u120 120),Z649,Z649⟩,⟨(R u80 Z1651 80),Z5301,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2402,(R Z6256 u28 28),Z2402,Z2402⟩,⟨Z3420,(R Z7503 u31 31),Z3420,Z3420⟩⟩,⟨⟨(R Z913 u84 84),Z4716,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1856,(R (R Z5518 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2602,Z6672,Z2602,Z2602⟩,⟨Z3649,(R (R Z7740 u28 28) u31 31),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7767 u28 28),(R u1 Z15 1)⟩,⟨Z982,Z4933,Z982,Z982⟩,⟨(R u102 Z1903 102),(R (R Z5563 u56 56) u120 120),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2664 u99 99),(R Z6755 u31 31),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R Z270 u38 38),Z3947,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),(R Z5064 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R (R Z5699 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),Z6875,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4322,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5225,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2281 76),(R (R Z5857 u56 56) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3202 126),(R (R Z7141 u31 31) u74 74),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4600,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1739 102),Z5445,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2453 u127 127),Z6432,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7828 u99 99),(R u65 Z31 65)⟩,⟨Z1046,Z4970,Z1046,Z1046⟩,⟨(R u102 Z1966 102),Z5596,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2700,Z6801,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z311 7),Z4108,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5110 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2162,Z5772,Z2162,Z2162⟩,⟨(R u121 Z2963 121),(R (R Z6894 u74 74) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4382,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u62 Z1515 62),Z5245,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2321 u61 61),Z6024,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3324,(R Z7208 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4640 u56 56) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1773,Z5477,Z1773,Z1773⟩,⟨Z2491,(R Z6508 u99 99),Z2491,Z2491⟩,⟨Z3550,Z7641,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1079,Z4993,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5628,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,(R Z6830 u31 31),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),(R Z4162 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R Z5151 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z5800,Z2216,Z2216⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4448,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5283,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2367 62),Z6188,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z868,Z4680,Z868,Z868⟩,⟨Z1826,Z5497,Z1826,Z1826⟩,⟨(R u121 Z2548 121),(R Z6584 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R Z7713 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),Z5030,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u56 56),Z5665,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6855 u31 31),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4214,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1374,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1374,Z1374⟩,⟨Z2253,Z5828,Z2253,Z2253⟩,⟨(R Z3120 u122 122),(R Z7017 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z657,Z4560,Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z5310 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),Z6272,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3427,(R (R Z7522 u28 28) u31 31),Z3427,Z3427⟩⟩,⟨⟨Z938,(R Z4906 u84 84),Z938,Z938⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨(R Z2612 u122 122),Z6714,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3665,(R Z7746 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7792 u31 31),(R u65 Z19 65)⟩,⟨(R Z992 u28 28),Z4953,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1951 102),(R (R Z5569 u56 56) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2669,Z6759,Z2669,Z2669⟩⟩,⟨⟨Z287,Z4064,Z287,Z287⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z6879,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4336,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5229,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2285,(R (R Z5866 u56 56) u120 120),Z2285,Z2285⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7150 u74 74),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4610 u56 56) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u102 Z1744 102),Z5452,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2475 u64 64),(R Z6456 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3510,(R Z7593 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7845,Z35⟩,⟨Z1054,Z4975,Z1054,Z1054⟩,⟨(R u102 Z1972 102),Z5611,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6810,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4114,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5118 u84 84),Z1235,Z1235⟩,⟨(R (R Z2185 u74 74) u122 122),Z5777,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6898 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4399,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1581,Z5268,Z1581,Z1581⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨Z3337,(R (R Z7248 u28 28) u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5482,Z1788,Z1788⟩,⟨(R u80 Z2499 80),Z6529,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3575,(R Z7647 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1097,Z5012,Z1097,Z1097⟩,⟨(R u71 Z2007 71),Z5634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2769,(R (R Z6839 u28 28) u31 31),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z333 71),(R Z4171 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R Z5162 u56 56) u84 84) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2237 u99 99),(R (R Z5808 u56 56) u120 120),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u121 Z3059 121),(R Z6982 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z631,Z4478,Z631,Z631⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5289 u56 56) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2384 126),(R Z6208 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R (R Z7353 u28 28) u31 31),Z3385,Z3385⟩⟩,⟨⟨(R Z888 u26 26),Z4696,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1830,(R (R Z5506 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2566,(R Z6600 u31 31),Z2566,Z2566⟩,⟨Z3632,Z7727,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R Z1128 u94 94),Z5034,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2069 102),Z5673,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u63 Z2839 63),Z6860,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4223,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1385,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1385,Z1385⟩,⟨(R Z2266 u12 12),Z5833,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7045 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4575,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u1 Z1678 1),Z5424,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2417 63),Z6352,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3445,(R Z7528 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z954,(R Z4917 u84 84),Z954,Z954⟩,⟨(R Z1865 u99 99),Z5547,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2623,Z6726,Z2623,Z2623⟩,⟨Z3690,(R (R Z7751 u28 28) u99 99),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,Z7808,(R u65 Z23 65)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R u102 Z1955 102),(R (R Z5578 u56 56) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2676,Z6767,Z2676,Z2676⟩⟩,⟨⟨(R u102 Z292 102),Z4082,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1193,(R Z5096 u84 84),Z1193,Z1193⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z6885 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4344,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z5235,Z1487,Z1487⟩,⟨Z2289,Z5964,Z2289,Z2289⟩,⟨(R u126 Z3306 126),(R (R Z7156 u74 74) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4616,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u102 Z1751 102),Z5467,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6472,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3521,(R Z7603 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,Z4982,Z1067,Z1067⟩,⟨(R u102 Z1976 102),Z5615,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2723,Z6814,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R (R Z5786 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u57 Z3021 57),(R Z6908 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R (R Z4412 u56 56) u120 120),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1600,Z5272,Z1600,Z1600⟩,⟨Z2346,(R Z6076 u99 99),Z2346,Z2346⟩,⟨Z3352,(R Z7255 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),Z4660,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u57 Z2512 57),(R Z6548 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z7688 u28 28) u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,Z5016,Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z5639,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),(R Z6843 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1361,(R Z5167 u84 84),Z1361,Z1361⟩,⟨(R Z2241 u99 99),Z5817,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6994 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z641,Z4494,Z641,Z641⟩,⟨(R u80 Z1640 80),(R (R Z5295 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6244,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3412,(R Z7359 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z907 90),Z4704,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1835,Z5513,Z1835,Z1835⟩,⟨Z2585,(R Z6652 u99 99),Z2585,Z2585⟩,⟨Z3642,(R (R Z7736 u28 28) u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5040,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5681,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,(R Z6865 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),Z5214,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2272 76),(R (R Z5840 u56 56) u120 120),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3191 62),(R Z7099 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4580 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u99 99),Z5433,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2431,Z6392,Z2431,Z2431⟩,⟨Z3451,Z7557,Z3451,Z3451⟩⟩,⟨⟨(R Z968 u84 84),Z4923,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5553,Z1871,Z1871⟩,⟨Z2640,(R Z6740 u74 74),Z2640,Z2640⟩,⟨Z3708,(R Z7757 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32362 ok32362)
