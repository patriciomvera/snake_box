import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s31389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900825483422728203) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 9371846808334429126708) (lf 12953329809) (lf 12953329809)) (node (lf 46734412128261) (lf 108860778528776) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826438324327) (lf 130855440597066) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268778629) (lf 9150359763266782461976) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695749628042) (lf 8634103147273783115830) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461699) (lf 7453340366678639755276) (lf 129206509461699) (lf 129206509461699)) (lf 16712130791)) (node (node (lf 14027071633) (lf 9371972893730832941080) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8634103152771341254720) (lf 3959857203) (lf 3959857203)) (node (lf 6376071251) (lf 107762206408726) (lf 6376071251) (lf 6376071251)) (lf 3277083)) (node (node (lf 119307817394325) (lf 1144039658134208540) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823216705591) (lf 126450683035732) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7453340379872779288612) (lf 1876069) (lf 1876069)) (lf 83572212531224))) (node (node (node (lf 1597573) (lf 1117002666804314119) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1116991671688183860) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8191237149027105013768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 7674755366246876266558) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 42334217707533) (lf 819738700702728216) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768634470540) (lf 900822185156345914) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449747535) (lf 7010483405318030360596) (lf 7449747535) (lf 7449747535)) (lf 69826908110910)) (node (node (lf 12013756563) (lf 98962086723612) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 1117002666804346952) (lf 3557179428) (lf 3557179428)) (node (lf 66526426865737) (lf 8191264178321450680342) (lf 66526426865737) (lf 66526426865737)) (lf 3195179)) (node (node (lf 102815008776339) (lf 900814489111822380) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 1144042956669141076) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911047) (lf 130853024677926) (lf 16040911047) (lf 16040911047)) (lf 109960491499548))) (node (node (node (lf 1409392645) (lf 125353654517850) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 82472767504396) (lf 48933703852101) (lf 48933703852101)) (lf 7583957040)) (node (node (lf 1187975) (lf 9150449835259330035736) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1116994970223067194) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 7453277320681902964756) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 98966248267922) (lf 102260219002908) (lf 98966248267922) (lf 98966248267922)) (node (lf 105015642742935) (lf 8634103157169387765832) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604059) (lf 111061009776666) (lf 8523604059) (lf 8523604059)) (lf 3342661)) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 9150621013826612281444) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892553) (lf 7453340383171314171946) (lf 1892553) (lf 1892553)) (lf 94567328809004))) (node (node (node (lf 7231862348606289805445) (lf 1144050653250650119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450121) (lf 100061598548022) (lf 1450121) (lf 1450121)) (node (lf 14564270277) (lf 7453205258689818394636) (lf 14564270277) (lf 14564270277)) (lf 1859795)) (node (node (lf 3288473613) (lf 1080947480969445400) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 105558754033728) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 8191264177221939052564) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 13745439023113) (lf 125351037075484) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 126450682986572) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060287901856) (lf 118757993938976) (lf 122060287901856) (lf 122060287901856)) (lf 3285391)) (node (node (lf 14966579351) (lf 837768492375031860) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 7969624018563054534664) (lf 15235326147) (lf 15235326147)) (node (lf 58830449360938) (lf 118760007204926) (lf 58830449360938) (lf 58830449360938)) (lf 100064886882358)))) (node (node (node (node (lf 548869) (lf 1035933476472012864) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1116991671688069172) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 122054918258696) (lf 125907571875973) (lf 125907571875973)) (node (lf 110620845065368920025317422) (lf 122060286967896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13490069641) (lf 810731500911099928) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 9150620988537844842550) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 7453376395475658784780) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577781943)) (node (node (lf 1543675923) (lf 9371999915328597213208) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9150620994035402981440) (lf 12282405043) (lf 12282405043)) (node (lf 6376022039) (lf 118757322850326) (lf 6376022039) (lf 6376022039)) (lf 3244321)) (node (node (lf 972865490711134356) (lf 1117024657037197340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96114251522628260181950494) (lf 139646433181780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 55531914428452) (lf 7453376408669798318116) (lf 55531914428452) (lf 55531914428452)) (lf 1080947482513244184))) (node (node (node (lf 1204363) (lf 9328869452) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 8855473082258443518004) (lf 12148056227) (lf 12148056227)) (node (lf 927851487757353094) (lf 7674755336560062316552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 140203773452463) (lf 8781623061066245931070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000833945388945089052676) (lf 9150404799263056248856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 8486403096093294919738) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 140204310388927)) (node (node (lf 15944596496403) (lf 1080962874132037660) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 1035937872303784008) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885001) (lf 6272613645666841002010) (lf 16711885001) (lf 16711885001)) (lf 3178801)) (node (node (lf 837756402512576650) (lf 9150485875051465343020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 1035953265466703962) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407143526599) (lf 8781505954281794551846) (lf 131407143526599) (lf 131407143526599)) (lf 6040027147))) (node (node (node (lf 4630683653) (lf 136347495645195) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 8412580088802280210486) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 7674521151578461880332) (lf 114912455614661) (lf 114912455614661)) (lf 16174948529)) (node (node (lf 1302667) (lf 900803494398197784) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 111060607123476) (lf 62127843418185) (lf 62127843418185)) (lf 3178761)) (node (node (lf 1237015) (lf 900825483422728220) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 8634112164368642523208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587295) (lf 7453340374375221149722) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 6375596059) (lf 9372062976718496792620) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 9371999957110039068772) (lf 106115624206496) (lf 106115624206496)) (node (lf 16711983305) (lf 108863462883376) (lf 16711983305) (lf 16711983305)) (lf 1116987274916986924))) (node (node (node (lf 581639) (lf 837753097467166744) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 100061598613558) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 91268860657676) (lf 119311039013001) (lf 119311039013001)) (lf 2023543)) (node (node (lf 5435957257) (lf 1035911484024717336) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 105559156752448) (lf 12953460909) (lf 12953460909)) (node (lf 679955) (lf 84672461881366) (lf 679955) (lf 679955)) (lf 3293455)) (node (node (lf 48929945346057) (lf 126450682986524) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454618) (lf 139646433132620) (lf 104466155454618) (lf 104466155454618)) (node (lf 6778806339) (lf 7453376406470775062560) (lf 6778806339) (lf 6778806339)) (lf 3219847)) (node (node (lf 35736342749213) (lf 864790090139303988) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161633475) (lf 7453160220494521352200) (lf 14161633475) (lf 14161633475)) (node (lf 129207851638955) (lf 111063828348996) (lf 129207851638955) (lf 129207851638955)) (lf 1035927978913873974)))) (node (node (node (node (lf 286739) (lf 109960223162440) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1053941275965423668) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 7453340364479616499720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735787) (lf 7453367415764194721854) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 8486313005409049673752) (lf 221195) (lf 221195)) (node (lf 24741830492172) (lf 9150666024534118629430) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 6051225691885624573972) (lf 44535388872717) (lf 44535388872717)) (lf 991350)) (node (node (lf 5570256915) (lf 900814488306286620) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 9371999937318829768768) (lf 12550856883) (lf 12550856883)) (node (lf 531476438982475798) (lf 7453340372176197894166) (lf 531476438982475798) (lf 531476438982475798)) (lf 3195173)) (node (node (lf 1269787) (lf 810742496564248620) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1117018059967332436) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909249589412) (lf 7453277330577507614758) (lf 125909249589412) (lf 125909249589412)) (lf 1143997877296545816))) (node (node (node (lf 1597587) (lf 6040485899) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 9150639001836842729524) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762365821102) (lf 8191246189211708604484) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 774698310208405636) (lf 837753099212242968) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 102260219150394) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 7453223277486374420500) (lf 14027448519) (lf 14027448519)) (lf 140204243140798)) (node (node (lf 46732801155093) (lf 900819985864507420) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517749035156) (lf 1144024264971288648) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909840411) (lf 7010501423015074758682) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 18143888187405) (lf 1116987273641558060) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 1144039658134208602) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870067985174806694) (lf 96768432144426) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 128652189450268))) (node (node (node (lf 11074084997) (lf 1117018059967332359) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 900819986669961270) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013063) (lf 84671790792716) (lf 119311039013063) (lf 119311039013063)) (lf 974899)) (node (node (lf 1695879) (lf 8855337958876459368472) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 9372062984415078187066) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540220432) (lf 130851816718356) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449)) (node (node (lf 100615985504407) (lf 109956263641116) (lf 100615985504407) (lf 100615985504407)) (node (lf 1531963) (lf 8855491107652069310536) (lf 1531963) (lf 1531963)) (node (lf 1826977) (lf 7674593220167616217120) (lf 1826977) (lf 1826977)) (lf 3342667)) (node (node (lf 10805829787) (lf 819754094268170292) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 9150639029324633423974) (lf 5033730115) (lf 5033730115)) (node (lf 1974473) (lf 130853695766576) (lf 1974473) (lf 1974473)) (lf 98965106884660))) (node (node (node (lf 1630343) (lf 1026904284635299864) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1080963973643927606) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 96766418878476) (lf 1663051) (lf 1663051)) (lf 8121147447)) (node (node (lf 9731940489) (lf 1143997876692221976) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 1080969471202066496) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 7453223278585886048278) (lf 48933972369429) (lf 48933972369429)) (lf 3277077)) (node (node (lf 48930482233353) (lf 125351037190172) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1080989262411497548) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 8781559994178788212768) (lf 15772459235) (lf 15772459235)) (lf 774702708119928856)) (node (node (lf 10625473221738958618640) (lf 9150449850652492824628) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 42336097181763) (lf 7453205256490795139080) (lf 42336097181763) (lf 42336097181763)) (node (lf 129207784521898) (lf 111063962566726) (lf 129207784521898) (lf 129207784521898)) (lf 102263910203450)))) (node (node (node (node (lf 1106053) (lf 1026930675532202056) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1026919677798596660) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8781505937789120135176) (lf 56629748359235) (lf 56629748359235)) (node (lf 140203907735759) (lf 7453376422963449479230) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269899) (lf 9371756720948718764056) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 864793388674187322) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7453178241490100633620) (lf 1695823) (lf 1695823)) (lf 16712122584)) (node (node (lf 14161191059) (lf 1116987273641295900) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1026930672914759752) (lf 12550824083) (lf 12550824083)) (node (lf 5973385241) (lf 7453376400973216923670) (lf 5973385241) (lf 5973385241)) (lf 3227943)) (node (node (lf 85231410240267290920763402) (lf 9150422824656682041388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 1117019159478976596) (lf 140200686117023) (lf 140200686117023)) (node (lf 531485236082262054) (lf 111061815083046) (lf 531485236082262054) (lf 531485236082262054)) (lf 100064886702108))) (node (node (node (lf 872488965) (lf 136348502523988) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 7379535399074901999670) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 7969930297422576746566) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385041) (lf 7379562404179991855128) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 1026922976333430842) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7231889370199221420052) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 99516071190675) (lf 1053942375476805660) (lf 99516071190675) (lf 99516071190675)) (node (lf 531458844581576742) (lf 1080973869248626760) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 7453250302382673575962) (lf 50033282596890) (lf 50033282596890)) (lf 3350935)) (node (node (lf 17594132365324) (lf 1116987273641623596) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584112) (lf 1117024657037197402) (lf 4362584112) (lf 4362584112)) (node (lf 1892581) (lf 114360618450986) (lf 1892581) (lf 1892581)) (lf 136348770959388))) (node (node (node (lf 13221601413) (lf 1117019160485757030) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 8855337975369133785142) (lf 1368201) (lf 1368201)) (node (lf 119310502125705) (lf 6051252709085342334988) (lf 119310502125705) (lf 119310502125705)) (lf 64877763379250)) (node (node (lf 7600842271574581133446) (lf 83568924131352) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 8633977051981774651456) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948553) (lf 7969876226739257507860) (lf 16174948553) (lf 16174948553)) (lf 3244301)) (node (node (lf 819742003801809030) (lf 1080973869248479260) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34088820293658) (lf 9372026963314640552008) (lf 34088820293658) (lf 34088820293658)) (node (lf 1777873) (lf 107762877497376) (lf 1777873) (lf 1777873)) (lf 3260753)) (node (node (lf 10671579287) (lf 8855256909476329340980) (lf 10671579287) (lf 10671579287)) (node (lf 3615931174303144902723) (lf 9372063010803357253738) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 61030076604459) (lf 107764890763326) (lf 61030076604459) (lf 61030076604459)) (lf 1116991672695062580))) (node (node (node (lf 9740205138888510980100) (lf 1143997876691763224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 1035927976699183158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 118756651761676) (lf 58829979623499) (lf 58829979623499)) (lf 974951)) (node (node (lf 10805715081) (lf 8486529178191163850776) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 1035933474257322048) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 7453250300183650320406) (lf 48384216547348) (lf 48384216547348)) (lf 3293463)) (node (node (lf 88520954929289) (lf 139646433181724) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 1117021358502264908) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 111061680865316) (lf 15504007331) (lf 15504007331)) (lf 837753102903230488)) (node (node (lf 12953329823) (lf 8486403092794760036404) (lf 12953329823) (lf 12953329823)) (node (lf 46734412161093) (lf 93467615510536) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 130855172161606) (lf 69826572574827) (lf 69826572574827)) (lf 1116994971229945914))))) (node (node (node (node (node (lf 90117) (lf 105558753935371) (lf 90117) (lf 90117)) (node (lf 864779649745617040) (lf 98961684267060) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926090784102505085681668) (lf 111059801817096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826438324303) (lf 118761215164496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13490004101) (lf 6715425574329711493144) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 8855464076158700388406) (lf 1417261) (lf 1417261)) (node (lf 113263322349706) (lf 8781505939988143390732) (lf 113263322349706) (lf 113263322349706)) (lf 16712130743)) (node (node (lf 14027202705) (lf 9150620972045170425880) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 9150611986836148224064) (lf 3557187619) (lf 3557187619)) (node (lf 6376071239) (lf 108861718052886) (lf 6376071239) (lf 6376071239)) (lf 3293467)) (node (node (lf 119307280490633) (lf 1080990361923141660) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216672815) (lf 128649974726740) (lf 69823216672815) (lf 69823216672815)) (node (lf 55531981545509) (lf 8781505953182282924068) (lf 55531981545509) (lf 55531981545509)) (lf 83568923705355))) (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1144013269855060020) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 7674737322161552801800) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203773485263) (lf 8191264200311683235902) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 42333143932933) (lf 8412535036313332006936) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119165653132) (lf 900822185693216826) (lf 95119165653132) (lf 95119165653132)) (node (lf 5302214727) (lf 7231844334202947633172) (lf 5302214727) (lf 5302214727)) (lf 69826907979838)) (node (node (lf 14161240211) (lf 1026919677798285340) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 1144024264971223112) (lf 3557179412) (lf 3557179412)) (node (lf 48933972287513) (lf 8781559988681230073878) (lf 48933972287513) (lf 48933972287513)) (lf 3244331)) (node (node (lf 86871821664394) (lf 8412616112101741101100) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866527) (lf 1117024657037197396) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911015) (lf 7231979452087373643814) (lf 16040911015) (lf 16040911015)) (lf 9060384796))) (node (node (node (lf 2483134469) (lf 126450683035659) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 7379562420672666271798) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 7010438364923710062604) (lf 44535120437257) (lf 44535120437257)) (lf 16175194321)) (node (node (lf 1302673) (lf 9371810764144247308312) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8486529196882861523002) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 104463537258516) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 810731505810817156) (lf 1026922976333217820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 8855464086054305038408) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 114359544709146) (lf 69825364451407) (lf 69825364451407)) (lf 3162439)) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 9371981942711529554020) (lf 106115624206496) (lf 106115624206496)) (node (lf 16712081637) (lf 8781505956480817807402) (lf 16712081637) (lf 16712081637)) (lf 1035922481624170540))) (node (node (node (lf 73735) (lf 1144050654123114616) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 1035927976699068470) (lf 96768164659336) (lf 96768164659336)) (node (lf 119310502109321) (lf 7969714092754625363980) (lf 119310502109321) (lf 119310502109321)) (lf 1859763)) (node (node (lf 5435957261) (lf 1116976278525280280) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1026926274868248640) (lf 132503030849709) (lf 132503030849709)) (node (lf 696403) (lf 8781559987581718446100) (lf 696403) (lf 696403)) (lf 3211535)) (node (node (lf 48929945346069) (lf 136347495530524) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911211163) (lf 128649974677580) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 122056528871456) (lf 1859683) (lf 1859683)) (lf 3309935)) (node (node (lf 14966841503) (lf 8633913994989921583156) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 81372987424776) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 122058542137406) (lf 131407411962059) (lf 131407411962059)) (lf 100064886947894)))) (node (node (node (node (lf 155655) (lf 1116998269764829248) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 98962086985780) (lf 2886000675) (lf 2886000675)) (node (lf 125357748953282) (lf 130851011411976) (lf 125357748953282) (lf 125357748953282)) (node (lf 110621361578709332299202606) (lf 130856380121176) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13490135177) (lf 810731501447970840) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 9371981917422762115126) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 5682272796012252938260) (lf 44535388921925) (lf 44535388921925)) (lf 1144050661371723958)) (node (node (lf 1812111379) (lf 9150666008041444212760) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9371981922920320254016) (lf 12550840499) (lf 12550840499)) (node (lf 5570617367) (lf 122055857782806) (lf 5570617367) (lf 5570617367)) (lf 3277089)) (node (node (lf 972861642219094152) (lf 1144046255204073500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405495) (lf 1035953265466703956) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778552356) (lf 93469628776486) (lf 6778552356) (lf 6778552356)) (lf 1116976278524854279))) (node (node (node (lf 1335435) (lf 136347495530503) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 9150620987438333214772) (lf 15369281699) (lf 15369281699)) (node (lf 8486430125394151096454) (lf 7969930263337716285448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017742) (lf 8781650082664010203198) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017446539126980612) (lf 9371765728147973521432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8633977048683239768122) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 90169885884436) (lf 7449731143) (lf 7449731143)) (lf 140203773386943)) (node (node (lf 29139004465171) (lf 1116991671687872540) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148162724) (lf 1053952271081701448) (lf 12148162724) (lf 12148162724)) (node (lf 14564270233) (lf 87971265249306) (lf 14564270233) (lf 14564270233)) (lf 3211569)) (node (node (lf 18143888236565) (lf 9371846803936382615596) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751548590) (lf 1053967664244621402) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 131407143526567) (lf 7674755353052736733222) (lf 131407143526567) (lf 131407143526567)) (lf 9328869404))) (node (node (node (lf 4630814725) (lf 136348770959450) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 8486367065097252634678) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125765) (lf 5903651734897633214476) (lf 119310502125765) (lf 119310502125765)) (lf 132507124760752)) (node (node (lf 1433739) (lf 8412616101106624823320) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 9371981919621785370682) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 114359142055956) (lf 62127843418129) (lf 62127843418129)) (lf 3211529)) (node (node (lf 3691192343) (lf 105558753935388) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161174) (lf 8855473093253559795784) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139652943691934) (lf 7453376403172240179226) (lf 139652943691934) (lf 139652943691934)) (lf 3162443)) (node (node (lf 4228112407) (lf 7379517383576880857140) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 9150666049822886068324) (lf 12953452704) (lf 12953452704)) (node (lf 2040037) (lf 111062486171696) (lf 2040037) (lf 2040037)) (lf 1144008872681259052))) (node (node (node (lf 1122439) (lf 900803493189877784) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1026920777310175286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399305) (lf 7453232280287582666764) (lf 14027399305) (lf 14027399305)) (lf 8523817079)) (node (node (lf 3288604689) (lf 1053925882802634776) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1026926274868314176) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 7453178242589612261398) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 18143619751945) (lf 131948912214044) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155389082) (lf 136347495645260) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181492323) (lf 7674755349754201849888) (lf 7181492323) (lf 7181492323)) (lf 9328361479)) (node (node (lf 35736342732825) (lf 864790090541957172) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 7969669054559328321544) (lf 15235375299) (lf 15235375299)) (node (lf 130857656139978) (lf 114362363281476) (lf 130857656139978) (lf 130857656139978)) (lf 1053942377691824182)))) (node (node (node (node (lf 548883) (lf 109960491597896) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1080962874132299828) (lf 11476983971) (lf 11476983971)) (node (lf 125357547602052) (lf 7674701293364533772296) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090831) (lf 7674728344649111994430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352267) (lf 8633886957998994522136) (lf 352267) (lf 352267)) (node (lf 26391299260428) (lf 9372026953419035902006) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 6272586620770541846548) (lf 43985633099844) (lf 43985633099844)) (lf 8121139288)) (node (node (lf 10134659219) (lf 94563637493788) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9372062987713613070400) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 7453367393773962166294) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 32437673631771) (lf 9150395803058917769260) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691372703) (lf 1144039658134208596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 104464745218086) (lf 1892455) (lf 1892455)) (lf 94567328481308))) (node (node (node (lf 1597603) (lf 126450682986507) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9371999930721760002100) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 6272559594774731063308) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 7969930296323065118788) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 79174300680324) (lf 8412553050711841521688) (lf 79174300680324) (lf 79174300680324)) (node (lf 4228243499) (lf 1026922976333365306) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 91269397528596) (lf 14966989007) (lf 14966989007)) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 100061195714588) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148048020) (lf 1026930672914874440) (lf 12148048020) (lf 12148048020)) (node (lf 51683154083914) (lf 91269800181786) (lf 51683154083914) (lf 51683154083914)) (lf 3211583)) (node (node (lf 17594132414484) (lf 1026915279752036396) (lf 17594132414484) (lf 17594132414484)) (node (lf 9371806279240076607646) (lf 1117019159478976602) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16175128805) (lf 7453277332776530870314) (lf 16175128805) (lf 16175128805)) (lf 131950724382748))) (node (node (node (lf 13221568645) (lf 1117018060974129252) (lf 13221568645) (lf 13221568645)) (node (lf 1368229) (lf 8412616117599299239990) (lf 1368229) (lf 1368229)) (node (lf 14027399367) (lf 7010456379322219577356) (lf 14027399367) (lf 14027399367)) (lf 811091)) (node (node (lf 1433759) (lf 9150485864056349065240) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 900825484228100160) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540187664) (lf 7453340371076686266388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 109956800512028) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 9150639012831959007304) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967054545) (lf 7453250305681208459296) (lf 14967054545) (lf 14967054545)) (lf 3178833)) (node (node (lf 10805829783) (lf 8412535051706494795828) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 9150666050922397696102) (lf 5033746499) (lf 5033746499)) (node (lf 2040009) (lf 7453340386469849055280) (lf 2040009) (lf 2040009)) (lf 98961684070411))) (node (node (node (lf 1122313) (lf 1035911484024258584) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 1116992771199762486) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 107761535320076) (lf 50033081294923) (lf 50033081294923)) (lf 8523800679)) (node (node (lf 10805715085) (lf 1026904284635807768) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 1116998268757901376) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 91269531746326) (lf 46734814781461) (lf 46734814781461)) (lf 3162391)) (node (node (lf 88520954929301) (lf 126450683035676) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356244535) (lf 1117018059967332428) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 91270471270436) (lf 15369789603) (lf 15369789603)) (lf 810731504870522904)) (node (node (lf 10625612834976808796176) (lf 900818886621462580) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530236715075) (lf 7010501413119470108680) (lf 55530236715075) (lf 55530236715075)) (node (lf 1071985919098699946) (lf 114362497499206) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1035930178205564986)))) (node (node (node (node (lf 1138821) (lf 1035937874518523976) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 1035926877187555380) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 7305793433487435923464) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203907735727) (lf 7674737351848366751806) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1400971) (lf 6863008534118911098904) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8412580091001303466042) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 6051252713483388846100) (lf 5436465227) (lf 5436465227)) (lf 2089087)) (node (node (lf 10403111059) (lf 819754091852234780) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 1035937872303718472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901705) (lf 7969885235038023893014) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 7379562415175108132908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 1144040757645852756) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911075) (lf 114360350015526) (lf 16040911075) (lf 16040911075)) (lf 102263909990428))) (node (node (node (lf 1409359877) (lf 136348770959444) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 837769591886659638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 7453151215494289850380) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584202832) (lf 8191327255104513048646) (lf 7584202832) (lf 7584202832))) (node (node (lf 385055) (lf 864774696976515096) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1080966172667183162) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 7453250299084138692628) (lf 16040714443) (lf 16040714443)) (lf 3195139)) (node (node (lf 99516071190661) (lf 1080963973643681820) (lf 99516071190661) (lf 99516071190661)) (node (lf 531458844581576726) (lf 1117002666804461640) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 423388398255423514) (lf 7453277323980437848090) (lf 423388398255423514) (lf 423388398255423514)) (lf 3195205)) (node (node (lf 1302559) (lf 1144008871808499756) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 1144050653250650202) (lf 4362584096) (lf 4362584096)) (node (lf 1974503) (lf 118758665027626) (lf 1974503) (lf 1974503)) (lf 139647305891868))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 9150485880549023481910) (lf 11879620745) (lf 11879620745)) (node (lf 13490512009) (lf 6272613637970259607564) (lf 13490512009) (lf 13490512009)) (lf 2023651)) (node (node (lf 1187857) (lf 1026904284635693080) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8855337980866691924032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027399313) (lf 7453376399873705295892) (lf 14027399313) (lf 14027399313)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 1117002666804314140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34088820228122) (lf 9372062992111659581512) (lf 34088820228122) (lf 34088820228122)) (node (lf 1777825) (lf 108862389141536) (lf 1777825) (lf 1777825)) (lf 3293521)) (node (node (lf 12819095707) (lf 9150404814656219037748) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 9372063014101892137072) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 108864402407486) (lf 60480320979018) (lf 60480320979018)) (lf 1116991672963498036))) (node (node (node (lf 9740205143286557491204) (lf 6641602569237720039448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 1053942375477100598) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 122055186694156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647)) (node (node (lf 11879456905) (lf 8634103130781108699160) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1080969471202115648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 396363501956268052) (lf 96767089967126) (lf 396363501956268052) (lf 396363501956268052)) (lf 3162395)) (node (node (lf 119307817394327) (lf 1035953265466703900) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823350956079) (lf 1117024657037197388) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442819) (lf 114360215797796) (lf 15772442819) (lf 15772442819)) (lf 900803497418096664)) (node (node (lf 106113677861009) (lf 8633977045384704884788) (lf 106113677861009) (lf 106113677861009)) (node (lf 55530505183301) (lf 7453250292487068925960) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 114362765934666) (lf 69826572574823) (lf 69826572574823)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 155653) (lf 105559156588551) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1026919677798481972) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 114358336749576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324271) (lf 122059750096976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268844169) (lf 6862999526919656341528) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 9150611981338590085174) (lf 26941055131685) (lf 26941055131685)) (node (lf 128656686538890) (lf 7453367388276404027404) (lf 128656686538890) (lf 128656686538890)) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 9371981900930087698456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 9371972915721065496640) (lf 3557187603) (lf 3557187603)) (node (lf 6376071191) (lf 111060741341206) (lf 6376071191) (lf 6376071191)) (lf 3178785)) (node (node (lf 119307817394313) (lf 1117019159478976540) (lf 119307817394313) (lf 119307817394313)) (node (lf 96111964126363120197550110) (lf 131948912263252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798148) (lf 7453367401470543560740) (lf 6778798148) (lf 6778798148)) (lf 83572212580376))) (node (node (node (lf 1335431) (lf 1144024265575612488) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 9150611980239078457396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127007083520195) (lf 7969885227341442498568) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203773485231) (lf 7969930293024530235454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 8486322012608304431128) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634421388) (lf 900822186095870010) (lf 96768634421388) (lf 96768634421388)) (node (lf 6375989323) (lf 7453205263087864905748) (lf 6375989323) (lf 6375989323)) (lf 69826371108926)) (node (node (lf 7748434236364146507923) (lf 1035926877187244060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 109957203263560) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426865689) (lf 7969930271034297679894) (lf 66526426865689) (lf 66526426865689)) (lf 3260715)) (node (node (lf 102265185853578) (lf 8486403088396713525292) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551833775) (lf 1144046255204073556) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577781959) (lf 7453340380972290916390) (lf 16577781959) (lf 16577781959)) (lf 5637373963))) (node (node (node (lf 4630618117) (lf 128652189450330) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 864791189650931766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7231799293808627335180) (lf 48933166948361) (lf 48933166948361)) (lf 16175194289)) (node (node (lf 1433745) (lf 900803493458673688) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 9150611983537613340730) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434573) (lf 107762072190996) (lf 62127843434573) (lf 62127843434573)) (lf 3326211)) (node (node (lf 98966046916740) (lf 1080966172666970140) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 9150611991234194735176) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523604047) (lf 118757591285786) (lf 8523604047) (lf 8523604047)) (lf 3227975)) (node (node (lf 2080595991) (lf 9150638997438796218412) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 8855491123045232099428) (lf 12953567408) (lf 12953567408)) (node (lf 16175112393) (lf 7969903260431649685546) (lf 16175112393) (lf 16175112393)) (lf 1053936880133685292))) (node (node (node (lf 188423) (lf 774702701744455704) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1116992771199696950) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 90169349013516) (lf 13490495625) (lf 13490495625)) (lf 1728691)) (node (node (lf 2214731785) (lf 83568924196888) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1053947873035124800) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 8781623037976501747732) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 18143619768329) (lf 6040485916) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 131948912214092) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 7453340377673756033056) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 9150422829054728552500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 7453151213295266594824) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 130854635290686) (lf 131407411962027) (lf 131407411962027)) (lf 100064886997046)))) (node (node (node (node (lf 548871) (lf 1116998270033264704) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1026919677798547508) (lf 11476967587) (lf 11476967587)) (node (lf 109964384813188) (lf 7231979435594699227144) (lf 109964384813188) (lf 109964384813188)) (node (lf 110621361574202983892762670) (lf 130856782774366) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7379382255801213173892) (lf 810731501850624024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26391299309604) (lf 9150639002936354357302) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 5903633724897170210836) (lf 44535388921869) (lf 44535388921869)) (lf 2039929)) (node (node (lf 5570207763) (lf 9372062965723380514840) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 8855491103254022799424) (lf 12148170915) (lf 12148170915)) (node (lf 6375923735) (lf 130851950936086) (lf 6375923735) (lf 6375923735)) (lf 3326241)) (node (node (lf 972865490711134344) (lf 1144050653250650140) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691405471) (lf 1053967664244621396) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789637) (lf 7453250308979743342630) (lf 15369789637) (lf 15369789637)) (lf 1116976279532273688))) (node (node (node (lf 1597579) (lf 136348502523980) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 9371981916323250487348) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035937878814244998) (lf 8191327221019652587528) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9372026984762366017710) (lf 7674737355146901635140) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017453136398098442) (lf 7084387477402337886232) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 9150485882748046737466) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 7010501419716539875348) (lf 7449862223) (lf 7449862223)) (lf 140204243271902)) (node (node (lf 29139004497941) (lf 1144013269854748700) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148162708) (lf 1080973869248577608) (lf 12148162708) (lf 12148162708)) (node (lf 16711884953) (lf 7010483408616565243930) (lf 16711884953) (lf 16711884953)) (lf 3244337)) (node (node (lf 18143888236557) (lf 1026915279751970860) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751548574) (lf 1080989262411497562) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 135805726941383) (lf 7969903258232626429990) (lf 135805726941383) (lf 135805726941383)) (lf 125353654517788))) (node (node (node (lf 9463472261) (lf 139646433181707) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9150449851752004452406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 6051225687487578062860) (lf 13490512069) (lf 13490512069)) (lf 974947)) (node (node (lf 1695883) (lf 8486403077401597247512) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 9150639005135377612858) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 118757188632596) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 1053947873035026460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 9150620998433449492552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 91270202834976) (lf 1827033) (lf 1827033)) (lf 3195211)) (node (node (lf 6375596055) (lf 819754093328646196) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 9372026978707803340900) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 114361021104176) (lf 1876169) (lf 1876169)) (lf 864790088797028363))) (node (node (node (lf 1237127) (lf 83568521084952) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 1035927976699134006) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270217) (lf 93467883945996) (lf 14564270217) (lf 14564270217)) (lf 8121147495)) (node (node (lf 5436088337) (lf 1080947480969510936) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 1035933474257272896) (lf 16174686381) (lf 16174686381)) (node (lf 14161559698) (lf 87970996813846) (lf 14161559698) (lf 14161559698)) (lf 3195157)) (node (node (lf 48930482233365) (lf 136347495596060) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816283967642) (lf 1035953265466703948) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913024067) (lf 7969903254934091546656) (lf 6913024067) (lf 6913024067)) (lf 83571943637016)) (node (node (lf 35736342732817) (lf 8486367063997741006900) (lf 35736342732817) (lf 35736342732817)) (node (lf 8338874188302428700867) (lf 7453178234893030866952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857656139946) (lf 118760409858116) (lf 130857656139946) (lf 130857656139946)) (lf 1116992771199516679)))) (node (node (node (node (lf 548899) (lf 1026930675263766600) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1116991671688134708) (lf 12013887651) (lf 12013887651)) (node (lf 125357748953220) (lf 7969849198544423469064) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507192090799) (lf 7969876249829001691198) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 614411) (lf 8855247886883911794712) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 9372062982216054931510) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336164282380) (lf 84672327663636) (lf 42336164282380) (lf 42336164282380)) (lf 991320)) (node (node (lf 10403094675) (lf 1026915279751708700) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 109956800544840) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 7674728322658879438870) (lf 5973385289) (lf 5973385289)) (lf 3162407)) (node (node (lf 50031738724379) (lf 7379517379178834346028) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 1053968763756265556) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 107763280150566) (lf 61029808136231) (lf 61029808136231)) (lf 98965106622492))) (node (node (node (lf 7158066364012550996100) (lf 131950724382804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 9150666023434607001652) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 81373255860236) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372022478413690945710) (lf 8191327254005001420868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 94567664820362) (lf 9150422813661565763608) (lf 94567664820362) (lf 94567664820362)) (node (lf 7449468971) (lf 1116994970222952506) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7453232284685629177876) (lf 16040730831) (lf 16040730831)) (lf 1148553160883421374)) (node (node (lf 83417800140907063963435012) (lf 1026920777309929500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 1035937872303833160) (lf 1499191) (lf 1499191)) (node (lf 51683154083866) (lf 7453232287984164061210) (lf 51683154083866) (lf 51683154083866)) (lf 3244351)) (node (node (lf 17594132414476) (lf 1035922479140995116) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581121) (lf 1144040757645852762) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 104465013653546) (lf 16711999717) (lf 16711999717)) (lf 136347495137287))) (node (node (node (lf 10000375941) (lf 1117018061242564708) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 8486403093894271664182) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614601) (lf 7231817308207136849932) (lf 114912455614601) (lf 114912455614601)) (lf 811059)) (node (node (lf 1695903) (lf 9371846792941266337816) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 8412616123096857378880) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 7453367392674450538516) (lf 14027448521) (lf 14027448521)) (lf 3178765)) (node (node (lf 711652314142883974) (lf 1026930672914726940) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 32439015923739) (lf 9371999941716876279880) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967054497) (lf 7453277327278972731424) (lf 14967054497) (lf 14967054497)) (lf 3211601)) (node (node (lf 12819112095) (lf 8486322028001467220020) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 9372063008604333998182) (lf 6644359235) (lf 6644359235)) (node (lf 1117024664420122824) (lf 7969876242132420296752) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 98965375320116))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969052184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 1144014369366638646) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 111060070252556) (lf 58829174317131) (lf 58829174317131)) (lf 1040503)) (node (node (lf 11879456909) (lf 1053925882802683928) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 1144019866924777536) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 7453232285785140805654) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 84122774184073) (lf 131948912263196) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956091) (lf 1117019159478976588) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772475619) (lf 93469494558756) (lf 15772475619) (lf 15772475619)) (lf 810731505138958360)) (node (node (lf 10625612834976808763408) (lf 900818887158333492) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 46734412128323) (lf 91268592222216) (lf 46734412128323) (lf 46734412128323)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)) (lf 1053944576715079738)))) (node (node (node (node (lf 1204357) (lf 1053952273028038728) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1053941275965472820) (lf 55528894275619) (lf 55528894275619)) (node (lf 6912811079) (lf 7674728314962298044424) (lf 6912811079) (lf 6912811079)) (node (lf 140203773485287) (lf 7969885257028256448574) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1663115) (lf 7084369463003828371480) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 8486367067296275890234) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 6272613642368306118676) (lf 5436465223) (lf 5436465223)) (lf 69826438225983)) (node (node (lf 12013723795) (lf 900818886352863260) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1053952271081635912) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 7674755344256643710998) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 85232590957989897477251082) (lf 864785692092792876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309471) (lf 1080992560946430036) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007367) (lf 118758396592166) (lf 15504007367) (lf 15504007367)) (lf 105557411463179))) (node (node (node (lf 2483101701) (lf 139646433132555) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7674512144379207122956) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584202800) (lf 8781650089261079969866) (lf 7584202800) (lf 7584202800))) (node (node (lf 81605370723245044590002182) (lf 8486367048604578218008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1116994970223018042) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 96766955749396) (lf 14966972615) (lf 14966972615)) (lf 3227907)) (node (node (lf 810731505810817156) (lf 1116992771199516700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 1144024264971337800) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 104463939911706) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 2214846491) (lf 1116987273641672748) (lf 2214846491) (lf 2214846491)) (node (lf 35738289045536) (lf 8634112179761805312100) (lf 35738289045536) (lf 35738289045536)) (node (lf 16711999689) (lf 130853293113386) (lf 16711999689) (lf 16711999689)) (lf 819749699509993516))) (node (node (node (lf 13221666949) (lf 1117021359777448042) (lf 13221666949) (lf 13221666949)) (node (lf 1450149) (lf 9371846809433940754486) (lf 1450149) (lf 1450149)) (node (lf 14027399365) (lf 87970325725196) (lf 14027399365) (lf 14027399365)) (lf 2023635)) (node (node (lf 1140957193) (lf 1035911484024651800) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 9150485886046581620800) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948497) (lf 7969885233938512265236) (lf 16174948497) (lf 16174948497)) (lf 3293453)) (node (node (lf 1253401) (lf 1144024264971190300) (lf 1253401) (lf 1253401)) (node (lf 32438948806682) (lf 6040485964) (lf 32438948806682) (lf 32438948806682)) (node (lf 1712289) (lf 111061412429856) (lf 1712289) (lf 1712289)) (lf 3342673)) (node (node (lf 14966579355) (lf 9371765743541136310324) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 76974940848136) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 111063425695806) (lf 60480320978986) (lf 60480320978986)) (lf 837769595577647158))) (node (node (node (lf 9740205143287027277830) (lf 7379472332187444281368) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695816810634) (lf 1116992771199811638) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 130851279847436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974903)) (node (node (lf 14026940553) (lf 8855464059666025971736) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1116998268757950528) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 7453277321781414592534) (lf 46734747664404) (lf 46734747664404)) (lf 3195163)) (node (node (lf 119307280507017) (lf 1080989262411497500) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823350956063) (lf 1144050653250650188) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442787) (lf 118758262374436) (lf 15772442787) (lf 15772442787)) (lf 83571944095768)) (node (node (lf 10805780625) (lf 8855337974269622157364) (lf 10805780625) (lf 10805780625)) (node (lf 55531042054213) (lf 104462731952136) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856897103) (lf 118760812511306) (lf 62129856897103) (lf 62129856897103)) (lf 1144016569262653498))))) (node (node (node (node (node (lf 286725) (lf 1035933474257108999) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1053941275965358132) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 118756383326216) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291535) (lf 130855843250256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 110511187435657) (lf 7379508360984463310872) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 9371972910223507357750) (lf 26941055131661) (lf 26941055131661)) (node (lf 128656485138570) (lf 7969876222341210996748) (lf 128656485138570) (lf 128656485138570)) (lf 17114783927)) (node (node (lf 1204243) (lf 9150638986443679940632) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8634112159970596012096) (lf 3959873587) (lf 3959873587)) (node (lf 5973270551) (lf 114359276273686) (lf 5973270551) (lf 5973270551)) (lf 3211553)) (node (node (lf 720660063086346376) (lf 1117021358502264860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96114251527134608856825886) (lf 136347495645268) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778798116) (lf 7969876235535350530084) (lf 6778798116) (lf 6778798116)) (lf 1035911486239457304))) (node (node (node (lf 1597575) (lf 6040420363) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 8634112153373526245428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 8191246156226359771144) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773452495) (lf 8191291221909447508030) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 80999653353768227677749252) (lf 8633895965198249279512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8412616119798322495546) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 6272631656766815633428) (lf 7449731147) (lf 7449731147)) (lf 140204310388959)) (node (node (lf 1220629) (lf 1053941275965161500) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 1026930672914825288) (lf 3557064724) (lf 3557064724)) (node (lf 66526426767385) (lf 6051252716781923729434) (lf 66526426767385) (lf 66526426767385)) (lf 3309867)) (node (node (lf 102264984453258) (lf 8855337969871575646252) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551833759) (lf 1144050653250650196) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 8191210143922015158310) (lf 15503777959) (lf 15503777959)) (lf 9328820252))) (node (node (node (lf 2483200005) (lf 136347495645191) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 864791190053584950) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852041) (lf 7453160222693544607756) (lf 48933703852041) (lf 48933703852041)) (lf 132507191877809)) (node (node (lf 1695889) (lf 900803493995544600) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9371972912422530613306) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 108861583835156) (lf 62127843434569) (lf 62127843434569)) (lf 3350935)) (node (node (lf 98966248267908) (lf 1116994970222805020) (lf 98966248267908) (lf 98966248267908)) (node (lf 855784546461073558) (lf 9371972920119112007752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17114587343) (lf 122056126218266) (lf 17114587343) (lf 17114587343)) (lf 3293511)) (node (node (lf 4228112411) (lf 9150666019036560490540) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 9150639028225121796196) (lf 12953567392) (lf 12953567392)) (node (lf 1974501) (lf 107763951239216) (lf 1974501) (lf 1974501)) (lf 1116987273641295879))) (node (node (node (lf 319495) (lf 819738698689249304) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 1144014369366573110) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564335817) (lf 7010501415318493364236) (lf 14564335817) (lf 14564335817)) (lf 135255098540210)) (node (node (lf 3288473609) (lf 1026904284635758616) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 1116998268757835840) (lf 16174686383) (lf 16174686383)) (node (lf 745555) (lf 6272586621870053474326) (lf 745555) (lf 745555)) (lf 3260687)) (node (node (lf 48930482233367) (lf 125351037141020) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454634) (lf 136347495596108) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181475939) (lf 7969876233336327274528) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 1318945) (lf 7379562419573154644020) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 82472499068936) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 108864805060676) (lf 131407411765419) (lf 131407411765419)) (lf 1026920779927552054)))) (node (node (node (node (lf 548875) (lf 109956800512007) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 1035926877187506228) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 7305766411889671651336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090855) (lf 7305793463174249873470) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 106507) (lf 8412526029114077249560) (lf 106507) (lf 106507)) (node (lf 26391299309580) (lf 9371999931821271629878) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 82473304375316) (lf 42336231399437) (lf 42336231399437)) (lf 8121139288)) (node (node (lf 1812127763) (lf 810742494416699420) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150639008433912496192) (lf 12148170899) (lf 12148170899)) (node (lf 531476438982475846) (lf 7305766419586253045782) (lf 531476438982475846) (lf 531476438982475846)) (lf 3178789)) (node (node (lf 972865490711117960) (lf 7379508371979579588652) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200686117051) (lf 1080989262411497556) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369543845) (lf 96768163708966) (lf 15369543845) (lf 15369543845)) (lf 1116976279800709144))) (node (node (node (lf 1335443) (lf 136348770959436) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 8855491096656953032756) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177416278150) (lf 5534689831825006821388) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8855513644349823500462) (lf 7969885260326791331908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95117487743109) (lf 7379535382582227583000) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 9371846811632964010042) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 7231862348601457147924) (lf 14027448523) (lf 14027448523)) (lf 140204243271870)) (node (node (lf 46731190542357) (lf 864791188308672540) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 1117002666804412488) (lf 99517749035156) (lf 99517749035156)) (node (lf 136354006106264) (lf 7453205266386399789082) (lf 136354006106264) (lf 136354006106264)) (lf 3260721)) (node (node (lf 15944730714125) (lf 1035922479140929580) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751483038) (lf 1117018059967332442) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805726941351) (lf 8191264187117543702566) (lf 135805726941351) (lf 135805726941351)) (lf 126453166161948))) (node (node (node (lf 10000343173) (lf 139647305891930) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 900819986133090358) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 6272586616372495335436) (lf 110514274869385) (lf 110514274869385)) (lf 974931)) (node (node (lf 1302663) (lf 8633977029991542095896) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 9150666026733141884986) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 122055723565076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260681)) (node (node (lf 100615582834835) (lf 1116998268757737500) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 9371981927318366765128) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827025) (lf 7453232291282698944544) (lf 1827025) (lf 1827025)) (lf 3244363)) (node (node (lf 6375858207) (lf 819754093865517108) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 2040049) (lf 118759067680816) (lf 2040049) (lf 2040049)) (lf 98965375254580))) (node (node (node (lf 1368199) (lf 83568923738136) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1053942375477051446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7969930299079227113608) (lf 7453250294686092181516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 991351)) (node (node (lf 5436219409) (lf 1116976278525345816) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1053947873035190336) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369477) (lf 7453205264187376533526) (lf 48933972369477) (lf 48933972369477)) (lf 3227925)) (node (node (lf 48929945329673) (lf 139646433132572) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 1053967664244621388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 8191264183819008819232) (lf 15504023779) (lf 15504023779)) (lf 83572212072472)) (node (node (lf 87045020344130017658339344) (lf 8633941016587685855284) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 87970057289736) (lf 1613893) (lf 1613893)) (node (lf 130857655943338) (lf 130855037943876) (lf 130857655943338) (lf 130857655943338)) (lf 1116992772206690358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930672914726923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1144013269855010868) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 8191210127429340741640) (lf 43435608825923) (lf 43435608825923)) (node (lf 140203907735783) (lf 8781532989073698357310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155211) (lf 9150395792063801491480) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 7379562422871689527354) (lf 97318390292621) (lf 97318390292621)) (node (lf 43985633050636) (lf 7010456383720266088468) (lf 43985633050636) (lf 43985633050636)) (lf 16712130777)) (node (node (lf 12013707411) (lf 1035922479140667420) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 109957203198024) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 7969876227838769135638) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 32437673615379) (lf 9150404810258172526636) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200686117039) (lf 1080990361923141716) (lf 140200686117039) (lf 140200686117039)) (node (lf 531485236082262086) (lf 108862791794726) (lf 531485236082262086) (lf 531485236082262086)) (lf 98965375057948))) (node (node (node (lf 1089541) (lf 136347495596039) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 9372062981116543303732) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 7010429357724455305228) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 7674755370644922777670) (lf 1974385) (lf 1974385))) (node (node (lf 94567463469188) (lf 9371783742546483036184) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228243495) (lf 102260621869114) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 93468420816916) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 1035927976698888220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307581975) (lf 1053952271081750600) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154018330) (lf 93468823470106) (lf 51683154018330) (lf 51683154018330)) (lf 3277119)) (node (node (lf 15944663597068) (lf 1080958476085788716) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356162593) (lf 1117021358502264922) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023753) (lf 111062083518506) (lf 15504023753) (lf 15504023753)) (lf 136348502523932))) (node (node (node (lf 11074117765) (lf 1144039658738401380) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 8633977046484216512566) (lf 1450151) (lf 1450151)) (node (lf 14564270279) (lf 7453178237092054122508) (lf 14564270279) (lf 14564270279)) (lf 679987)) (node (node (lf 1695919) (lf 83568521478168) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 8486403099391829803072) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948559) (lf 7674728321559367811092) (lf 16174948559) (lf 16174948559)) (lf 3195149)) (node (node (lf 819738705199775878) (lf 1035937872303685660) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34088820293674) (lf 9150666034429723279432) (lf 34088820293674) (lf 34088820293674)) (node (lf 14966988961) (lf 104464342564896) (lf 14966988961) (lf 14966988961)) (lf 3244369)) (node (node (lf 14966595743) (lf 8633895980591412068404) (lf 14966595743) (lf 14966595743)) (node (lf 5570650179) (lf 9150666053121420951658) (lf 5570650179) (lf 5570650179)) (node (lf 1925227) (lf 8191264192615101841456) (lf 1925227) (lf 1925227)) (lf 98962086723595))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278524887064) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 1026920777310224438) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060803) (lf 114358605185036) (lf 50032947060803) (lf 50032947060803)) (lf 8523800631)) (node (node (lf 14026940557) (lf 1116976278525394968) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 1026926274868363328) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 93468555034646) (lf 48384216547396) (lf 48384216547396)) (lf 3277079)) (node (node (lf 119307280507029) (lf 136347495645212) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738356211743) (lf 1144040757645852748) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 96768029491236) (lf 15504007363) (lf 15504007363)) (lf 819738704125280280)) (node (node (lf 10805829785) (lf 8412616116499787612212) (lf 10805829785) (lf 10805829785)) (node (lf 55530505150531) (lf 7453232278088559411208) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929895) (lf 122059079008326) (lf 62129856929895) (lf 62129856929895)) (lf 1116994970222804999)))) (node (node (node (node (lf 1335429) (lf 1080973870792310856) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 1080962874132348980) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151012419) (lf 7969876220142187741192) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411994831) (lf 8191246185913173721150) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155085) (lf 7379517368183718068248) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 9150449853951027707962) (lf 96768634470564) (lf 96768634470564)) (node (lf 6376005711) (lf 87970862596116) (lf 6376005711) (lf 6376005711)) (lf 69826908110942)) (node (node (lf 14161207443) (lf 98961147199516) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 1080973869248512072) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 7969903249436533407766) (lf 8120901657) (lf 8120901657)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 9150449846254446313516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 1117021358502264916) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577847527) (lf 122056931524646) (lf 16577847527) (lf 16577847527)) (lf 109960223064092))) (node (node (node (lf 4630585349) (lf 125351037190155) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8486340043499488362550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 5682272791614206427148) (lf 48933166964745) (lf 48933166964745)) (lf 62129789599792)) (node (node (lf 1187979) (lf 8633941001194523066392) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1144016568389894202) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 7231916391796985692180) (lf 16040714439) (lf 16040714439)) (lf 3260675)) (node (node (lf 83572884127876) (lf 1144014369366392860) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642841239) (lf 8486529204579442917448) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 107762474844186) (lf 6376087631) (lf 6376087631)) (lf 3260741)) (node (node (lf 2214846487) (lf 8486529189186280128556) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 8855473108646722584676) (lf 4362469408) (lf 4362469408)) (node (lf 2040039) (lf 7231979454286396899370) (lf 2040039) (lf 2040039)) (lf 900814488306286599))) (node (node (node (lf 13221798021) (lf 1144042957541720170) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 100061195894838) (lf 1351817) (lf 1351817)) (node (lf 114912455598217) (lf 7010483400919983849484) (lf 114912455598217) (lf 114912455598217)) (lf 2023603)) (node (node (lf 2214731789) (lf 1053925882802569240) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 9371846814931498893376) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 7674755343157132083220) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3326221)) (node (node (lf 18143619768341) (lf 5637767196) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 125351037141068) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564335777) (lf 114359947362336) (lf 14564335777) (lf 14564335777)) (lf 3318163)) (node (node (lf 12819095703) (lf 7379535397975390371892) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 7453115184498247565320) (lf 14161584323) (lf 14161584323)) (node (lf 60480320782378) (lf 114361960628286) (lf 60480320782378) (lf 60480320782378)) (lf 900819990092513334))) (node (node (node (lf 9731907717) (lf 774702704428941336) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 8486529194683838267446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 7231979437793722482700) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17114800375)) (node (node (lf 11879587985) (lf 9150611964845915668504) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8486529200181396406336) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 104463671476246) (lf 48384216432660) (lf 48384216432660)) (lf 3244315)) (node (node (lf 88520954912905) (lf 1117018059967332380) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148527) (lf 125351037190228) (lf 34638576148527) (lf 34638576148527)) (node (lf 8634112179769926238370) (lf 7231979450987862016036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 83568521052171)) (node (node (lf 12953329817) (lf 9150485879449511854132) (lf 12953329817) (lf 12953329817)) (node (lf 55531042086981) (lf 107761266884616) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897071) (lf 122059347443786) (lf 62129856897071) (lf 62129856897071)) (lf 900825487650652224))))))
set_option maxRecDepth 524288 in
private def p31389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c26a4c2b700ce02446db8c1186a6082c13787230eca1c6476044178a7e02f21f8cda51ba635246e08c111a22320403382ab0122082c07381c5021e00e4143826b1dfe1c8c39087270b261d943b4875f0d7a1b34371872b0dba005c03c80bd05b602ac1f88417098e384470c8e551c413bf669a8d3b18ae34e403382b7011e0a1c77e4fa5833e3e8e798826e9f4318443594f319e621c025f4c1c70122019c15b833719fa2fa467c8c4701ce0d4c1058039050e09bc39187210e4e1d943b4875f0d9a1b8c39586dd00ea01e405e82db05b2029c0f58433093218dc2638cef1a3a3d0e08084de8e3735046ee8f9f0e36366239ac2b700ce071c7aa87351d811c6e15b8067038e02446db8d0506a6043c760819f1e861c6a39ac7190eca1cd27cfcd991f3b0cdc68247518e721d427cdc7670df53e6604780e10516010c0534f29802e3ca438d4f978212057c0a64f958062104a7c9c031003a117c2084f9183a603627c7c03308253c3e787826e9ca7014c7294f8d8cee19627c5c2c70c693e2633a86a09f0f12f42d84f858516038475f424180ce0902779c06b1de51b9e37380bc9f07040c25880d89f03139c7264f7f820612cc06c47478e8e02aa7bec2e501b13dee17380d88de31d843784f798c72133a7bbc3b703dd3dd63a186c88d87018c04a86c31ebd3dce14182d89e673ccc0fa4f71800e01d27b7c2b11d811d363b4874c9edb026c15e80d8890b0274242434186820eca244c09d09113dae22184cc9e133c240fa4f69876e25227b3c26f002206627aecf5d09113d9601c80aa9ec73c1c3914f5f8936018c1e98f5e9ec3018c7afc43d08413d7601380d88dc302f437087670d9201e27adcf070ead3d661aa86589eaf1b8405e4ec59d8a09027a5cf4b01793d460318f509eab0d4c1c24f5381ca01f6031807c9ea300f403a4f4f82ca03941558ece9e9b018c7704ef1876e0b72767c0630df21d7c38d823f0022001c76746f980c61b4437c8ef09e971b9c39bc7610e6d3b5605e8ed503e93b6600b80bd1db21aea7a4c75f0e4d3d1e0898f4580da07840aa473d8eca1cf23a4c7390e913d0e3af87028e8f1d1c05e4f418dc602f272dc0bd09a6396c3704f3f9e1207ba79ec06301ba029c03b8f3b9e0e1b6279cc10f029909a61a982689e6f024c1344f3586ea0ee2799cee90e113cc63b087249e5f1d7439c86de9e5b029c795c7270ebe1b72780c09701ea0a6c7804f298ebe1b02793c52509f11ba637480bc9cfb0c04191471f8e3e39f416c4efd84163bf47604f25849e0d22791c1db07653c8612e83c49e3f3c6c1e54f1d860e0e041ac4f1b81e63b92376c6ed0ed21b2a78cc30106b13c5e2a089bc9e2b12d406c4f1381e21baa75cc0c301923ae2788c30106413c3e05e8ed90e413c363b3871e9e171d9438c4f098e123c1e3b286cc9e07019c7814f0581aa0eca776c7211dda0b6a73dc04f1cf53c0e01d80748daf1da436b47298e520b6a780c05701613bfe049806704163bd477ec26b1df71c5c77cc7690e413b9e0338ef4922f06f40d680bd01521d1e37087670da91bae04b804d01611b1e48b8925044225ea361c749017a1b1c37546b98e2a1c6c35c86c30d921d1c77346e58dca02f2773cee700f11d163b287449def1c6c3af87469deb082c1204ef388d60232778c075000a0532777c0a705b21b5c776c7690e553bae04e84af01b11bde37b80bc9dd31d9437a46f78dce1bdc0a647318d861cc2773c00908413b9604b8eb89dc71d9c3794ee180ea3af605e8ebd0d913b7e3b087009dbb1d9c38a4edb8ed21bf23a1c7670e853b663b486e29daf0f041d74ed59d7a1c120d2c09903493b4e05e86e10d721c140f84ed18226054a767c14d00ea1bcc3b386c89d9b1c1c765c7690dd93b0e04d8ec29d931b0c38d4ec78ace176a762c71b017a1b0c3744ec3858a09f20d4c09903513b06105823e8353046c0d44ebf85b21ca605e87291d7b1d9c3704ebb84ba0f2a75cc05501613ade33586a09d6b19cc3504eb3813206a21d6c66b0d210eae1d680d307553ac630b86ae83f707ec757c2f507953ab60f383ca9d5719b43474ea9832a06ca753c66b0d453a9616783b89d47138c27c4ea18cf210742874e9f86120cb274ec6830d313a6e10880349d3319dc3514e9789ce14d274ac14b06753a4e33f86ae9d23199c747c02f006215fa746c217058e09ea745c2c504f10ce633b837906713a2628a8e8789c613da742c01d00621032643cc8705163752741c36906da026c10682c504f53a061c783689cff0ca408b813c9caf0f8c72b4e7d8ece1ca2214c071085139ee03580f902fe023237bc7610ded39e62158e778b3a16943334e7586160caa739c0cd01a200d2108c20f0422199a738c071096e10a2737c0f903a605e41014e6d89820362735c11909d939a624d84d09ccf03e4035818508c60232732c1731cc7044c09f4e618cfe1a6272fc0ff05f5397626687431cb71d9c3a9422d827208b401a4e59858218ca72bc09d096e120a728c09d07ba394272ac4b100e211241ed842a9ca701ac07e845f0119394625784829c9f12c422a84289c9b11e42994e4b842609e2724c4790a71391e26a84db01b1391609181a28d2719c43494e4385aa1902715c30706e60d5a6d3ce2b1c3e16546d34e4184260b0c1264e3f89ce14ca146c2d50519) (ReplayFast.packedGroup 6 0x1da0ccc091033108fe033823e8157023c055426b812609aa0cdc0910335067e048819e884301a421040a7811e029a23ec09508f90676048819c848b019c122424380ce090a0a6c065029911ee04a847a88ff025423f40a9811e02a2056c08f015909be049826e8d7b1d9435e46ef8eca1bba3a0c7671ead1ade3b386b68e771d9c3a547398e721d72395c7390e811c9e3af87628e271d7c389470b8ec21c2a35dc7690d751c463b4873a8d8b1da438840178d8a005a360c6c1002d1afe35f80168d7b1af400b46bb8d76005a35bc6b7002d09b6072806304d91c861a981c705660e1238fc0671edd1c660de8daa8e2b026c746470181363a2a37dc05b1cfd1be60388e4e8907027424140b7812e02da243c09d090d0936037824c8503026c1404279813609e213dc09b04f509f604d827c8deb026c725427f813609fa215c0710855054e036815282b701b40ad408d80d60232058c097016102d604b80b482ab01b40aa46eb813239120d1c0990345069e04c81a6885b01c4216442f80e210ba371c3e31ce11b360298e6687e301bc7204387859a3c5205ec0bd1bb90dde38f826a82af03ac0de820b01220aac033810b02d606ac01d8f030d921d9c35b86fb0e2a005c6d5819b1dea3b042b684eb06aa04a633d8658817b0fc437583871b960ab405e81291a6a315c69c8d2f011e0a1c1058cf48253071c094806702ae2fec6378d5301ce00e41db81ad0e0232ec136815d194909b679f807482af0ab4036820b0df233ac0ab412981220ab46c68bf71a9e31ac1a980e7035a00e414386f4817b36dc6d681d3055a01b404980bd193234d45f68c570076019c10580e7050e09ac39187210e4e1d943b4875f0d9a1c6439586dd1a923b0416c80a702ba04a41bb8153006233f205ec0931b5a074c156806d038e0d4c136820b04de1c8c3b280bd02a605746a540bd855a024c1a9820b04de1c843b486e30e461d9438c86cd0d7a019c0e38031020e1bf45ef80e7017a3bd424c859317ca06bc01d801700f2107c219842b19112f962c98499187600e400b8079083e10cc2158cda97bf2f940d78bde84db024c6358cb5050e042c0d7826d1e6206626d6c1d300da05cc7684387870e372a6d5c091021606ac0cc4da5803a30421c3c3871b6d36462bd8034994b044c5f8c06d02ad1c06073816b03563cfc78143878dd60fc46c883871b32350437cc20b02ba024c15681c706a609bc39087690e0e357460180e708330edc0fa438780da1be41c38bed1a5e10646d28c9888330edc0e080e702d63c24781438780da10646d2838688330ab4049820b06a609bc39087690dc61c8c3b287190d9a1af40e3806702161bf40d58bf101ce00ec05e8ef5002e01e424c8593079a1064219842b1ad10e1e156809304160d4c13787210ed21ccc39586e30e461d9438c81c700ce01b45f28ca501ce0edc05e8ef51de20e1c24c85930c6e17f434d8ce30c660314069870102a51be6156806d17ee34d46a780e7038e0d4c1db86f9196a369608981568df305ac0d586f903dd364604982ad0dd60fc46cc820b19f205740b98d4b0eca1c8c1378d5586a635026a5c6cd180633246a4c0e71e0533f6105806701261c8c39087650ed21af436687190dc6005c03c8ef5017a10642198593093210ac6a54cf983a605660368158982303cc059c09701651c0600e835301260ab404b826f0e421da4058872b1ee51bae6e583f11b3236dc156809304161c043758c1118ae34bc1438cf584d61c843b4872b17d1304610582ad18ea35740708287035a3042675c10702261bf467581ad035630ea675cc61035e3292608c09306a609bc393875f0dba1bf400280a697d30ab45f446eb9a82082c04982ad06a609bc07886eb05061c843b4872b055a35745f4c0eb076e0b6238dc26b0e421da439582d9076a080a380c06d02f2074c0ac46fd8126071c1a98fa303311be6049870b0e0e1d843b487250dfa3d9a37acf2d04d90fc61f88ddd0e0234ec6c88db319fa02440e38353021e0adc105833704de1bcc39187210e4e1d943b4875f0dea1ccc38186f91eaa0e240cc815d076a07ac2a08d551bae03e40eb82028e0336646db8d410416024c156835304de1c8c3b2871900ce0ab47cf8ec08df3071c03383371e710fc61f88ddc8de702447d243f187e21c6c6c88d8d17ee34d467a8f9f021e071c073806306a6024c1568701033e14fc6d786f302ca2fa46a746f3838e039c0318353055a3ce437987670d92018c04986f90ebe1c9c7b8826e97d305a42aa8dac8a7f150429f8f4b07111c0603180930dfe1c043b287610dea1c9479c826d02ca05841418d4f1e3632d238dc3f11f3e0adc033871b17da34ec69c8ceb01ce024c10581cb1e9e3b047678d2f0e3205843b28c990e463c6c141826a8e370adc03380911822071c15b8db319f22fec7a780e71aa63b3c0b4855b1b89105e32d85f087e30fc438d8d4917d236446c68bf71a6a33d463582ad01260d4c03180e7038e00e4143826d0e461c8439387650ed21d7c36686e30dba029c0d68d4f082e36bc2aa85571b5a36ac0b4844700ed105e0738063055a105a5f4c33717d233aa6a4c3f11dfa0fc438d8091038e35246c88d8d17ee33d463582ad06a6018c143826d0e461c843b287690dea1ccc79c838902ca05a42a08d4f1b5a15546d7443180e2)) (q (ReplayFast.packedGroup 6 0xd5403a43d9817a366460181c50562082c0498067083e106c1378353190200e403a86c90d961b3c76e87410dae3b2c385871f1dce0cd41ec8cd31b5a055c6b243d99f360f6220dc2b10126019c3918ef91e0e3c2c7a0807500fa3b9c24c803f007210cc20d8593190a3a2c644441f817a3664601841f1bb90d563648edd1e1a1c7c773826f0cf60d5419d44eb807606ac6c6441f8562082c049806706a609bc3918ef91e023c1c7858f411ea201d403e8ee7093200fc219841b0b2636147458d8887b3042c0d786b7033602a409b856d083e13ac1fa83d897f72fec66441c58562082c0e28d1106a609bc3918f071ea201d467880391b5d071615881c51d9e0cdc6ee4daf9e02311a14dc283053636bc6c04c03980602f27cbc6230d59300e1308c029f2318442f74f858e3e3e0e19a8bf09eff01540594f7380da3e420e2c1c7038a34427b8c1c7037a35927b7c0dd007201d27b5c2b50dc93d9e1da8721066a36b47cf4f6583c60ea27b1c2bf03c63dfa7b0c1e31aa53d5e09f8147022e0caa7aac6330c623d3e2ba85f09b97184c06c40bd817a372a7a5c11302b50e1e0ef806d070d3cfe2c9842a9e7b0554796c03108513bd60f880a91ce31b5c38340bd817a36da136c039035a09b2736c4c11e7d39061a2833f0ccd37f625e84309aa70b347364c6b897a10ba2fec5710be10dde37786d8817b35042fe815d1b32082c15580bd050e09ac7a486dd01c2024c0338377037a06b479686e91aa602b40228c031bd2394c6fd84c51c9517f66a08d9904160aac05e828704d61c9438580e106ee06f40abc1ad03e102f66a08c7506ee366405e85fd1806055c0ae816b02ca332468284c783be336a0abc15700aa39c40de80eb1af2131c06280c301ee37ec635807500fa00fc21e8de91be2338e2c78e4098d703ac1558ef4898f055c02a81bd18d6131a670c3db0e9712f4214415782ae33222fecce101e20ddc6cc80bd19c6060c79e81bd01d637f4722820b01260aac033826b1c961d2c77c86370b263d0424c85fd0a0a38046ff8f3f8d56353a670c0f119c13cf60788ce302ea34126a9c03901ba354a784c0eb036201047844f39896238da798c49101513cb607581ad1e130a1c6a94f0380ba0f6c2064eff896210a277ec30106ad3bde07b80b298d731ac07580f70416019c154809304d6392c3918ef90c6e3c1c7a0807d093210cc26f4ef58d921b3c777870b076a07d273fceef0d9138de1ed84289ba7015405b44c798d606f4075820b00ce0aa4049826b0e96131c3918ef90b263c1c7a0807d0932106c219842f1c6d37161838358898f0aa4049826b1c961c8c77c8f071e82131c03e4ce3809a02340de820b00ce11ac6714d4f859a18ca671c04d011a31ac07582a9012609ac77c8f411bf6127422d8df099c30ddc6cc8ce102ba37146714d4b89ea04da671c0eb037a082c154826b0e4a1c2c6718cc899c30134046846b009a0ddc07581bd1b32082c03382a90126353c026808d00d6025c1bb80bd19c2352c0b68dfb1bfa127422c8df09a970ddc05e809700d633840d5804d1b32082c0de8c6b01d60aa46a5826a9aab1aac2a54d4f8dd23d2473f4d4b9aaa1c92671c1ab03e1338624c8cdf093e12846708ce303c6374a614cd4f07511c6e1ed843086ef36641058093017a0dc41bb80e71852352c61483771b321c6c0808ef49de33bbc3648ef09deb039c10582a91bf631d4143803904d6392c3918f491e0e1b7403c84c90eb93bc603a803918e93bbe1058edd1e1a08fc137833506a20ea238dcc2906ee039c6cc820b055202f438d815d18ea36ae14380391b551c6e10581d518ea039c1548093050e1c6a776c1df02b130a66148d5c9da30d440cc4d3980ae02ca614c377017a039c1b88c291a7235e2762c21104753b0678380789d1b12fc745c3db085534ee07384471a7539fe635826a9ce3039c15482851b5d353e16686ac98530eec6a7437786ee30a47384e79879e1082738c0e118e930a61bb8d5d1ce203bc2ae8c289ce3036c733c04d0165352e63082871a9539560ef8e4f8226054a725c2a91dda09aa722c2831e250dde1bb8c029c830f6c22684109c331aac16683b086ef0ddc6e2c2851b89375e017811d065a08ea6e9c2cd01b10dde05e83771b31371612f8d7886ef082c04983771b830dc41dd4db39e0e01d26d7c209007a36ae1358f6300e9363603a86cf1aab1c2c0f84d53814e3cac1354d4f81260a1410483769a970eec1bb43e187c20f7c3334d4983921d0269dc6390942133a69cc057182134d60ea82029a5f0bfc1904bfb835e2fea67ec2ab17ef0384021828b17ed33d61fd8ceb8992124a66dc11302a932d61fc84f6993310cc217473384de3be43994bfb82161bf205ecd99017a0cd45fd8dd31a7636cc1a7c2b306a6082c13787231e1608fa1a3c3470cbe0d3a5fdcbfb1b6d31ae14180b098af3bdc2104bfb9b320aac05e833504161c7c38b8ef904de35546ee453f839e14fa1bbc2a906ed2fde0478eee97db023c7c24747811e1d1a5f2c0671d89245e06f891697bf01c473c46c389461b0a35cc0690d7108b609d822c8dfb0acc37e4269812609a23b4c0e91ed51d9e24f84d28ecb023c79e4763837e3e5a3b0c0711f051d7e24e8f608ebb023c7b2474b85623bfa03cc06300f101d6031807480f7018c03d407780c6) (ReplayFast.packedGroup 6 0x3eee0ed83631d653ee60ea80d89f6f03fc0eb80d89f6b332c2218cc49f6712fc2174fb18c9212c426f4295857a0a547d7c20d04f13eb60ea82bf07820ea27d5c05101193ea62fd8b569f4f139429a4fa58ace16227d1cf6701b202641b64c39891a122c61c4f9f85aa0ee27cec2851e6d05262ec81489f0b00e424680a89f0714c423d4f2b850e3caa68bc4470886345a795c0a71e563cda7bacdb30db13dc679d80a69a9701246a54f6781360b1406c46ed888a13d403b86ed026d3d460908eb29e47017c01a4f0f84120a2479b4ef781f206140464ef18aee1a243334eef85520824142826a85bb18e416e4ecf83b2046c0ad4daf896e36ba73fc3630e0139c62ee8e4b86e209941b34e3d86220d9a711c2bf07653886130818c9c23159432c4e018aca161a6ffc2e9079537c6117832a828f04547594141828e00740a04ddd8bf21a826dbc2c5076136be1f1842a882b138c27e440b8816008420a4dab80b236961ee840c9b23198c2c84d8d86160db229dc5410a75362611b832e9b0b08dc1994d818116063a6bcc2ff06f20cea6b7c309065d35b613a836c9ad715c42f54d69812202546304d658cd61a3a6aec2f70795350638887549a6b13e4327868e8c37186c06c4d2385aa0a3a690c133036d347e28b868e9067024404a88329a3309d42f64d118cde1a3a421c27506cd20ce4198c6110853416178864a86bb0c041ae4cf1841a09ea677c0950126322264cc2e9078932262b385e098c3139429c4c03858a0d8c7914737812e03cc06c473387b6112c214472580b202ca390c4211eea01e237ec1b1014d1bce2ba85ea8c0f00fc21c84211eea01da2d6c1a3003a02ca2d4c2c10c8e12d431745438046068a0d4c1d9035114fe32282fa871314ac2b0434f814e39c40f8426f82420c2c759424581ce0ac41058daa838b04540ddc1d11d6506760718045092202aa0a4c2850412392a05ecdb718c235040dd8c03029205740e280bd098e0672088c1df02a902f605e81491b32300c0dd834f1bba057408881c5071203540f2811304de3dc47c1824484df0ac41058d6506a609bc3918f0b1f090e260ae8cdb0a7d0916158820b06a609bc39187251e161cdc12287210712164c0f5869b0a86191c72c453f9ee2040c10580670e66322424c853f02e2059468f8d21095a12a46918d190c8e114426f453f86a60ac41058067012633bc6b48d6e869f06ec0a48d99180604440e2853f03c20d3c0b281e11a0915f62be8d908a7f057466d834f02e205942a98d1e869f33bc0b485531ad90446088834f03be06721a7c1c502ba336c0cecd5d02ca3412088c1c50562019c049815d1ee204440ce811303c20d3c7108e23093e1ba47648f84869f05747c1834e833b071408880d51ee20ac410580670e6607941a98c890a7a09bc3918f071e1606740b28d1d093a3464773853f0b2600fc21883db1a2514fe1588ee700f2164c64c450f8062045c08c84310b5216b4333419d84160ac41a9826f0e4a1cdc6b58cef093a043c0b483370de60e2433a84e70a1d04460ae8cdb1ee20ac4105806701261ccc1a98c89022235e40878165066e1bcc29f8d6e8223082c158873306a609bc3928edf1ee2019c644853d0c0e33c40f586fd033a04442994cf184160ac41a9826f0e4a1cdc24c8cef066e0e2434d854a8e6735940b28d108c0f0ac4105835304de1c9439b8721066e33bc0b8854d1a3d0716664816b1ab906ee6a080bd01fe36640a4815d038a1ccc69a80bd029236640e287330c0e06ec0e981d71bba0ac4105806701260d4c7cf8dff19e23412303c0ff1ae1150e158820b00ce0d4c0e38c8904de1c8c3928f0b1dbe1cdc122819d0712150c3038e3c8e670ac410583c10e6535c60ae82028e671ccc6ee41c58aba0712678c10f19e10e160698202838b03fc0ae81c5078234d20e2c20b1bba07146ee80ff02ba35c410582b106a609bc3928737038e0ed41c283351f3a074c6d281529ae30ac4105806702ba0d4c0e38c8904de1c8c7858d710406074c0eb8d799a3a127c6904d71866e1c7a6b4c10f066e33c629f86f28e670d4c3998f6699a70f9c1f286669913024c15983531e1d1c4e38986c0990b015477b4c819f3e37720a4c14918c3300c0728d5d01d215746fd4bfb803a0552275c11302ea055220dc6190d5909b62728532829305246db419786120caa0a4cd99017a300c0a48d4104da07240de81bb057e0ac4105809300ce106c2758c611ade00e403a86c91dba3c3438f8ee704de0cd42c98351032e0ecc35b86ab079a35c42ca8dfd1ad113ae20d826d03760afc15883c11de1106e136841b037a06ec15f82b11ea21b2477783c11ab9107e250849d1c0237c42d0844d085509b620f84eb04d915b624f874084db0dc41678c751aba0ee413644eb883e0afc15883c103aa3bc220fc41f056215b4364820b1e1a09ac1418d5d17f613ac6644bfb81ea3b922b6cf5104ba35e220fc2bf05620f040ea8e7f1ea2106e7808d78829305246a043d98072110c248835580ee0a6e79d80a8838b2fec63a419383c2054a0a4cc031b320ac4105809300ce02f40e2814907b2071c7b8829b190200e403a86c90d963b7478686d71d961c7c137826b066a064c0cb82891b5a02a435b8d8119a60f3409b83f51c22017c2c784128537071c7b882b104160a6c78d8cd30076))) (q (q (ReplayFast.packedGroup 6 0x332a013c43301a203040138019185a38d471d807100d6405680a8c01088a379a80ac43f086e2ffa71ac43300e201ac6038df5203610e46f64e318aba0632616c071185a38c421f843d1c0538c66fa84471be530862199015184238c421e8439087e406c71a854f1c65407611083269c634054610843300e238c480e8445088e406c716501d80e210cc71c8443203638ba773c2b11dcd38ee80684de9c63308480a854f086601c471d84451c61308680a843300e201ac610901d184a308c220901b183540760358433203a30ac21a901b183d40760358433087610dc80d8c1c985b01c40358c01180e10ec6024c21a02a153c6104c278c3a1aba610c43300e201ac6168c27086e308480dc0270032103280ad01500d6153460450198a26344280ac54d2029405e6af843d1ab538c60138019081a38c280ac0711bee10f42ac8e04a027194419150118d2a1e3248bc091122d3b8601c8ee0a01f10e46f5437783620dda806c5c7081d2f961038be4a017139427b50098442162a1bbc0a906ee04da803cffd18011c8600a80070e41401601f80772007101438886caa0030bc41e544fb87fa138c27d4ff380da01ac7f94fff8cea1a8a7fec43d0886379a303c3cf0c0d3fee38884029ff319cc2fd869e9fef301c0b38be69fe73fc47f98be300da01ac7fac15f17cd3fce0368ff100d62fba7f8cff102ca05ac6474ff1993e05846764d6382ca358a706cdf70b2a38327f7c3791d311e561c783c88edb1e543b64fe9847236441954fe380de01b4184834c9fab19e47084fcf80de01b41ca834697cb0aac5f246b98d7209027e4c31106d13e560ec817d02a93cae1038ec185720902710c4cd1d821d5a6f2c04d01e202326dcc4bf085536d62ba85f286830b241a04d47818e0314355863492470f7424147038d0e1aba134c043056a082414486bd0e4609aa008c2af01c21b92002c353050e09a40cc80050022248a134c7031dbe3d2436d8269000e029a0cfc531033d248e1548f2a8fa301940e686e887d70fac333417382e605522f1c4bb0bc60fac24447a38f461f44438813112cd1f46096813311cd1e8e4478923025e28323b6c76d0efa04cc3b947958fa21e5409887a28fa304bc09687d09a6f065429a4c33814a06e230bc617185f1a14356485f8ca61622427c3fd108b159c2c248298c9e13e23fec687072a1ac23f9c3fb0b091fc60ea8f668fbb194c27985888f9715942c247c5814a125a3e1c5f70ad6176a3e0c01d1f291ef602c80b68f630f14167863c8f4f37bc60584391bf11e865fa8d950872365a3cdcd8b1b3217646d047858f0a1dba3ccc097013608e41514785812e026c174822f05391dc611783328edf1dbc3b88fe30ff51dc63b787708ef3180468647718fba3f3c04b8029003602643cd87710a5a1fc409f87a10ef11dc63ee8fcf019a032c06486990d0219fc20b87f30c6a0ecc3fe87f50c0234340a5877903fe38841e1476f9f9e1e646dc876f0ee21a6420b87850f891dc63c980970052006c04c852d027e1f043b887a1825e052c2ad8c2e8f0b175c06680cb01921a0433f87c30c6a0ecc3e58601070237923b7cfcf0196032404d87850f421ec4133876f0d3219fc1d987bb070236d23b7c09b0a5a1dbc0a58cf68f430274016801b013617f420b87ad0d3214b429487a70ede1e84208814b07fa34023c2c0cd019202643c281950f7a1a6433f84170a96351c41482670a82217a414c09b013234da3dec029003614b409f855b1fa91e163de809d013602644278c3304ce02f442284170d3214a4296809d013617f47e78097005a006c208855910521e140a587e0882f027404d84169867032c06480290036026c6da83b30cfe1a64296855b027e30ca427c371109e19fc1e386990aaa1ac2758c12f1fbd36e67f787c90f72025c04c882f014a212c0ca8c509a2b19ec2b5865898931a147584c45860e0e047e447eb851631b23f3c2671b711f9609384f88fc7132431d47e18fc231242458c448fc312342478d148f7b032c01585bf04991e663f28799032a1ef404e8097005a006c04d80990fc61f840528c4f04ce1fac2fe87e708263fa27f7cfe10fc6347e3378d1e9fdb07fc1e54feb87fe16127f4c3ff18a93f9e1ff84f69fcb327c64a81ad18693f8e3ee8fe18ce21a4264ec09701360bc41504c9385fe322a646c2ff0645322e09683228c17129c30587270dd1316e1108f109863326c0d68c3088ef11cc23b8ed89867026c6498c33035a06bc64e4c339926025c04d8c330356316a3eac4790bb51dd664587d50eea04cc3c047d5825e04b43ea4c8b8ede1e5c09887a6985f322c61781ad19193a5633e8e949fbf138c28c84f89fbb04cc1914fdb8cfa052c28c85109fb3159c1338fd788f217827e8c09701360a82694c09701360a8a2cdc59b0ccd324e04b809b0132313c69481b11925213e42783810fc934b61838fd09943027404d8f9098bf159c2c34c53845e0a8a61bcc53186e32840d78c5e98a7314c6964fd5812e02646958c51036232527e9c25b07953f460ca83589e7700e403b8f3b0eb93f3e01480c902b5325e27284f898a7325c0d88c52986f06ac0d68c369f9b33346a281af18f13f2e02c80b09f93099c1ab4fc7842a085c3334fc581260aa43744fc3812a12943a04fc1840e08927dfc13b06653ef607a82970161) (ReplayFast.packedGroup 6 0x144c27c51a586e241fa8d1c6850d5d4686013881ea33f2e642d98ba2a33b0b5431f519b8bea445a8ccc5f921ad43f617e90fca32f11e43e14db786da36dc1b451958bee454a8c9c5fb0c79464610486bd0e463cda8c7c48d0c7d45de29991770a71463629e8532a187158c861518b87f23a228c4c4e51c91461e00f80330819178623c85e0a30b19c43368a6ca07319dc81c5183862e0d9a8c0c68f0cd719ac338866d151515ce0aa8346845715cc1158590a2ff12148bec4b90976445a8bbc19122ed45ee2b585f70bb945e61b4836b01360c5a8bbc53d21f545d604c809b06d50c5e18b8319006943ee87d916aa2e70e3c1e35171858e1aba8b7c3670e2a199a8b6c1371d9a07c28b5c38f0d6145a62e58bba9ce315ac3008e711d69459e12e8590a0c7150483151658bf618ea8b1c2850c7945862a0869ea177139c85d515f8bf23e228aec19122b70c441cf8368a2b30c441cf8366a2af17d431e515586e23f228a9c2d50c79454620e8e34a29f0f7424342e785ce098a8a6c36d06d2452e162827aa2931a4c54351478cc60d9a8a2c12d036d2dde335866d16ed450e20e814b1a054506188839b06cd44fe1bc83b8a27b0c441b74b1d87fe0ff458e51098496442289dc1af092944e61ff84fca26f03cc0585135825e226263dc0a518f544ce26c8388a263088484a512f8d060d22896cc8d150944ae2e889faa2530dc4752512785ee0f12892c6890699448e10c8326a24304c4435511f813e06e288ec2f70c95446e1638366a233392c3504f7b85f23dea88bc67f0d5944563348690a22719ec348511180ae02da7c6c2ff1f19443e1108d2e87d70fa41f5510d8ad618042ed510b86220e2c1b451098d12419a148c0a505211f7e01387dea20f092c2d851058432440e167829ea203159c7f550ff8322348287ec219064143ee32f8e80a1f30e7c87bc6870d6143d684484fca1e704cc20a50f1826643be1ff8414a1db138c7f350c7a18e28ca836d06d0d6143ae2fa8ec6a1d30c441ce8366a1cf0db41b381db0345439634085b0a1c719d42a086a2a1c303541d84825804e2092411c02710451ffe01387fea1bf00c40108142a1bb18045d450db805e3aca86cc2ed0549435e33b83790d4143560ca835ca0ef04cc73e45e1a0ee1782869c6850b6142f617e90bca1a30dc435050cf8bf63ada866c34b21970764864c11b0345431e1bc89d6a18b195c27c50c384320fbc2c850c1a0261a4285fc565206142f60c88368a177150429950b9826642d627284fca1230ba4848412985fe04a25ced0b517392c3658685fb160d42de6688639199542d62fd8b94969717e43008b4aa16715047ed50b18bf218045cb4879826604c443c50af9cd6199a856d05b031942ae2fb8b9aa15310742cb50a786ea2b12852c3fd1d11412617482a496a341245a850a382663232850c13309f11a76668869d199d427e32a8322a13b26240998ba2a13707fc29750998bf63ad284bc1d101b142560998326a12708cc2c8509184660a92161c41d12a9084e10982c30501423e33f86b0a11b04540a2508b83ce0dc41e450898cae0c8a843c2c70c6138860748e20800b0ab40024269811e09a21a7c0df069d375e0898dd6a05b03ac8164c2181be308271ac6731c6900460478010a10b0fec3e542dd81de0b72287c4bf0a1d3c261548f088d8703a43614d53812e354a841c1d10345408e0219022833f07240cf4fc1807a3f02798c0e31e613ec60818fb09fb7138c7ed46fd80821bf229dc4e70a750f6607183d88ecf03b43b3476580721d9223dc49b08f542060ee81a2a037010480d417383a605ca1a0c1df06813e5608d8f949c33078c70c476380ca1d8a3aec0dd0eb941fe185836682470774091507d83ba1baa38ac5e50e291bd616186f4a0f7015c11d50798b76174421546b98b2a1ae283bc6530a7141d62609073858e0362838c56b0bc141be25e8732a0db197c1b3506b85d20f22834c3ff0929419e1888348a0cb04c47ef50638cea1a7a830c3950e05417e332834ca0bb0c2c1b4505b82b23d2c0c7505981ee02d282bc28517d11c8625d82c70bce18ba35cc7210d71415602d8144a0a70ffc7d2505187fe1f12827c86d10d6148443b504d8cf219bc33a8bd4a09741245a785f716a941262fd85f91691411e4fb8b2702662552822cb4f07f62dda821cb9907fe2dd2316c0390c5941063c88eb70f19048e0918eb29aa701ac0788d52a07f081c15b823e9ccf03c47334175809e044c0ba813e8af315e401a447b87a2122c23d503d86da0eca7b8c5a11b713bce07e8ef28c5b03747b880748c5718ac06b862ca07709d414f50398bf61a826a0c49d079e1104248804501c614642018d41099940de0298465011940d60108428a06719b4348503185fe1962760c5951d8140b60d8902c98430104610502f8e2e08fa7e2cf371e923f12816c28b014d40ae0e6814ca0530b541df502787fa1454717502183d20b622a1c0cf0a85406e0d880df01513bd637786fe984306c477a43778082037c1bb40279842406c013807100d630045ff84350ab23012610c0270ab240842218c2100e237ca812c023003204fa811c28b01554086610901b00e2379a610c43920363084036850d1a01406e219901aa03f081c11f4e3b84ce38aa71ac5fb0b2d30b62fd83791d6903465f18cc7087a)) (q (ReplayFast.packedGroup 6 0x1bca97fc1b118a14bf684c890ca5f7240c28c8b98953b2c2c54e838114951ae625586b8a00700fc1e8848f20064be606e8078a5ef18ac31784c10d614bd61638280a5e712c42174c5da4ce1ac2628cc5d0356314262bc437079e082c2558c569a5706bc69552f190aa1f2411087daa5df0b34318472f8e161cba7fbcff702e2059468452ed8072029a975cfc704f14ba625c89229e733f1c3804ed5855a3b52224c4491e714b9e1e984a308414b9601c8076a5c7030c06a84dea5c3029444052dd803a4b7296fc1e102b14b76018840e9e6706fc799814ca5b7365c19b8ddaa5b31cac36f52d78ba6379296ac0ed03e1491e08d9246a5a7013c0a152d1896e0f8c21852cf88761332306c4ad0c194b366f28262a5834b043484f8f80be3e3c11d52cb8936133a964d221006a04e419652c7825e13fa962c6870612065c74f839500b60d2c73283c6a5871a3c960c64d0b0d47e625c8482a3cf47e48f3528da51a377295fc6130bd94af61c983c2a51b0dc494652bb85d240ea1c1c1cf07063afa3d8c3710f613afe077849f1d7d4a3e2b3928f0b0d4ae602f923ca56f14c46994f7981de3de235fc3d100961afa76bc1d51dad1b8603186e0833700ec08581ab01ca066c76d8076a56b11246704355821606f40cd427d888a123c1aa421784fa09e410b85eaa567046c84046ed80761bb2958c3cf086e13d420152af8bce421a956c0b32557008424152a98ae217b2953c6110bd94a962e9877aa547367419b8de0a54317043f4529f8aea3462288c50d1a1113a608484e90a21358e6858d6318114a76255820718ad4a6e23885eaa533179c24452978442380294ac13309fd4a4e037806d2523198c32d834ca51f46cc10c8265053d4a3616783c4a517346413a91469e53081c794903ea05b010481642dd855e0b726a9c1e31aa5408e07090229f63114c7d846fd81be1bf20b9c11302e54a2634191d488ef025423b460b812a182a37bc0650ded14fe160853e883f126c20f4c578b2a315c7604241888600fc03b400780ea001c1204a7b80a23a6a170c2ef05c2036249cc05d1d0a04fa453c8a714f629bc49c851924dd4a1e33f86ad059a423a942c04f011918a634286290d5d322e1678640914f229c9408c8aa50717d431d52818cfe475293fc05d081949f60ad927b861e0cb293cc5bf0c5d49de138836aa4eb1abc163917106d649ce09081a2a4e308049334c8b951a347c53743bd85aa0ef230dc3011915186630c861aa4df1394936c12f09f149ae1e2926985823eda933c399072e0362932c2010791498e6668c0702c23422930c2a505460b84140525f8bda1bd42d8525d9b9e35f463c8cfd1b39496e704850d1be9053e0a7834ca4b32d6c28a8ba6a497492c579400581c200124efc37513bd495e331865b06953b6e76d86ca8b5f16bc333489b86ea226a92ac05d0285494e18a8eb2a46748cc589524b8a2a2b728f9c3091de1443630a924b0c953fd628b91f29fe33fc45f78ff517c536c623c910c9aeb183c2f647eb9b621fac6ba50dba1b609e2928cdbb1b9e0a1c63c523d813a48f2927c1e306d149361ba8358a4970af416085eca4930af413c524783b20552798c0451e614916106827ea4870c2c196524183b2046c0a9523f83b63aca91ec3dd006948ee06b8278a4730b141405227a44e264a91bc5d904d548d61f48482a4370d3408883489d331a8c74c921aa3af030c8eb4635859a18d2912d225139135e633b8d78a4672b441b98a94a4630dd41dd5017a02e2fba917c4e709c62e1a907c689243a199a8fdd20f23f528e61ba8a38a45b00ec03b522b869a48a608f8666a44f27941338a30a44b2f641338ad0a44717c430a8278a4430c341878034a43b0c4c90e521f83c2063290ec315006947ee54f8381149947be8f791faa43719cc54452199bc2373c1db8d60a42f0dd41ab48b786e622da90acbfd198605ac6ab52138d16199a908ca9907022912907c37906ea290255bc541156d48363419208a417045c08c8666a4130c541a452078702378a902c3752131480e2648640a403480c28a9200a40723c428e8b30a3f747ec57951ef8a2e47ba8f6c51723d9480628c88d4a3ef145c8fb51ff8a3e23b28f7c51f117547b628f88e4a3d747bc8f651e9a3d614648f451fd9746146448551fb8a3223028fcc5170a3e21fa8fbc51f11d547d628b851b165547ce28d8ad2a3e3145c28d8b24a3df146428a88cea3db23ac28e8b2aa3d723bc28e8b2ea3d3145446951e79372146444051e5851618b21d8c0c501860ec28f1c48b1c4147861ed842c9f47135c26e8fa29ebb12ec7ae51df857e0ec28eed1c7065547461ff91d0a15317dc85451db9e5e13428ecca0307f627d28ebc0c70a9547562968698a3a716fc5c051d187fa2c828e6c3ff2399473e2a386b2a39b0ff458b51cb8bee46fa8b8c3a122e20d9a8e4c56b0bb915e63498d65150d15de2bb8578a38f08a411a8034a38b11c429951c3813e12528e0cf2f099946fe62f863d050a46ca7e2c2a91f8946f63378690963f0ffc1fe8b1e9ebb02747ae51bb8a7a1a8a85ec371217946e6129834ca18b431419151b784320caa809d0130d4546d611083210caa161a8d9c5670bb946c674984c1211d46be01984ec9b833704847449388f2124a8d6c3fd201546ae0988c8ca3530ffc80551a7824e) (ReplayFast.packedGroup 6 0x81c033828b0086023c38b80150dae1b1435d8f99267608929ffd2c927fb04ec74f53fb814a0a4a9fcc61d0de54c563438349262a0d329fbc5f10bd64fd61638632a7e7146c28f8517118d4fc602e8410a7df3534679816517e94fb66c583531b254fae13193e9859209329f3c1eb1d514f96195865f0d314f8e2b28feaa7ab4f5435853e1871e4f548b553df89de196296cc04508064b6405453dd8c02472258fcb1f165a0fec5b253db837e07c29ecc16d1a95066e0b5819aa7af1a142a386270d594f561e383c524d21aba689c7e11a254f4e04f82870fd54f466698428a79f007c017813ea79b0b247b24385818a0e12492c925279a04bc0998890a79b23a40968a0ea79703cc05a53c98d0a1ac2614cc290d614f1e72b93c308dd4f161b9838115bd4f0e25784829d9b05b496a8ecd1a951bb608586ec9f0712947c1534784ce45ea873c275268e439a7c5cf8b0c6a0d9a9e0c11521054efe1878bf0a77b334c2164d919b220cc29ddc5f1277312ec49153b784ea0a8a86ed2430d32049c28984fe97572ec486e8baaa1b308c486c53b58c221aba6e5c6151b954ece0cb805b1d3d4ec60f583baa75f08bc0cb4f258612065c79283c4a75b07f41c44929a75a04bc0988928a75b25ac0968a12a4c7498c4b2812d1415498e09781311241494e6838ccb02c23012647c31124a52f9e93193ad191e05bc5f353ad82d2058c5f1512f85e20f12612ccb9088630927fbd331225d2fbe7fb8beea7571bbc09b53a99d9e0da29d3c51f1ac94e9628b90eca74709d42f850db83a2436c9c39242a743198c32d83489f730b347dc539f82ba05047f85387822a068a45bc0eb270d22b667481ad1881226e44d88b706f20e04456539d83622fda794c109066e3ca29cdc2c10c8e0bea2b6c0ed0ad94e6602c923ca72f18ac31984bb0be104160fe8104a72b10cc3714fe5807e110c7f253938c6e137a9c8c451271f16847d9538d82f605529c5c28305b538ce1548e32a71310f47f25387855e1b9273cc49d086a39e29c2c5710b211c6e2d0871b1ee217541f385908833070420c4cbf87b632fa7e1c1c31f853c560818f14980730bc60153838bce4bd294cc4bb25314e0635591d6a6ff0ed470c45af86a2067a2d5c5ab0b5d396e0e18e5aa6fb128415d86e49e2b0b0478a537b81ca4de60b88076a46f0ad491b537788b21b8a9bac02101194dce39c84cc9f8f3f1c140537188a21b8a9b7c0e90dc14db625f8430a6d7077c0ad536981fe3dca9b3c49b07a211f29b2c2cd1ee212fc01680d8a45304749144e5b893e396a6aac1e31aa94d8e31c82daa6c301ac07d80d8a6bf07041568740a67b024c15986e4a6271684968523387c61be2791c3e11e4547ee08d8154a14f18e42694fe581d201e2719c28505b5337e25c931299af046c7dd459b8b3e166a65fc44d1ee132e665c8c1f087a38ca65cc435087230aa657c32b1d3e016c09f4c3d85da4cf2582c5691fc92b2e6578cb9050a32fa54ed0a716052a6e54e8acb06e62a2a524ca87160a0dcc5634a3d947a29241c08a9a947b0de41ba8a3c947f2a741bc8375147d22de44d88b71185226e44d88aa97df35845f7816919d926468fd9232921f2bcc4a7813313e121ee43c88f090cb219443d89130262243a43dc12d025e2642432c87f10ca04cc43d4c399872335a61dcc3b19be123c61e4c3b8922122c61d535d83a605529add043178136d60498db48837151c20d4f3b81ba3cea9acc05502894b2e24592cb0bb21d543a6847ca6af01740a252cb89164b2a9aac0e9088e134c7ad8076899f3cbc267513586da076c1b3492d83ee1582492c87312d204c4492489b9136227243cc879226a24b2872c57521c94d4e07e9284a6a34d4428e851912a54d46435851510d928e61bc8a38957f29d455f837315e9348e2b587d498df02941338d2298a707ac0d94c4b832a312a3fac2670fe9313e04b809b18a51fd604e8097013602640528c6f189e11e40ca87f4a69f139489c534d819603241d993489b6b0acc37b4ca985120a1c65447859b1a1e126abc09d013636d2693cf550bdd326e6ab816519fd30c66188c9098b3316469381af19354d2e06580c90ede0ea29a4d17519321dba6c6c09b0132363218dc03300620c6a14bc297057e0db40ed80d8a68f15c401882751a3217f425d8482a68b026c04e85fca6870a8c9a0c0f501654cfe1b28666a67b08bc14f533b860a04ac19153398976353a99bc5f9263d4cd699a8a14910703e47d54867910622840998866a66b0ffc5045333895e137a998c25707894cbe13083caa65b0934131424181d20902995c48d1c414ca60ff8d5ca64f2cbc4ff93258266256a991c897044223fa990c96d026224aa958c04925614c7e33b83810d414c762ba85eca4d7075c0e890faa11f0e3c8d8908f1d2649ac8b9531b8aea18742f6531986e638ac1dc931784ca440a947c2cf251d4c561d38154a6270fa42445311a41600d2987c349069a077c9158154a61b0e5464c530b871e0f12984c39f22114c1e30e9060a4d3130493453058c3a445a927c1dd249d4c0e181832297ef0edc1568bf6a2db04240df916ca5ff0e041838356a5df17e42ee4d7584ea0dac1b38121210134ae26092ee98a315d46ba4569a5fe34ac62840158516005400487170dae1b1481182270ad20fdc2c253018c1e)))) (q (q (q (ReplayFast.packedGroup 6 0xdc41a387ef06e61fe42a1905c904b079c1dd481f824e3a8a40ec0c1102a1f7c40e8127103e144c29590109047070c0f8481fa84a347c3c6481d863a030440a87df0046006440e881f1046050c28b8ccc904701b44f0481f8fbe2054060881d063a01b44f0878c903b144c69a852b0f19206e3ef8838819f4a8c68440c182ba008c00c80c1027e3fca060c0cf018235c240ac7df1046344428d851710211f7e3ff87df00da01bc013834706e201ac2e585d30b7e205440d8e0104323a9413147df8b9e1f7c2e987ff104a009c40f90d700e201bc2fa85fb0bf2206c872881c904b343c2e988248fbf174c3ef51578d021a62687c5bf0b96173c2e9806f00d6009c8d0881b102a202c13182cf0cfe39848ab854d0d59202e10c8e0090134b6c68747ff8ffe20242e9880a90131ffc8198808a85315d430e90d29013170440443658cce0d9497553e1871e45d49f05427a4ce4f52a12c06b00da062aa11c5eb0be20b1c9755421858a431a84bc37127a93136246875c98633134618426987a209a262cc099212d313662c81b103563132a0fd41f18ee03bc638541f81c2038c6e6541d814a30d2632c28518c9506e35683b2a8330f6c22780c70851505e2738d369feb3fd428a8af2a3e712e491a50a7819236341d741cb8212072a797c5f916f9347624d848d099a3cbc0554ae989ce2ba2689c5031a05311e04e93ff07d247ca3f0c7e11a26311c2488d1c9e671abc2a54db58942429a0e5c1cb1b69043e0878f32a82b15c493193f6a82741549ab85909d57145c7555411a74612ec68c540f8ae2424a082c0850209503626e864a8417082c158826a9db70d5476d93a6a81709d415051ff8a2e47fa83ac09b20e935260488d48a813076c1b0c3611ea12d8658d8b6107fa2db2a03c0dd0d71501624585daa8030e3c1b3531180d6013c98848a1938e272484c89c290eb24a443a81331129146645085190a2e22a2450c8a10a3e29ca654cca918694fce0e9815aa75b1abc93486b0a74f00ec072816b00e94e6e12f8332a71b024c15486e48e3b382c6be8e031bea1c746ce4ee1a8023b829c5d27107954dae28185051a1d4c8675488f6a5f3065493a52ed94722aba972c56f0b213c761f7938490f7065478e487990f221ec4b7812d142d4abe01880210289278600c802300d62782931c6210de5338e02f8ce293c305140c5472f81d60b6439781f4911b3a149ab4885a4c62394099888c90d32784434888493c304b409789e0a50f13948505279a4f24c84097812d142949e647788770266225a93ac3731b8948ae7a88e911d6547a61fe929490d347a44a0813110d147a6099812d1161084e12b8213053944ae15b82b31b1543367338262949306ac9184a3d947a292278cc3751e31431e32f86651f8d41ce08e936aa0bf04840d3504d8cea19f454a50078cc617aa0abc1bd02ad066e0de819a9ef33634847407d81ce01f20e3c4a11ef100160e380049e57122c9b344db89b64eb2793c10327353b5e0e9938c9a571aac6954ec181ba4b92753c03925f13a8615f8ed69d3712ec957435583560d5274cc68d20993a5607b872487430e8493a4a7b80d629ea716cea71d31375e18a922a883f126420f4ce5803a375a65cd3f323d130962f585f1097e41ca611c0f30e49307602d8e9a82af037c0ab4749850e4bb238ec7490e3a31e23a4c2071d823b7436480432712301c00a82611b9d1c761038ec11e161cb415c8219047a1c746e7826301de18e49c58f128e3b16547958edd0d921c74004938918391c762ca8f2b0e3a1d243af8c1d84c2301a60dc2c70bce33c2519c65d20bd28c65188cb9087e10ec21b8c1c946328c451984450882308a519ce2d088e306a518cc251c5d28be8038df2944f196c33193bc943b1a3c32687f294230b4c2ff863c93f70dcc5084927825e3362449cce513f646f451889270a7a28bc5198a1d09ce3a545139281112614747504e95a37a16fc5184a2fa37a28c42df89270a7a44ac5178ff9144d33968de85d3146128461838e94940f0554944815a93c71a1c8ad8311073e43324ebc24b068d249e4eb892713c628cc2898f2693df0dd487149e3a25628bc50389d7146618ec2fd85bf144d249e4f1889313ae44ac49389ef146228440a0812f218e16fc67250c78a46174c4fd49ef93c6224c4eb93a71465278e503912b145e275c4f189ef03fe322c1e549e3943a28cc871912b145e28cc1b890c706ea278c8b29109144d281e93c8a0703fe27bc4eb8a33142228742a090e31f4e0dc4863837503223f244f14a07a4f2130c8958a2f071227ec2648a06a4f328444498eb1124d33965198a2f144e18ac2fd8ce49e4f35945184dc189c649b24ebc9d70a2628444938a1d1b8249bc4494dc18a2614b4a0249d79b8215847938a31225628bc2618fe113ae1a1c8bfd2830d593c9e8959287222e12d493c4dc183ce3c9c44981ff13de45fc6e08a30a2ff347c5084f27942228742728927025e501c8bf8f271461501e4938a11025e079c88f815d0282249c508812f0aba28742728a07187613f2895d12b0b9e50166888a30a257173c518851b2255500e2b285969c7304bc6194c25984a38e26e8c133036536f66de8c7d050e3742a00d40117a618045eb54018bf217ec5e84ee197aa2f6c2fb8bd89937326c5fe4717811e018c06e8ee0802b) (ReplayFast.packedGroup 6 0x2064270928111723ac44a448199032138494088d11d62256240cc4e1118a2062687c5bf1199206640c92811a1e0ffc27184f709fa4d444d1c133025e221a462c4e12502268c4a88eb11189268e2708027103219fc1ff90dc903325544d189f7208e323452992891031268e0139281119607ac185902913451e7e2fb879e934737c44d14d0f93e641944624c5187fe23121a5d24706952d261858df089c3009c27084e31a3e31443be87cb169a13f45a4932698a3347c3be884516a52d26185868527ae18742ba93d10b62094c73a4b378dc616c2552c65f0cc60c34551d3b50e024a9a42cc57524bd20b6292926c90334194465481584ca17b2409c3711b891e7e947863c8c2f14f469b44e1968a138434a4123858a085c7cb8f38804f009c2e7812280df3e4403792a6804f20540138b33105a2c92013c1230f3e009c4098b2b165e11e48198b290c2e14f4299864f0d21204e1ff910116a647d4805435788f23b1a013c0270246204c59790331652185c9808c4918a214f4238837104ca14cc32b83569027048c2dd879f07fe402c3e58d0e8f3f009c0918b27168a13943cf8b4108f23924726853d0c2e2cfc336856b1eb241c23cfcb4509ca3aac59f8617260214f48e244e18a2e2d12013caa7155a2a9455183ff004e402a091c4e102462c5c5508b150b7e3f3a091c1230f3e206459291cd102520663cf84e110b211e476385f51032445a42cc79f024613845958b1d0f9616fc5a4479f824621643cf8b2690b32aac55391011545138627088159642347c58a44e1824613845928b2b164e11e440a8b290d0a3b1c2fa88578d5a206629e8e3e902b1f0c5964813908a2cda270c12309c21e7c1ff8845274a2d4a3cfc79f1681204673d83ca8f3f2ccc2728d711c9113865559101154d048e270881910261e7c58a81231fc51e7e40c84e10246204c3cf881515a62c9c594867f0322026400c8e010432204484b8358902b1e7c40c885910251e7e270881902461e7c1ff8d350f3e0ffc42b88188f3f138440c819116662d0c73085131f4e402c29e8c610f3e445a409c4e11032048c40a8aa0824719fc982857502460774409481989c220642ea482da74a2cea40cc61d0aea1a1435686af03c6048c409cf510ccd204617e8301065627d2270c8131f2e4fe4409881109c2206458a8ea51541206640988111f2e198440a85eb0be2188c04d881910b23a64569481d805e46ba40acaa7105a2a8a408c813102218749fc86610cba48d472b91f301ae035486986b50496506a408c81d102a20427cbc65d246a47cc7cb48159026138440a83ff0f9613dc687c5171699204e68785bf1a1e204c5508b151fc72c5c7e7c4e51d4b2c6458d85651c02086475289f3060219e432c4ea58666469c9f248139a1e20644098aa30cfe21645698e990c4646c48be85ef06e23a9479c485990b22c92752c5ef0bd609943318efd1be227d242cd28112a6231c0ca81eb24ea06cc5288127025a3a7c4fa481990320ffc69a8d0f10b22062416c3ff105920666878aa710322cca74cc0190cfe4f54a1382f5271535c60ca8954903335c456a8019103219fc9ea839514a647544aa88cb1dda065470cc14b19d135c69408955119606540978c529a1f17542ba861d1aae4fe472b90d30496095c6874d358f962cd2687c0190d0a30bc9eb86af27164f324f0c513201521661ff8857a016144c73048538c46445a41cc13309f920b63e58aa8904b15d430e85f2903b2c848198b1a902b2c9c5a28eab167d204659787ffa0662ca23cfc48b25051e4633183111c3217b23c4c275228e4e8a3c3c0b70f7a015c9c2477d965e47445a2477b8cce15f600c857c8eef4c945974773827203023b6c61d253d030600c91dc80e3151c7cb406f8af647e2035c61d185d009e28b8aa2804b0d8c0d24023a452055200cc0190ba6009200cc0230032009c40884e310221dec936879e80472054012401980d6009428987ff0046006434c865f027e0cb2036c56b215101ae28980250ffe01b40358023003204f45f3877d0a2a4a92012c01900461e243c8813d004a3fcc036806b0ab62f9a012c7890f2203043b68fcf25260304037806d068e0dc401282f70f1201c43c386890b6217d4820476d8eee1dcc17f876d06451e46012879104ba0cca3fcc2b9280d1e463c490248f1b0f3c20147898f1240643ff47898f1a0094060806f00da01ac0118019028a061c1e083470f111e363ff8513004a097419981271d4620e22a1c1ff078d009601287910a861e323f7c2390549150e40e85430ff21a3a2a1c6691fc6150a3dbce990d1d150e338866d254100963c8878d0f6e0094060806f00d6150c98682630b9a086496083ad10ad150e2e08542804b01bc0358019004a098c2e6823a8fb337d46ce85951c151ede7f087918f1a1e4442985c110b2159441c8feb10591e462e6878d8f1a030401180191fda04fa3c6c06d00d61e44013877b0f1a2f9a3c8c0c100da01ac0ff81868f1b030484d83ca8f131fbc3ec883921461eda3c3c78d0f121e448678786903b0304036806b03fe14ac0c6481b8a523a7240ac52d0fff0304036806b03fe06323fcc51f0a2e1df23f4c30b28011f7e2fb8892818346f40604543a0661fa2060c81b018220543ef87ff00da01ac40e8d1f0fb21e342a1852b104a06322a1c06f00da)) (q (ReplayFast.packedGroup 6 0x22fe74f83090d0632bc08991b88b7b2c3c2e985bd15b2145457745bd917e16f45838ae50b962c049f18aee917f22fc29692810d322c443408b0d259922fe4a685cb117e2b645808aef07fa4b1a968c5c125a123e647e806d11f14f2677885771f4d3c660138a0094933c645248e7ca78b19ac34842cb85961aba9ddd3df0d1d49365228933147629a453a81952499364611b8d90a75b161432984fca74b325c805812707de36420a3c26f028d46460f3838899df08dc73a4c8999de3b1c64482b523214bd632f92f520e61aba9d0c969083a254a204c4e70251101e11c87991fd20cac20384091ec10bce3b88b49045e0bb46f8813b054a0bcc0594ae989c62ba29ccc36d226a4e1a863caeb15aa462c57145178a2e21b2179c0c505e6431c14f4b95978a2ef46168bc895672e545b19085165524a6559813e90eb21d449488eca59b18ac70549a385da4b32462c9a3118a24729c5c02716614b3e10c92cd853e0a941f892cc95032a0c53f806d150109f606e827c8ee70c2c3b941a180520682867c39d219d3ace1c78eb29b6b03bc6da504d8cde41323a4c0dd0e9107ce07692ce83b703b40f9402583b600925a3c027168d41ce1af9420867f0cfc8394181830205029b2d3bb0bd93ca60338f28a597126c965471b897e1c6a657c309195d35562608d54852f025c14b43a181a60e8213ec04504f94d7e16793d28ddb05bc37652fb81d64d7a2b6c1c30ad9499e93392fa8d730ae435c52cf893a4b3a0f9c1c303e51afe04a86be80db19e403653518992390a9a5c05d1ead4c9e652927b17e1084e5a482e90ee208bc1098f568a3f145c28f88b084270154027821304c54a3616f8280a4530f84853c05d0825235e1fe83fb11ad189e313904695630ff41fd8ab09e6b032c8534a438a36290a49fc349069a077c91448ab89861902416c2d51e6919c62fc928d0c79193e6b2868f0c9e19c44558a75105a24fa992c14b11d53db67b08f6ca60b147c46b4f6d9eda00bc06052f783fe150c04592c09d5f1a149eb8eaea5db01547ab47738ee6490a96dc1ff2593150c960d0ad03be06327dfc2351f7d461616a93fa9fcf14f47c04fa383fe063a76dc2e91fd93a9625984b5283533fe2fc8bc2988b323453f4bfd99fe05a45fe4631896a18c254dc6710cda29fa138c5311db50686018801d1f463a9413881a101b128fe51f8a9a95871a3c32786710cda46145318fe714fd26fe4df8ac3188a2ef295cd40903b6051e0a3832c86630c3419852a5814a04bc61a52a3828230d2757cfeb208e3e447574d619ac20a7a950cf7d0ac14a4e9d08022a51f4aa42fe862309054a0e905813ea4cb0b849325271846e065a738c3111ce149a60a883469ac334e41504b6d980e33340b58d6095673a3c90544e18d0e0e9c27049ad96da26b45b786010ad639c42ee82671565499e28b851f11d1497e1c59126842f085c2f7523fa4520d3291ec3a501b10e6e1cd839d01b148a6184815502260cb20b2cd0702ca30121a5c31106960da2445c5170a3e222a910c5170a3e23c290ec1411999483e6108292a3f3438c59c41a7822a069a8eec2671b7547363fe84c120c1471e0fe8fb6a38b080417a83c2a363147c28b88e6a35f139c2a08d36829f0c540a751a7871644228d0c1130699460e27190a0845b0c2474f822d065545f61008eaea2f30c2c19582351d06490c8b6c115027d451e0af916ca2433f7459750e5952e009c5ad8aad14b6256c43d8b3aa1bb07fc1e14a97875a009c7f08a5c9487145c59846218c3e188406c4a399472290c51c93c5152d28e697683731472297259bcb370de5433e18881dd06d1048e3088123276942f623c90a989ce065429c4123824601ba613c685184d426e1ca86871fd5425e97b86aea11f0dc49e45075a37a2d12812c023068d404616f82eb01b13df606380d5040537ee00c86ae9bd30f048124c758afa17ca639cdfb18ea12342458c7298eb37a42488c749bf731dc6fd848f1bd53ace1ca934b1f2d1ffe91f8eb309c31524358431b86364f42013c0270ffe0e3c8ba901109c123164d1912089c31ffc013881909c22312198d3cf0661256617a8f7c903307fc8b947e9871e41743f4830b261645cc6f882e521b51ffe40c85cf12b2206459785bb0ffd41c607a80b48033006483a4c5980323162823c019284d410600c93e0988f00646234c1d80323072812c0192759309600c8c24a02300648474ff380324ffa7f5c01927a93dee00c8f7a8aef00642bb4dcb8032372a7f1c01926c93bae00c8eea9f9f00649cc4f2380323c8a7dcc01925713c5600c8f149f6f00647dc429780320a5a7d3c019241d3df600c8f7c98bb006462e4f7980323de27d1c01923050b8600c82e09f2f00649334f91803249c27b6c0192591186600c86189ecf00649344f63803248f27b0c01924413d6600c8fa29ea3006490e4eab8032471a18bc019062d3a9600c91788fe300643f84e9980323db2723c0191f6d38fe00c8f668e6f006439b4dc580323d826b8c0191ec508b600c822c81b3006406c4d358032391a01ac0190069256640c85cf09c11dde4ff87770efa10524a4c25d0c95206640c8ad3004e25244ac9281118d25664a9895913ea254c09681eb27620c8c85e81b292b32cb418581eb205237c44d04949965e3f844f18a50918b2cbc65c86949033) (ReplayFast.packedGroup 6 0x18d44418d5c8c6b2a040fd822f0b9e29bc517855d0b7608d40fd83c5136645e42e381d5122632e488e82cd1f6618d474f83b30d56245231ac5f506e204fc78d80311d1e10449418a310d5218d425d88ad1d6e31cc5904a81936607ec2e7852e94df0bdc0fd4a2f9aba07ea4d9d32903f52656195830d1021262e6b98c690512362a484c2391a8610ba47dcde31a160cdc6cf4213a3ea2d020fdc3b5063a084c0fd48f5a4fa062a475c8f50a82242246fc8eb11f623d48d488de83f746f40fd49459d3e4ecc8b6910a928700c4010813e92833d5c199493b8b4a4f4248ad25b1a11084e8de8212800f039c15582d90e5a3c1c785800692274c9c1848b8c91f33c5477f85b091c30ccc09d8e750fde0a7c05980c51f8d23262d28cd31ce64f42456c02716622d1c59191a91679228e46a887fa1c62322427c03b007230d22d4d04b0b511de63bc88d090234fac1e24681975e15045e745bd977215045ed433b84c220441994307945e36448078c04847331ac7d99116842708e4109851319723a749f293270d32398432f868124020cb4315805b027e00c4216825f060e2d2c68685071bf10c1e1838e6318150c1e28a90b084270c1c2b485bd06760c1c297821314dd189e74f8caf0d12482a109c2130b7245e4313881f86121a247928393049648fa313d3271a12189c40f8835829629ca313c62711dd207e0a5884f15091f9677692df0d6116f618385bd1d5e4b143c245bd8a5e175411b8d851eae008402e804f085a09161228dec86770c1c2978ba3121626240978ccd279e084c8bc89c7159e09fc8ee43078b7e0cec2de8307129a4c9c315904b1a1a412c2e582130ef2052c4ca91bf14a51de6466887d2396232a19dc5bd06760c1a313c627109e228a313c84f12024cdc459433b8b7e18ac2e5894d264e0cec3bc85cb09c6189c427926d1269189e2e5814b1a1a17dc2fc884f17850cee2df894d264e189c19d814b0fc90cee315833b21563432313c21322f2189a2dec7b30cfe25343c28feb1ef2084c76185cb0b7e16f49938779103e213c540481f829633dc4278eb11286099c48a4779909e23e22dec3070ef22534993867f1ef225342df85cb0f0a084c7f58ec30fca052c67b881f0b7a25041338912903f2ae413389b28fcb01b453645bd9ef219fc4a687851fd64ae473087e5079616f4676825d25da22b23f2cde91f22157c58084bf1a0e340c21a88448ef33de4313c8b10b7e084c474934710fd0c1e4a683070c4e2d644688a59165a3f6c2a08b388c4f0c1c4a68627264e1f9440f893b029616fc4c5862b0ef2260a40fc94d0c4e3ac43f2c5cb109e23f2183c3070f67172c0134627974a23b49938a71029616fc19dc62b21623432183c627129a19fc7bc87e51d6224ec3d98945029619f47f5830706e20cea3f2c4e3196a2382313c94d264e19fc7bc896b11da29c441a8abb02963fac95c8ce9032a2e122d4cb4b16b115a64ad8b2f1b82234a11cc54306e23a1c11c85a90ad22d6c8af8b568ad307fc2a18fed0b523a1c3f283710ad2145431347e583fe150c7f68e8713122e8c5a884e30a2a1f923f3cd2b0c6215822d4cfed0a860afc0ff92c507324b6c12d832b0cbe1e1475793610a8e15842d486ac847308e47fe85131d0e150c7f681ff0c4f0dc42b4881f22be26322b4d15f174d08e674385431fda07fc3f48239004e256c5568f0516a22c844d48ec30276099c052934118d908e62a183990fd2051c9628ffd0a263a1c7f681ff229608e49eb868516223c14761876f0d0a0e640a3851309c63ec43138f150ad2251c4b1891909921f9a7d8c54d185d2c464b6883b16ce411c264810301ea2c446af42399d0e07fc7f685430a263ff43f492c50732051c8a582bf1f623ecc2d4862f018e08e47df8d850162049c0c190171d4625b45b384c916213ec67d884e3103e32d44b14fb197322d9c2fb841d099237e47d88e06a297175434293d707320dc48a585f50c4e49842718569109e25fa2b4c56909f149865c8883b157a159c17085dd23d7099c4dc514b985e14f48a5884f12fe2b145428d2d175d452e4b68abd282e2e1a7fec5131d0e150c7f681ff1312207c5d14f0585de08e2743cfed251214b49f2825b25b5398e222843f1bde47846fc46718cf219c26c8cffd086a2ffa6a1c0d71e0933ee2fb8dbc84731fa47f48239230e1c949304b119a8606b463b4627812e03d431345bd878e2d441e541fb912616f458881fa971b0cac196805b1cc52dbe160862e96c707e41e34b119622174c48389871d622e7a588c5d3130e07fc7f6854316f22d440938b110b9a2f1a588d0ef173d29be77092cc83f716f453781fb16222d065a98515173d2c4628986991d3a4f9432f832d16224b6a0fdc1fb16822e7c27184f709f20fbc0938d90903f207c5a8d24306664ae47808b04968307ec5e38b9f214a2d4a0fdc52d03f52c460bf8fd2848b301c21c8df483f71a6432f832d02764f940ae81fb1be20974129825f045202c46e783c51b3a301c63c8245229636ea537d1eb14de2c42595c05d27e200c409f4b11930e241c6e08b9e961b3fa411c8b07a6960cca577c3fd09ee194c2c24ae596a22d52537c94d264e172c2058ae514de2cac9928b8d16c60fec6804ae58b962b945774b019a1a341c31c8cfa95df2dbc8c58b4095cb2c74743494d832e))) (q (q (ReplayFast.packedGroup 6 0x3641b885d3046e25142f7822f046a086409387c11812345c25e84270ac23a3c0f392830cd21edc4508ee117f21a841c647b7996a1eda2f7c2c90a4a0ca411b822f045245f40fd881f195e2e3401487c10c4e0e4c1c8870101b234d468b84bf096e17ba40fc525045e07ec16485d30652049c2898b8d103e189c1b8825d0796079c3db88a117f20e3467b8c0b96f62e8c71c898897f321dc99088b4932b31cc4b18b6724de2daa3fcc4b70be5189e1e2824f068d0b26292825f059116a69338ce888bb16f45d18fdb15210e365be8ba71c722632164c5250f0a08bc1649179046a04fc08a832906d208dc3e081fb06da09dc1c68d3506e200c42d485c104ba174c1e5845d0aa21fe445085a3132a21dc3138c7b11c526566398b6716d642cc5be47f983f617043358525046e174c10c8cb50d1d11762ad93c6859330240fd8995078a149411a82290f0a04fc08a8329045e1c041e581d5207a0b242e9917d1a863edc1b885a9171a10cc63c845d08a634946c887f917ea301c6058bf91802315c5ff4d2583f617049e24cb5a4ce38048d84c79981207ec4ca83c50a4a08d409f85c11a8600c411b87c10862345a604cc09132b0974292491389fe2e9c4b68b87235e2af2292c1fb0656197c33192830106244c17485249227065c0fd85c1132914960fd832b0cc60c3473a81970cbe4a0c0418055004222b42e685d324924c9c63c852506e20f045f791bd1b2123ae48991f68a4b0b94167934d024e45f41e381c503f2036469a846f0b82095c6fe84bf096e17cc692851923ce499c47d852511d6189c489d1ff239646c2292c51918e61494489814b0fc11496292930498f3065c73a81fb0656198c186865f250649241678055115a174c2e681270a2632d46a18c791cb2119c2f684851a4b31cc6888b7d1a4a2f4a6c8c87711ee22a469688b49a4b18f42fd8ce89a2f097c2374cff8bee33fa686ce0111fd342e12f8bee99ef42644c28903173249bc5d94bd396f62f2c5e993e3174533b61ff8ba299d32ecc64b8b98871b0e3482e442598822f3a1f3c42507ce484a673c90719ab23fc471910111dd31e62e081fa98eb198c32f86230d5a12e42f94c6d9f560234027833284cf099c4a34c4192fe2ebc562887b150930e62d382629227244c5464c2b9a0e377c19b8d9a82a736b493d815291db23f41fe88ec983f38942218e14982715c46124b4b98262d2c21c84431c35304e7098c0d087a383a5f5d04f0a46149c4b64be1987630e466a43b3832e39d41d94bdd9a4a345c5f54b4b981e10d46094b1980660c340604b11a2160e2c923834695cb1b8c5a54abb8dc63ecc6b54a2fa57e120a489cbd9130e2b3443d8bb692132aec5fa47e18fc2258c55a89b116d6099c0ca8ce691f331cc5bc47799e2e2722313c8f70a8224322d4cf011e3d168e6398a648ad31de4467433b8b522b920fdc1fb0676097c0fdc1fb145e244c47c85691aba449c58881d5046e08d42ae855b0816192c2e785bb0c223ecc65c8a310b462f9c09f802922fa372a2d1c8d51aca234a2b4c8f9145e07ec2b485a3032e0cc45838c6d270a17522d1c56911f228bc48981fb043208dc11a8229045e242420585a3004e189c62080b718ea31e44a683c527d22c6463993390ff22f846028c0117fe35045ee4be1983e2f842488c2a98f315a411b85d498eb233470088ca988323e4604c55b0795189e47c8627046e08d41178569016e45f41e584df0aae12d42ea88f9078a0dc411b81fb145e08a420585a3004e15a44848913129a4fa445187f917ea30046058c090b2a2cd23fccb4118ea05a46818c410ff2343263acc791bea1fe47054b419b3a05a467946278abe0f2a2d1c1fb0ad224242d18627146124263718fb3144e17aa313c8f9145e14bc4a683c50d2e0c1c484842d0616334a2d1c8f90796157c2b492f3202a09122b4c8f9145e07ec2b4832b1cea0ccc131865f1eae169c2d18055209221622b4ca2f0b7e32e40fd85750c4e16e411a8229045e31d45a08a970ad131d62ba841107ba17c4018926304f204fc9214b41968228bc2df852f03f628c437185a10de52d061178a2f03f615d431385b90b7e32e429784c322fa102c26f84b1048a2a5c5a2895b165e26a48288b2091f328bc0fd82f705ea0ba4172825d032e0cc4583832b1cea0ccc9c2865f0cc649247ab802118ea23e42ea93e5168232d62ad83c68dc34dbc37080dd18ed2d065a08eb30c460e642a3941a91f31e1417b85bf0a5e4394518825725c623e263ac6e31ee217ca550ca9711a5293e5278b2315422f0c9034b0191a2233446a85fb16012c6658d8e0116312f0e5918541162d2cd65a7854116692d069248d431a9e17b2517cb41032e0cac1868a2f17863fb2636c5bf10212f0e0fd8fbf16820cac187830d1cea0ba49248c6d1d0e1754331865f0cca065c5e1854298db4e147b185fc97870ba492487850b723abc8728bc31c464b8ca1186e3060d2f0e7b185f096a3137c25a8eeb019a31d25a5cfb30be52d0612e8fec967300842164b11832e0cac73a83c50cc607542ae864b221a18441d94b01915e227c98f88d49577365c21e8d9a95033a6c9a14a6fa72e17b24d9d1bd11a518d62f685ef013a15f20fdc1fb0c6a26cc6ae8e7b066526ce4d986350662065c0fd8a2f85ee16ec40848ad80ba4a0a31ac9b303f6) (ReplayFast.packedGroup 6 0x17a62c58e012089168e8de8ee117aa2c2486b8a888af3117428cce011f4a2f4227cc3f907fa2dca22ec3fb07fa2d9a198d3851ec6508a122c1530d1e35944148b9282a728745778d6516d101fe164807f0ba6054c1858e752486168c6f88219046a45b427c836906da493c1b882650ba20914198890b11020a3446043318592174c1858df10d2a479c8f78f9f23fd09161858df11cea490c13281d506e2049c1228d0b0ba61174289821904be0cc21dec7d513910cc66b187790faa17042f4424583aa0c2c6f885d3059240642b084c30cde1a3c8f391ef1c8647fa0a9c07f0ba60b240a9822f0ee2250402a8245066222d4454890d10ee21ec47b433185460a9413282cf066247bc28c8e2b0a3d0cc66b288de848b01fc2e98153045e1dc44a0808305920eac6528331048a23e2198c07f0ba6054c3b8822f1282020c1648ca50756156c64d807f0ba60b24122415380fe17441648331043208dc0a9889b1b220ef41d69220877b4b0c2bc438d92164bf4481415380fe0b241d58331043208dc48085c104be228c0f3815311f2144c32788a1071a2fe433a86a10bf60ef45844901947a264496191ef0a320de491048f997fa378246fc89b0772230a198c07f05920cc42e0889b1b2234448ff922123de1464616926686630b2403f83311282020c46f8333075632941228c9a91bf0e1472f82630b820932451cc9b171a0ca490a45e9a13233a22d3c0d3018613522cec54b0ac109168de899080ff0914636807f04be250227cc30b248645b46db4245859213e41858e75248608d4122859d0b9e04fc08a8db706d2030c06a924f03aa137c2b0459d89f20c2c16492431cea08d4122813f022a36dc1b481d506e237c475c924f06da3a0c2df8943085a08dc9f885a30d2e482c2f485590b3a0c1c451459d9ac631cc1838bc2848b13e418592430b4639d411a8237059214bc09f894327e204546db836901aa07545f784291972091455044f985920eac27c859d045e2c349f290e50b4e226c4c88527183d167627c859d065a197c34c859d065a13e416483ab277e2f9c47c459d89f20b241d5859d0b9608dc58385c70b724e148de862b13223b8465c8e288b3b250c16484f927e216742df85cf27ca2dbc10c88df0aba2fbc480858b11ae2c0246fc943085a4fc41d58a3111be3df478d85510906293a2cec59d0aba0b2427c83ab194a2fbc47cc89b0b4f32e46f0459d859243944a184f9146223e47be907905920e142ea8e5f0b3a16942d38235250523e627c82c921ca0eac6528bef113632e44ca44f989f2156c3b8822f1eae008458388f9059214bc2df8ca5085a237c595c559060d13e62ad84f882a7074c0a94a4f98e6293a27cc2c909f20ccc1968237061e14bc2e78bf10b7e237c5f88ff11136144c1d5911120be240461b8aef10d913e629785cb165614bc2e7852f0b7e32942e582c90a260eac46f8a5f1936156427c8b39060d237e1d588de89f3049c7ab82191202161c700865309f223a2480c871116624048d788f294bf28f451f85650b0a42141fe8ab114be0dcc5704c1f8d2a264260acc731817268c4b145a7a1ca098c2ea85a7060d2d4697184df01ae09e45a84b6fa79e0b245c68e4f0652034c06185bf09a9268e55a8b6b27ce2b9a4cacc1f182923e611785bb1345237e51c8c9b1601227612f8a30885710ac6dc8daf01ae085a41acb5b169e444c52e4811a44617aa3f4d219019e22723c2c1a31b6d168e9208e5506d1149660a84391c39135617d932c876710bc91d8ae485930b2496281fb138a0b243c28eaf22fa07ec2e8852516de151c26a85a3046e08bc3f49245046a237c7558f61065a0ecc33481270ba602c43e084871022158468b81e726da1acc1e0883511d61a3c28b91ed1d52147a475c90711ee22d447f88e31fb2220241ac83523ce499c47591fd19f617ba41ac68f132920462ad8eba8a4b0b243c2917d1d5e1fa42d18237046a237c75582291ec20cb41d9865b045e149435487010bd91ffe4b68abd13722d9c5c38835014a065461f45258a4a151c3f0c6230d650ece7f5904725060e5c1cc854707663a3a2d1c8df05921fa40fd878522fa3abc2e983330656045c32f8663061a3d842e68feb115a411c988881100aa1ffc1cb83991d4a39542a382e91bd24924a0d856118ea3d742898d110b4623e43f0814b19a9237e16487e903f61e148be85d10ba600c4010813f0b9a1dc4199832d0cca197c3318feb208e302c1cb83990a8e108ca0d85f51eba0fb412f87e508c22f9c46f91e719ce47dc8ff91bf2361237e46f8d1119a92dbe7cb83c505ca3e5c06c8b6f078e075c3594c0b8af6411c604c623090217aa5fcc9c71816242a1d9c62328350b260fd82c9011614ac0ff85431fda063417281df04ba0eca4e2c52b25ed251686d90cb0319207e185836706d209dc76790db03191f565be829113191ede13c8a6e859307ec2e882c88c4f2e1c3ea8b668bdf27144c38b9f1c722de2164c2c90ee245f419982351d3e490c05881fb0ba6361411493270b8217bc3138f2106e21c044508d9117ce117412d83cb24a2079c28c926720720e32313c219196a34422f7c5131a223c841b88d910ab63f4c7f84525a2fa0f141e382e503f20362213cba3121626249378bb885930b24657802903f614941948b8d0c4e0e441c98d3522fa)) (q (ReplayFast.packedGroup 6 0x17e4486442b9b5e10ac019827e8a4b231c62888ca89ff014c04644f989fe13e429245218ac6161a27fce0f181a10fc70a44fba43e42b227cc445086e303a22ec45d156913be48185fb1219136e06b90e089ab2fbc3f4445d95ce29944d88e3b16f1108e5cf91eb157906360c690b11739101e11b938487cf13fc3ee84f687670314063863285e7162c280427f8af620420c6cba521562e820a9c08503fa063203fc1531b1a01fc3b9830b04fe174c1f3807f04fe14ac2e9808b02a639d46c6877316920c2c179868b07c211bc1d98e831d9e38c21d9c07f02a609fc295808b1b1a1dcc0188b4906160b24112878485e7170413fc2f304fd0eae58d89a50522255a179c1530616363403f877319a600c416485a505e64bcc1d942f38a5a1a2a13fc07f04fe173c0a98cef1cea36343b9803124860c2c16485bb04be0bcc1d583b38f0a493c49643ab8aba1e140c681df27510bce20581270a261564211427f80fe054c677840b1cea08646c687730592097c13f852d0b7e1a6432e865b07da0bcc51892e3095e3d0c85642f385e60eac59f8b43168e294c6168ad484ff054c73a825f00fe33bc2058b491f7e08646c68773006200cc921830b059217541d9840704fe4b8c3c24407952e26a44ad8b2115ba46145ab43b3824e144c2ac840b07660c1c54b840716b50f9e1f283e688470ecc1838835080f35945a291d109fd0ece2058307165e1a4c52843ab8b1638041ff8b6085e72ca4596938b15a630b452842818b162f2a13fc25f119228c2112c81f03aa4b020a9c07f1f7e054c6f8822f0ee2198c09382250b8e16e420387991fd2172c2128f6d07de0f741ed83f1076635ac9fb85f5096a031c06a84c1034e3dfc1528f4b04c20b2413f83ab05e60b2413f83ab050213fc5978eb716610a0614084ff084634f44048c810a6210745c0442394d2150453a43b39f7e08bc2128df1061a197c332928d11c109fe4c88a3911f24602112c07f02a608bc13f822485e74dac6f14281982e387c21e8e2684ff14b49f24255974617e45d3422582a637c4186822f00fe089417682f3187a0a9413985bb1cce4cb2112c153045e0a0c16483ab00fe057418e82250866022c12a91bd132217041d9425580fe089404582c902a608bc6f886630cca0eac7df8c4f084a3db4132825504fe0fc413182cf082e4f1414083ef08461f2c280442395922c247158a8885030fc41e6852b086611bc1f684c30a9e3a6c140935b1b4e19042de441787c6108c9fb42819c1e35fc6d1929d1c2d09fe2e0822484ab0bf451e85c10bd108960a98771024e01fc16483ab0816439420b827f237a0cc42ea8df1061a1dc41178fbf02ba0c742c9845d1afe0a0c16f9341050231fc6df80430412089438786c51dba1b2c7738f6f1b460954606427f859201fc0a9822f0ee2049c8728417081637c41d58fbf189e3db42ea845d024e439420b840b0cc619941d582eb04fe1bcc1f1848104c2137c5a5445d854a399c6428c39169509fe2058a8104fd10969a1829e882f28f412288f909f50ece770862b1b06306401e807b0d961b141128fc1041236a41f88dc28663117427c8b9084ff1c6c1f6415382a6173c2e381530ba209fc19890e5084a105c290918086630b2403f827f1f7e02dc3bc90e508160eac9e2845d0f9631fc5ba89c3014a261213fc5bb02a701fc16483ab1f7e02dc0a985cb046e0ccc19581390cca197c331830d066246f413f89910b7218ac7708c831b86360c91282891d6a270a0a9c07f1f7e054c26a84ef0a5a4f942e986990452097c20582c9218e0b2451e83b3150e26045638d2d17610ece334865f059228f435084db0bea0ecc5d58b95137e36c44d643b38cbe0cb409c865b0a5a0ecc31a87b704ca03147158b5114622a9a277c4d50592054c51e84ef0a032b145e58b03179e48145e044ef89de3f8454344ef9fc2136e53f9099150513562df84d50b82439226ac153082e145426a9149179d13566b28c40882f2ae44b38b9316fe21ec53541538592226c0a9841709aa4f942e9821918be162c58e8ab289ab46f477089910b463ad45ec8ba722022df220bc1530592105c2e984d50432162c2c38e010c9a1954821868f09b620a226ac2c9082e174c03f81531f7e02dc199832b024e0bf418681a70bd219ac26a93ad09b713bc1ff84db1c22410c7f08a6289b72ddc821867b14c913562e9808b0bd20eac0ae924d114638b433b86a10a7a12b426d84d5054e1c5c28087cb1fc22e6238bcc671a622fcc0e487168a03160c28086588cd72b0c6748bd321322e9c64b8bba8bd3264451f82450cd615949dd87ca882f054c44d807f1f7e0b2420587d527ca1a6410c82290cba196c334841707663db41f684710ef217a42c585870d462c7c2b28b3519ea2d8247cc9910a42091244dc07f0a5614b43eac5d502a717040a94245957e48441ba83791475054e2df90e5048a08640a985870caa226c29091d10b15091616487d50b7e4394199832b024e0bf4122889b0a42474420a489b8592226c92682c9114619dc3518ff5156e3f8446fd275170e06544b648a39fc22e9a44dc9910a4220a67f0924c848b102c87283ab048a264422e8e148fab01fc296852b21ca144c3ea821902a7054c22e858a8fab01fc296852b21ca144c1998127048a1174489477994be28e2327c65b1021) (q (ReplayFast.packedGroup 6 0x14ac69a922908de334c7b6432fa4e21752139c24d237a0b2413985cd0a9509ce8de824d05be049c48082c9237a269421889a3042613542fb8ac9130a2ecc85e8b74849b034c16f813b059209349d7822f1be2197c212827306664a0419743338c2221ec9da432f849a37c4331830d01a60b7c09c813b189e00d460493af045e10941f8865f065e022c2958263202207dc2a492c10d610cbe2ea824d1be2034c16f91bd0cc60c3409c813b189e00d460493af045e10941f884070fde3d8c16782eb202235ac26f85f5106a18f45dc93a517450936126928101a5093606982df237a04e409d832f049a0c2434384270f09093619980d305be04ec09c832f237a0b2409388f9049a08642bcc2e7065514fe6768b7a88372ee44c48b7b138e2b3c052819518a90cae2c486530aca13f45cc424d8a56174404582c90656197c18685a7049a3d2c856826302a63eb429f86ae8667034c16f813b02720cbc2ea8aa50fba0caa197c5cd080e0ccc8c387d485bf3a7c16f41058d0e138420d8f7b01b21374082430fa3160b2a16fd1bd0ee20b7c2c285cf0b8e0cbc0a380d30ba2102c013830f043215e2197cb73178e2b144bf90bd175d0c3e2e88771065e199432f8663061a0c3c20d824d090a10bc1f680350102018483882628b0b0b7c164877101a646f46c292810a97269448082cb132a1174451854b07fe1f2c56492f91765152e5e38ac51c76270226ac515173215ac3134431969a26a48ca8b5285bf3a7c16f44279076216c41793e310a90b9e700935a85bf034c940842705be0b9c2ea808b1b0207dc47a44278ee22a943ee832e85cf034c94082df0ee214ac2ea87dd05cd0b7e3b882c90ae2101c3f48d88853b17c42f586251f5d051e42e87b90ff61f2441787f51095034e14e867f1cc2051c2e980270816034c11c855905be24a4027830685bf0a742e98e610ab2051c013840b04724e6c183429d828e034c14e83090d0e152c12382df1286135216fc29d0612034c0a382de853b46f40a380d30592109c09393cf1286121c8538431045e37c44a092f500aa436414e82cf0b5110c634588eb134a302c87782ca884f0b248de81470d16034c3b888eb134a0b2c21884270ba214bc65c840b004e474449389ac8863269416588eb132a17bc0f5812f223d0b7e6b782530a95051e2e380d31b0a049c8de85cb1202268c2e68cb881a7161418480d306520c3c09f804f00aa051c15282eb05be0b3c15190d912862324331865f115a049c8de82c911c2035424184310b52174c41480268b531a2c2138a1d115630520a3c58501a60b241848329061a0c3c09f804f154a169c0a3805512862324331865f115a049c5f891bd0ffe174c7308239004e30a42a983068667101c94783dd0bf9034e2c2877106120ccc11b80d30ba6398411c825f08162cac01345859be20cb409393cf128639ac32788c9214e23f434386670ac616a42e98e610472138466d834d04b2144c01385850d0e0c1c261855322fd16a68de868b0b5246dc70048fd865a250c46490a71be2069c6e98127237a0b2465287ff0ba6398411c80270656097c595458591fa2c7c2c248fd91fa25f23ffc68b143a1ffc8778c0a91fb2e3c5d6926f11f90dce4c8890a81a7444411b8219059246f40698981084e0dcc4e14a1d91c6240e48189fba7c623ba4e1cd0d120526064c088c0937f26e45b380a512d926b64b6897712fe2fac8d649a39d462e1c5cf8b67232e2e62451ca41150a265c53e8fd915190b2e5398b9f137238ec55e424d849a4fa416545ef930207ac45185ef170e2d9c85e8abc914704bc61a88a3014a268a4d2c94f15ce2a7c57e90bd161d265648c8987130a472c4bf4991931207ac5fc4981933e253c57392a515e50dce1b981eb127a27ec4a3490197ae2dec4c48bb9217a2b3a47ccb03175e25fc56292f9150923861d48dfb185119ae7cf866b0775232620385cd24fd109e8fe84269137226c5814373877640a44cc8373132d228e4cf8999110224649f389bc91372c2457393e315e519ae335888090f73d9435648358a26152449647ef845e43343f7482989be0c1a404c03d27111fa6332865f28460f7424192e901aa30a23f0c48325d21f823eacf6304f218946b5457f89c218622a5c687262a3a3c98744d58afe42ba1d5c981158e42a45d842958b0e162c32a8565242e2ac41d54123a3ae152c6e2926881a708a403f82c90246193c3ea865b00624a9c5f886f51f5e0a5438085d104be03140698cb904061352327c6110c9e048c325865b24924a9a3eec07f0c22252411487d50246196c9538faf0e02034c7d0825f0aae42b23eac6111292048c32d92a70aa61c04359464f82464f0c32742e799420b9c0178b1885cf39d430887d5065e04ec0c181390c6a1bd417382788fab197c3318aa28f3334d468b43a58d0e0e9412483488f0b15f43c28667006639aa3c2c57d006a0fac2f585f10c4a09e211ec23d0ef315942cc471b8bf6454a38bc6850c3a15d461791a30e2e15242d883a90b821b8c16288248e2f1bd498d41238c22048c356470f8af61a1430e8cd304a6434a362cbc716e62f045e78db1175d1a4e8a68693270d0f9e1f3900b175d1a4e069827b22691a2e47f8b911d6225fa335c1eb12311936052828e8c8336bc74685ea8bd3289c57245bd9e5e2de22d1c9071216) (ReplayFast.packedGroup 6 0x173c330813b0af71a0c2bcc6610cca4c3a2bbc31110850c36188854b061910562c08b6107fe1052292c07f0a4a098a2a5c311073e210a292c2191c020c9c51542dfa0c20e548e684e1238a15fc16f80d88a43160450b8aef1e31146643c887521322492280c1f92579091e0178313048e486a27cd40b04ba4eda277c261259113b617e8219085513564538a8e89033274682912f2002184c1008fb688bb0dc486e41978d0e187412585c1032d10c60138b228857210c213d129207510962ba8fa688131594204441b832a06da20bc5d1004d10561fd8b28880f3fe42818e3487db15948a843e991b6239c1fc88ca87cf235c29242df872a1a1c3fe83e720c2189412482df20490f9e12589d724123d121efd34518250ef60618d60875f01fc76243ab808e3ca21d3c0ed1cb50e961e892ca873b0d7c3c8439781ae505214bc0f5052d0dce1d68878866709d46ba906c866309d468c91350c4229ba197c0e31a390cae3f18ceb0bea4a6a187c68706220c361cf87032236425a17cd20b28250bce0e9834685cf0e2c91c42e3a4123d141a342df8cb6198c1ca83a5212d0b2e1ca9061239a1384932815085933f3492e42c584ea4d9214ac2ad076e1cba148ca39083a28fa140c1f703fa372a13fc18f27e6062a13bcb67014a26e2139d2a91ad609e406b892284a32ebc5e3824d9f022dca11bc643146108d69a28150845f0e9c91e420b8e3e3bec105422991ee11e44714225896a12cc35941e5834e37b20cbc575166d0546312862301b1053e1cb8628828f0994091c4710bf9034e06282e3058a3582060c5151d4501fe8de80d3028e3634185807f275e1a2412591251d3e065c9849271022608641148235243603042bb8173188e05dc2e08cd30d264c042df85b10bea187c0918561098618ec0d3828080ff01fc0a780d3028e0c2c6c68b490ee639d492180330e1e1a4a0a7c1470616053c9e780d300fe1a144a18e6b0cce15d46f88692829f490c0a3c0d30b7e0b2406981510d120c241258349224a077c0f293fd029e051c0cb8f35075e3aac2bb82cd19a616c20a3c0d3044a16ec0a3422581a605441258309224a1a241a482c903ca053c11785b9275e46f44cf8b03153e2bf45878fd915cd051e0a893af01a61a24184824b224a0d240f2814f045e4ff40d485b9237a092c3448147016e4f242bb84ed07be0f942e085b1034e009c2fa841b22a608944e0422f8aea187472090d307ca13b20f2c0d302a21a24184824b069244940ef85b9237a4c3c66d8d6f04321484345415181a607941648771024e46f41178151157908be2dc84150b82069a0f2d1bd0592034c03f8717134a079422e830f0b82009a112c63b108a13245bc41e58b72034a0a9c2f92819054653988df15e50416277890a81a7034c185924302a6079403f8683020a39d40a88e9c820b07940698e7502a601fc34182530209079606992431cea08d41858df102a64e6433f8e6125024a0c38a854d222d054e0698e7504520c2c6f892430d264e6413b8265024e08dc10c8d8d237a07940a9807f044a1dcc29585d10af6094420b839d04fe0fbc3cc4225a37a054c0f280d30616490c9cc82651cea37c411a823704320b248b6836906e2174444d88a1051a0dca0a9c1e501a639d4114830b1be2490c3499399046a08dc6c691bd0592278c1178773011614ac112857b103e3d2c8568c0902a61fc2117d16d06d20dc42e8889b0cd60dca0f2c0d31cea08a41858df124861a4c9cc827704ca049c11b82191b1a46f4164840b049a01fc0f2822f0ee609cc128839d1eb2252430991c70b3909461859243273239d482e90cb128a09441a3427f86562dcc4bf8291138109ce2bd855902ee25247d98c1b07da094c519424d81a639d4114830b1be2490c349939904ee08d411b8d8d049a1dcc2bd8c090baa18444a4854f09ba1acc1d180d8849b17548b6861106d225241d18f58845f069c44d832b05020a344e041e5834e32e41f3832b172104e620e9402820b01fc184893e81a7034c03f81391d3a08bc069807f027204144a683090d0605460bb91b88273034c1178237237a04e4362821905ce05420d3c3310ef9054628c86c4827304e42e98139020a049c069807f24e20b248de822f043217442bc850082730414069807f045e04e445f82530d060c241a681771d3904e6117825301a601fc18482c9237a4ebc938822f04320b2c1148295020a10ac16f8ff304fe0fa411a81390afa199c33484710902102c0d3812705e6093431a85f50c2a048c1398331113a157426e8eeb02a207941b886a106560eaa126c219059610ac20582650e02097c12642f380fe0c2411493af059246f414a82df1fe609fc1f48235027215f43338669024e144c2ac89490bea09cc198891285bf01fc9d782290612250c5c68253069a0d1c32d8701145e204214ac8630ff620344f7884a849b0ef414a833109f2162c1264295968a0a5456e42cb85e64d6c7008500820b034c082422f81a608ba139cb5b22c22cea126ca9d179d08be0cb807e8277091c12487b6820b3a7c03f40d381a64a0412680d305be04ec082822f1be20c3497a8424820b09cc16f8dd3049a034c8de82c90b8e0b2c18483a5028e0412165c5d1004e049c19889a5082a0b2a139c2df049a034c09d91bd04e60c2434383a509c2051c19785cd0116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc65e40bd855602f20f2c8d5083a24120ddd0df027a3d448d040e798d63ecc3564083896a18ca01ec3151d21001e0a080070b9a001c2e5852f1972333434a85cb24f1001e0a081bb2136001c01e808307220e4c69a82611622174c073837308da08da073c3b5066a49e46598cbd19960aac07780e705060b643968f0b203e097c65540e7997a32cc7898c3505560cd412f8cab017b005480f4083807a001c0418c99011202c42e98ef308da116c23291bd0c3e49e46658ccd198e33146a08c34807b001c0dd80bd0726039c4ac83c105d20e4469a8b110ba646f424c843324f232cc5f18ccb193e015c01e939f03c900f6923834502aa339464a92eb195602440de8cb7007a0ac49b740e7800e06ec05e8391072634d41b88b11213617042e8851917c6332c0738237000e17042e9909b037602f41b885d10a322f8c1c883931a6a332c0738ccd24ce015c58881e517ce39048fe85630a4a101c5e740e7997a039c65985d10866118422b8cc5198e00fc35c849d19a2388499c848b199102f684d85d3076a0d1c9238243048e02f419a8cb31986325439a8cb6848f32645889249005e15ca121cc99068e140417941bb800e050412c909b0ba64cc41c5834103762f9c0f28373046f333428f8e7d1115079693c88b51cfa225a0ddc24926620e4c69a838b2136092c2e981e504ae0ed42e8837317c632f40dd8cca83cb0d041b881e505ee0f047f8838c83cb34d41da92791996174493c8cbd17c606ee219825308c2115c6558cc5198e00f47f2849d1c421b44245873119920b7499c8cd080c34c8c44040578cba15e2003d09b00ae098400383ca80af0b9c0f28689048e0e2c0038dff0e0216ec1258393072201841e582f512b20d4c02b9291037614bc3f385610ec216c20ddc4c11f0d015e0f280071bfe16ec12582e707260e44344824707161c0403083cb05ea0d4c66d80570fce32e4705869516da168a02bc0610a5d001e0f2824b05ce0e2c03083b504020f040038de5110639ec046801d037614bc65c82c8800f0b9c1e081e50d12091c125859300c20ed413180570506156c11b91250df62f9c65c8c071b9e001c6ce42378716491c0b98cb91a8a33341218869032a221202bc38b00ae08ec00e805b037614bc65c8fcd0485079603082c300c2080411b808d00a646f42978cb903c908de17383930722080406c806107820cf42ea84d704c6156c11b8481046202cc2c442378782098c1c98391040203642ea84d707163ebc02b911d1972102c7f1823724a2161219ec2e700c2156c1c5834106860cf42a893bd19722452179c26302aa00bc00e823a85cf0184179857f05cd15a66cb84a91b3d0b9e17383c285e707e4179868904964a4c4eb42f380c20f14173c2f70ba9090e6ce838b07220ed419a83c11b9e0aac1218f0b0e5a0b9c6f2888324b90b9e6ce8dcf0556301c13180e705b20a0c7d7907b24a10b0e6ae85d484d30aac5f640bd86e649e2030ce9d0b0e018434185bf05e60e4c12382e70b9e18ac0a0859d1d3a0ed405e92d704c2097c12c857b245609a465e8cb3192a32ac61a855b193e06b467e426990ca10546de413b9996331421a8cc6817b16742e780610d0616fc17983930b4e0dc40a082c30af648ac09d8ff10ad2102c134842f085a031c01080b1160a02f443842c384ae04ec1e542698b9e16fc3158e9d0a261e9c0c684151d4504ee2ad8e9c80c3173c0a08683048e16fc2ce8e9d05e60dc41c885870e0217a403092d704b204ec5379291248e2c1405e87a312f60b0c663413b9d3a161c20581410a26157c05e87a31996331466384350c6902f62e785bf0c9d018674e85870b9e0bcc1c883930d06091c2ce870100c216fc2f486290ca641c412e895905ea102c2eb8141034a2c1409d8307017a3c5425792910be502f63d08067060e05045038031020e0e1c9e187a7017a10546628cb7186a09a4655441590ea21e42fd89248277173c74e85870a2618d409d8953123a04c420a46538d06091c2e785bf04c608ec537801d02aa4a42314c5cf1d3a161c20583710a2616fc2af83070ca501862df82f30d06091c2ce8e9d0b0e1c042f4833d0682094c030413b8b9e21ac44388cb118e04cc20a406188160bcc1c98371028216fc2ce8683034a1984183905900c204ec31446619d3a144c2e785bf0ca718d4327c519082918d659387a3192e2cca314c1250ef50bce99882f28ae70f1c0fc85728c2715c430993848b23097c2c8462792b626144c4898d12c617ec3f1461f8c3e2202312c3ef0c4708649c2461f91c6050493c80b5283a21da30ac57114dd015e02b91368c27461c3db42f385e60f1a2f8c5fb179117be4c38133173d17ae5cc8133130916a64dc813312311616488898f23062682179c2f30b090d4e2ba862101b21fe42d8402b812e006c04d802b01324bc43e4823b1862329c6488ca906a60f04656458ba4ae17c22c3c55b1bfd14860ca8a20882b3a742898ea31d3a144c2e985bf213601fc2c382cf082a162c11085211426464c5074587a136167403f81410d06091c2e985bf0a0210542c585870e021bd42c2458b936e26ec4d083ed1369161e2c0840b043208848ec8aca882b162c2c385650829169e0118e8f02a91676188838b1fed162615082a5041a0b9a2c2d20d0ae515fe125868913ae48245b181548277) (ReplayFast.packedGroup 6 0x7c2228cd970186154c6cf850d19e609f60bb8cda842303f45fa81011a9a030c310401181fa2fd407b8c69007204046a680db042200446cf827d0f42114403b861382ba4fbc0b58f471965114613e8d97095600446cf81031b1e0abc07e8bf500c603dc634808f0202353406d86c90c261d040de8d3284fb09f46ce80111b3e08446ca81031b1e0abc07e8bf500c603dc63480390202353422886290dc63664253848f122e34cc3098f6e802309f46ce82110206363c15780fd17ea018c07b8c690072023c0808d4d01b6030c25681c300223c1c23386270f423d34314c0fd0202031c061815d1e7a4fba313cbf51a9a1896760862182ba4fbc16cc16b0be509f61088d950206363c15780fd17ea018c07b8c690072023c0808d4d01b611149bd86c904fa367c25681c30e8109f606d810301fa03dc63481011a9a08446ca8bf5007211149bd82d90d9e1c2c36586d71e0e05c40318d8f018e03143098d33035a06f413e8749014e07bc0088d991b160a0c1db84ab23e63ebc6c98d9706be0f8c2298bde8c271b240818d8f055e03f45fa806301ee31a404781011a9a036c3098741037e18669598cf28c2712ac2538d970bd7395c6cc42d98da21cc436586d71e0e363c1578bf500c635cc8168f99051632cc0d682d91a6607a408a8011210212b46cf42118206363c15780fd17ea018c07b8c690072023c0808d4d01b611246cb84ab0bd6367421f937b0d921b2c36892fb0e821b5c3988d93037a06fc6998cf3042235cc7cc828b2041084608d80fd0202030c05f905b067e0d14791881d042117ae2248d970956040c6c782af01fa2fd403180f718d200e404781011a9a036c06185eb00223c1c7a693a70c1f05749f785f399b632ca2f5c1011a9a17a60e185c38aa6367a2d9cd4d17ea4fbc0b58e4f196516c646288c712a604b44fa41259efa0e1462c8f730249169e71f80191e65162684e8a348aff18cc11a862e8a4b14942c485b1130a2e642bf8ac90bd616cc5ba8bb30b4e32345e88a8922ba46222d9cbd50bd616c44c28b990afe2b242d38fdd17a23b8417e8651223215ca2d8cb99178201fc51585eb208643d22d3d0f50c4a42522bfc07f0afe28aa2c5cf1104320ee498b8efc8b132e642e88b4d130a01fc515813317662dd41fc90b48343068406c81a324ed0c9627282ff1f1a0c9486190b48b0b17d440a92fe8aff0c042f583228af33ab40dc412384ca048c29c4573a13e1772292c07f145512561c58c98872b19d42fc9160862b03947694281a37a49e210bc5c3004d07f603f8004827b163c2054005a37a173c2e880050b02069c0fe813d12c62dac85c8b66827b07f42e880050b02069c09e82190ac20c5493c82170266414c3dc82810bdd0e4e49e813314e50c5610b885f2271085e5978fa5210a2e7c3078b9883fb00145108a09142a07f49a74005827a15840f38005144a24ac50481fd186608cc4c941fd941228542e889ff07f22884272892b0fb6158493c8281112611e489d8e48800b17442b08217000a16cc18a839324f217ac49681fd0266258c1fc895a83fb07f441d8b67050218642f78db1174d0e4e891813c862b2e1c5b583f91675001609e8005170e25dc0999122800b04f42b081e70bea448c93c81ff125a243c18a813309ca258c3dc82810bde11e472483bf0776177c0028494862b49e40fe863710762d9c14086190bde2e9c6d8919e842f069c4bf8baf21722e4209ec5c70c8a174420585610b9e16ec0d3813d07260c546c382171462399c73d82a5190e0d1c66c43938b9e069c1c8c40b1bd50c562e885cf0b7604f40d3840b0876379c10bc5d1271d04f65a28b21165e4f8c5a6410f83064952064c4330486478421692f300622fc45ee409381263daa015c07f021e001c08780c900fe095c00d8029268a04f418a8fd1042e173c8de87b90ff61dd4015421784ae03241c88395019a027404d8f55042d0c5604b8099072a01fc1748ea1160a1eb43cb87930f7608841d68e010f7216fc3d7410f81920e441ca82571db607fc087809d07960bdc10b80cd013a026c7aa410f83fe0f2c087928901920e4c1c882f712b20c5478a84b11a6a35ac2ea86890aea441a18ac0c90726256417a82f7021e07fc76d928907220e5412b82170c4213041c485d5062a184a087cfed03fe3b6c944815d01920e4c1c8839504ae0ed417b82f512b23bac25b84b9097615840d28389016a144c292810f0b720974309410f8816043c34a81a6821f0cd46f58d3f1ab23404076810e8a4b144c1a2817710b22c1434a86268193150c03f8007013600a404e80c902aa162a1a3c5a91325095e1c5910b078a432c12b83468a334a7c5a94397a59e38021c6c38d237a2d5a1c6c7b3071a47e45ac438d8b962d0c3d98b59071a29641bc8adb03f627f41cb910f134d0e5e3d98b59071a29641bc83968a0315c41629384872f0dc464c8ada871b2cb403f89fd2512419446843739f522d3219ec43d06790d4e34883ad0cda2d3a1a1c9df13cd0d06084902a867b213c03b431b8556407a11dc20d00fe08ea18ac5fd072e3eba173c22105cd0bce18d842885cf01fc4ed42dd8922397473c42c994864962070c0e127190b0e24d848b0ed10ac60778e450e51094e01f8077048203946a8424998d610bc97992a0848f0afc7494243885e10b40639374846f)) (q (ReplayFast.packedGroup 6 0x18e41d340259b3203c45fa80111b36367c1088033004a3652019c49f007e478a012cd99012a03cc6a681c301ea363c0788bf500d200446cd8211018e03140128d8b05521b0c1d385930c6e0ecc31785030bfa36742308026804b01646cc80f31a9a03d46c780f117ea00446cd802500660a6411dc58f047500ce5fa88091ae5009604a81c300d200446cd849f0422036c06380c3018a1b2436786d30e863f0c97d870b0e723d7c6c984d30b26143431b82d3076618bc67981f50d5217940ae8022801303cc6a681c301ea363c03480111b36127c10880db00121b243698f070e861ce49c680331b6a362c1e692991b4100260798d4d038603d46c780690022366c24f821101b600942698db50c6e36840078d8b05524e3400487450065003e94c87210b3e0faa004c0f31a9a03d46c780f117ea01a410880db018e003c00483cf1e824dec6ca8ef91b3a0164230840e806708440088d9b01ea363c6da8da1093e036c2f184d30c6e03c45fa80c701861d7c286859319e60ecc91a84830cce00c4343815a804b03cc6a680f117ea01a40088d9b093e084406d87570ea61d142f480f51b1e03c45fa80111b36031c15682af0552364c6d08d8b0bce122401983cd07d64e0c3af86a90b263e2a006cd9f004a003203ecf071d4d009601285ea80f306b469940258022366c24f8211018601e43ab87551e0e1d3436b80251b1e03d407f80fb18d235345fa848d2036183c7604025842200446cd82ad0552364c6c5807d18d200946ca8ea728322fd2012c47b0a620094699407d842203c40798bf51a9a01f49d3815d27de131c6594079842200446cd80db099a12342458c691b2a03d46c782af08f900360088d9b1b3e08440068c6901e203d40798bf51b1e194c6da80791b42366465f82c31b29194e5fa80631a9a00446cd849f0422036c3a985e98bd235240ae93ef248e34ca2f4c0630eae1d4c783856d000601da03cc2110022366c6da93131b4100360088d9b1b3e127c10880db018e023c0068cf300ca07343a08753099a12446ca85050e663672006c0111b36367c24f821101b6031c06280bf001a353407c936917ea363c01c80791c421b4c24887391b2a36d423eccbf1b410cbe0b78cb281132fd401c80111b36127c108932a801b023c0088d9b1b3e127c10880c50bd21cec2b68063000200345fa80fb1b1e02246cc848d065e11f4141828b050e175c6b98cf11b1502260318bf501121b8a2f4c2110022366c06d80c70d921d4c2668491091a36546cc87330dc636742278bf500724de2108c0111b36031c21982111b3a110421d8d951c6e365a2b4c645196508461088433271e08440638da10ad21ccc6ca45698022366c25080db08862fd407d80f11b1e31a431c849123b6040a108c4330022366c06d89091b2e03ec07880f900d2127421a8d8f18d235346ca808f04221b5c07b8da1055e3d04228c1bd037e04066998f9519e503de07d8d8f00d200446cd849d01f235340788c69011e084436a92fb1b261b7c39c873b1e1a014c06d845101ee367c0808d9907a611f42eb8d2b0c6e39a2080c0fb1b1e03e46a680f118d2023c97d8d9307ba17a46c58569020113460be8cf281ef03ec6c780f118d2014c0088d9b01f2353410886d51e1a114436f8739093a036c0e184d10c6e03da2f4c5e720e6337c2cd8d468ad33c340638eef0bae1222228c0111b36031c2468d99081f0f7494c8489081e362c2eb858f1dde35ca108c0530206123409ecda51b31040e811810184be35ca07bc05301e231a404780f91a9a03ec6c780111b36127403480db01ee36641ee810102ba060c0be8cb319e606c408186d90daa1b6c77492fb0e161d8c2868d9303de0cd49bf8d9e8207103c816858f1ae504060788c69011e03e46a680fb1b1e097c6b9828b02021b5437e8939196504061ee80db0e820aa494c8d8a81ef014c0788c69011e03e46a680fb1b1e00446cd849d00d2036c06380c5091a0f4c12f8d730086408c14586d50e8e1cec97d82a908fa364c6c585d7210e18bc83986a90b720f84208401181ee03f46348bf504223dbc0088da101fa2fd40808d4d01ee31a40818d8f018e031436486cb1e0e1cec36b8451086617a43298d9f027a11246ca86430b423dc46d7862f079a36642eb848f094a11f209ec43317ea018c04787a10ad24bec0708d931b1604f46b98f99035a3a147dd8d328ca72fd430c85531b39193e11d8d8a8c4310cc9c74619888a10fc6ca8cbf1b2d17a60e185e91b3e3674222843f0c423652228c1011a9a11440e181bd037e367c30c8d328c434ad46cb44518d9e1c2c36586d70d923e6c10880fd17ea04046a680f718d2040c6c780db018a114465981b1205a1bf40f787491ae60a0c1db8d8b1f5e08346c983511cfe1c6469944518d961b5c0088da101fa2fd407b8c69007204046a681031b1e036c06184510c8a029c7cc874905061882322c1ad0c6b4e1c69946299e76408c14182870c4335cc60d8d8a88a336642288d9708a6366422886211b2d11462288d9d0d921d0c0088da101fa2fd403180f718d2023c0808d4d0206363c25192e725f6140c2c98d931b3e137473646219b3200446d080fd17ea03dc6348cbf0c8616846ca83b3200616040134451842200446d081011a9a03dc63480db0bd21884659939108a11886367870b0362) (ReplayFast.packedGroup 6 0xa2c1438d731b16083c02f831704f103ce1088ec10d961b5c01c800301b6031405f8f3b204602a4141828700ba35cc6c58d33041e017c13c81af062e0c2c9578cb2801b02fc06380c51c8e363c061873718d203e45fa80030cbe199410880111b36036c248800d1a6603cc1ec8f3b035e0a0c1458cb31ae6045c02d8c1d075e0f342c0900481e7030c07c8bf50006198c32f807982ba008c2aa8b40801b030c06280c70e6e31a40088d9b092202fc7238d8f01f22fd4001821100ba3cec2aa8d9d001a2d0202ec0030cc6197c33280c505060a1c1b28d8a80672fd4007c2111ea50026001800f01f200246a6400f82ba000c5fa81611966045c02e813e801b05740b7924119660c440e2400982be32cc03f8117021d000e0078d9d00662fd40068c6901e635340b880111b3603d46c780630422036c06180791b2e12740048da1055e18e46da93550ea6000c01d8741196606f431a4009801a31a40078d9d00662fd40798d4d02e208447a9800d18d2003c6ce803317ea03cc6a6817101ea363c00480db0d9e1c2c9c084191b2501e603c8d95018e03861ed844d085101e60078d9d00662fd40068c6901e635340b880111b3603d46c78009042201e412986d30e7236d41618da11b320f8c2d08dfc801b00cc5fa800f1b3a030c1d3800d1b2a040c05f80c7001203140708d4d1c8e363c0198bf5001e367410880111b363b0479d86c90da60a0c14582870e761ce46b98d8b1a7633c46d085d70bce3cac6cc400d820602fc0638009018a03846a68e471b1e00cc5fa821101ee003479d43a782ba2d040b785f281ef00cc5fa800f1b3a05745a0816f01ee32ca081c0090022366c2468d9909224ba46ca40f78186336a070c03317ea00e40078d9d001208440088d9b26f61b2c36b80e11b2a0b6406d80c3203615a405440e180662fd40078d9d007208449bd86cb0dae00446cd80c309223cc480d85688067030c07880f918d235340198089836215a2019c0f118d200446cd80891b2a12440198d9701f6363c1088f310dbe1ce40e38da108b64e3a044c0332832365a019c0f118d2003c6ce80090022366c0198d9505b200446cd80f91a9a03c4634800f1b3a030c0f987550dae406c659850709d633ca019c0f91a9a03c463480111b3612440f987570e7a141c9588cf302ea32ca007c009001e365c0448c69006603846ca80111b36124407d8d8f042203dc6d081c70eaa1b5c08140f780d200446cd849d092203dc1b1d3811b2503de07c8d4d01f6363c04792fb0daa040a070c08918d200446cd800905b200cc23180fb1b1e022463480111b36003c6cb821101c235cc81186df0e72071c07b8da081c300cc23180090422475c2c7802680670224634800f1b2e2fd401980111b36127410880db1d4e4dcc369403381122fd4634821100fa002404480bf018e03140078d97004a35347238d8f0eae022463480111b3600242468d9923e6003c6cb849d0422036c06284d31b6a18dc6d085e305ba166c33386a7272d00966348bf50022366c24e85130422036c0f38033004a1b643ab80e11b2a133416cc48d04774ba46cc40e19d821b2c38880390922406c751878c8113002410880f101e62fd46a680251ea600446cd800f1b2e127410880db0d921b4c39c84d30e86002400780f101e6009403c8d951a9a03d46c78bf50022366c6cb849d00d2084431b86391b4211840448d931cda164c7af8dab1b3102261b883b725f60f0c400407981e6353407a8d8f01e22fd40088d9b1b2e1274034821101b6031c062803f0c0e01dc2c986c90da63c1c39d873900f218dc31c8da11cda18bc6c985d703824cf47958d8b0bce366203cc0111b36127410880db09a500966a6861317e9003e00480c708ae24ec635400d85060a2c1438d731b16017c11d40099b3e00346cb800918d2003c6a680f9004a02246cc402581f22fd401c80250022366c24f82111c4203fc6c780f917ea023c03480111b36127c10880db018e030c24882dd1b2a362c1ee82a90912175c03c87231df23d247838f410fa23b040e48cf302ba47ec6994079850e0aa4034826b1dde08146b98fb900fa03840e481cd1a66046c679400f804a023c03480111b36127c10880db018e070c007856d0dca3d043a980331df213345fa848d092203ec6cc8d951b1e014c232840e801f00940088d9b093e0b645fa80fb1b1e0ab41548d931b16003c3aa874d0dae01e46cc83d3091a3e0c2868d3319ae33ca03cc0111b36036c06285e705ba408c6b9820d19e24e0c141836300f202b216ec49125320f746ca400f842200446cd80db099a134c2468637001e366216cc0111b36127c10880db018e00cc3ab84cd091a124414cc2d91b3100ce03981e70422030c1d340258022366c24f821101b636840128d8f01fe03ec6a68bf50066366424684cd05321d5a019cda1004a363c07d8bf501fe353403482110022366c061803305ba1d9c3ab83a79e0e189216ec0111b36127c10880db018e17fc16e82d99246365214cc21101863c1c2868ec119e6057416c40339a9a023c0088d9b0422030c2b686c90c4d009604780690022366c24f821101b60abc31c8db5074e1d5c3a98d4d1e0e1d046a480f9039a34cc5fa8cf31d8205749234009801a365c0348d9f042200446cd80f501e6363c6a680091b3202540128da1055e))) (q (q (ReplayFast.packedGroup 6 0x114c6cb4003801235340438bf50036000c6cd80090abe3532044c07f000e0562043c0031b3600246a6855f0006366c2358d9d0006366c0048d4d02ba00049a9808d196600740b1935d19e501765fd808c8007000c02e807d9cce2fd202ec00300123534000855b1b3a3dfc19740518a1a365a001c00102ba000c6ca805119e640dc5fa8161001a32ca028c0031b2a00246a6815d02e632cc02e8bf502de01446ce852f03a60554018801d02b21a5c6eb858d082101760ae8001206d01460048d4d02e632cc0018d9502de11846ce404582264952021c0e3099e02a200dcd9d168205bc0b98cb2800731a4071815d000212440018433086a110c6cb8bf504be02341308d730042363c14590231ee21b746d08731055e4d8a001cc690922011402180510006017404e8d9907a2100c03f8029003605743e78143026232ca02ecbf5092201140048d4d00223882001c04317ea31a4395800280a3010c5fa8d8f18d201f424886d90e9e1d5c3ae9023038e0a0c1438d731b42362c1068c1b058e09ec6cc85d726cd010e634805d004201440218d7280f33b5c67940438922038c02182611b1e408c36f8739038e36847b88d97093a133202ecc6902ba0004046804388da116c6ce8d411b2d0046250849f1b423d9c6cf400982ba00040088bf5001233cc0b3815f1b3a32cc02780328047124496c400982ba491c0088bf502ba00040048cb302da008c6ce40398002008e011801d006711b4046402388da32cc0008d3303563eac6f28d7318d209846c78bf70222364a004c11302ba00445fa804f001100460b58cb302ba003603f8140801301fc0a140038da63a9a000c0bf0186000c32f80231a9a000463480f117ea00240ae816b0b6632cc1848055037500260008c6901e22fd403180f51b1e00246cf80231a9a070c0088d9b093e000c10880db018600cc6c5800d05063d4c14a86c90d9e1b4c6c9870b0e720d840fa87671a660b4c6a4403380c6070c24f938d1e0e3d4a006c00118d203c45fa806301ea363c0048d9f004635340e180111b36127c00186630cbe199406d80c5042a09e41b2835f1a66364c04883b71da900060048d9f004635340088d9b093e084406d808f006613343aa87530eb21b5c385800d03b602a40008043007215b46b98bf504b6363c16880ac801b003465980231a9a030c32240338022366c24880331b2900360088d9b0012367c0118d4d093e084406d8041036200346ca8033238202a2019c0111b36031c2468078804700246cf8003018e030c062873701fe31a46c78023196600cc37f808705060a1c02e8d8b1a66072410a8279035e042c768408780661b6406180c5018e1cdc63480f917ea00446cd819d189a0a6203cc9231b3100ce0118cb301860314063873718d203e45fa800304223c1c760816102de33cc0078d9c804700246cf93c11a6607240018023041e030c06280c70e6e31a404780f917ea00e407f8d8f0022366c0048d9f093e084475386e10d960ab415782a90dae364c6d08d8b20e60d7c13c85e7050631346cc402381860314063873718d2023c07c8bf5007203fc6c780111b3600246cf849f0422036c6b98ea70dc20a2c36582af05521b5c6d08d8b189a02ac16e8d98801f047476b400d8922470479840098006084400880db001a353407980091b2a003c5fa807904a61b3c38581f1001236541088011001a003c03c8bf504a61b4c39c86cf0e16000c6a680f31b36036c0118c6901ea363c6da81f51b420edc1b14023801a353400180c30045003e0068d4d0006030c0788c69001e008e0d692731a65003e0048d950022366c0788c69092203ec6c782111e621b7c39c81c71b424e040088d9b01e231a40048d951e621b6c38580fb1b1e000c0068d4d01e6198c32f821101b6030c6c983c301c20edc04381ef00460b8c679814b125d00260068d4d001e2fd402980f118d200cc6ce808908c603ec001821101c20cfc6798009010a21aa070cd8f1a9a364c1e18f688113000c06181ad036234cc659826f211900ce0078bf501e231a40068d4d01860224019800f17ea03c46348003001a353407980111b364b54386873901ee03841ed83dd1b2e366424681f281ef00446cd8033001a353400180f325aa1c1c36b800f17ea03c463480fb1b1e036c1a780a901ee12341ee8d9881e707040df8d93067e33ca070c0f118d2000c32f8665017e010c0208d731966045c53d4033801a353400186630cbe030c0ae8167004633ca007c0c701e633cc0078d9d0a0e03846cb4025833634ca007c00d1a9a03cc67981bf00e601e403180030022366c06d906f1b2e127401280f51b1e003c783938d1b16085401980950122366469981211f9d00ce039800d1a9a41bc6cb802501ea363c03180f319e606fc0088d9b093a01e40078f070066364c45b8d551b4100ce039800d1a9a41bc6cb802501ea363c0088d9b093a01e403192fb0d9200ca079c07300f2018c0068d4d000608440088d9b01b6030c19f811d1e8a056c6c9831301e632cc0c7803b20de01dc6cb86c9093a009407a8fcf1b1e366404a92fa81e7000c061811d02b60c249ab4079801a000c331865f0186057401193ee801b000c331865f018603e45fa8079001a365405f80c7018a391c6c780c30e6e31a407c8bf50022366c16c80f281ef000c06280bf0506) (ReplayFast.packedGroup 6 0x2b66cd81550025008e289801307de366c0048cb30006000402984630d9a40dc6a6817d19e6008c6cb813d091a0ddc28584f68047004c3668d4d000240dc0be8cf3037e366c0048cb30006094c13940139b36365400984350201004e6cd8d951e621b64377800307b22fd40048cb30082004c6ce8023026a02b4080c0111b2d02b679886d90e7a1d1436a8491011e01a41e78e79080a1adc10e8e0080470024659810902160402009cf310db21bbc07184f51a96004c01140439b36038c0048cb30082000c11d8d9d0086365422084f51e62008c36c80132755010e31b8d9b01c60024659804104f2395c11d8d9d0c6e366c0048cb30082365c21d849d008612346cc92e9015908ee11d86371b36038c0048cb3008209bc6cb84590dc609e66cc848d0936476c054426f8c6e366c0048cb3008212741378d95092210d4021426f9b3608ec0048cb30006000436690371a9a05f467981bf04de09ce6cc848d184109be11d846300a60f74806423b8c6e366c0718009196601040018bf507b2365411d8ec1038a1b4c24687391b32094c6cb849d09a5094e22586e28477366c0018bf507b2365431b80e312124e541ed8d99083e3e1424691da845b10cc000939512121924999421597ea35cc00191e51b1d08469dc8272841f002465981b102a908362af8d9c8307000c2a981f10386367a0bac009196606ac08580031b3a352c0ab416180023bac257800919661bfc38c81611b1e3a6415f93ec82c306f400180eb03e105160048cb3028a2fd407286ed02af39446ca414599e6141c9198d96828703ac7bb413f8a1a03dc9238cf282330024659800300024e7414a8c6905063f2a088cd9b04c2000412f8053011a00446cb80f71b3e0464088813f0b72102a09fc49d1ae6363c09f86370002050c16380190a9218ca0a1cd8f1ae6362c142840b237a172c14f89a8827f03bc00084d30eb61d64398870b1c66038400c8d8a8223363c0888d9a8233363c6cd84c10223368431c864b071903de281850d09a23672008c01107b603dc029844f082216e48f040f79b3600441ed844d0dc6366407b8bf501d20024659803b000604447348db30ead04460088d9b07b611343718d9901ee3dc46d091e108524f5c06a800108160f7c8de85b50b7903de246840d00b231a2070c0091966000c0f081d703ba33cc6a68d3303564f6a008c0111b2a366c07b80e117ea11640c2852f0b7e090a070c00301c103de0088d951b36000c6a680f700121164371811119e63e540be8038822336546cd8d99091600246598003037e3084087ce6718d103de5fa80e181b6013c6cc40db84823d6c161404f88ae1b8a008c009196636546cd80011b3a00446798109009e35342b081bf1d9a06c40d58c691a6607742d6404f802233cc6ce8505042900460048cb31b2a367427a80030022074c0278e6f02f21e04044404f9b2a366c0018bf504820384369873905864b446cc40118ac235346ca8d9b1b3a11040048cb309ea00440c7804f08b6254a027c1e1001232cc00081b1035631a401fc5ad1a6500460048cb30006491c43681ab1a65002600080db01ee36540b08d97007e33cc08980091b3604440ba8bf500220834634849f0936025c02a8ee526b2367c6cc8e65027e0f8c11684fa801305846cb84b10012083c214400982c2002201fc0f71b2a036c6ce80030002013c08a8d33021e04645fa803f0286366c0d686cf0e1614146cf85571efe35340ab8c68828704645fa804f02c2365c07b8d95041a12842878da08233013c0068119011605846cb80db001a05fc2b084bd1e590466027803102c21be46cb410f8232045c01881611b2e03dc6ca80db1b3a10cc2208182809f03dc6ca80db1b3a043c222804e821f08446998143021e013e5fa804f00fe0512087cd4d01ee365406d8d9d000600040e386cf0e16055c0874143828608562a88d9e842308446cf814381b6050a108c1dd270d071e01f937a82c300047bf8c6901b6367404380db1b3a03dc6ca817517ea140c6cf92b3038d03de06d8d9d0422365c10a81611b324ba407b4215886601fc446421187b6113493f416181b636740b08bf502ea021a0b0c4a300021c9463480db1b3a000c76086d30a061ce46cf81610a9e366a107c07f255d0586074820f02c21332008c00301b636742238ec10da61ce4367870b0d961b5c06e84cd093e128424d8d9f1b423664840809d0c5234cc6c7815700223532107c0011efd060e6cd84b117bd036e108820f01b63c0c6ca40db842a083c108818317ea083424d80da842b15646cd421183062fd46cb820f0ab2366c484849d041a3654074800300021c9493f8c6907ba3b046cc86d3091a4dca107c52b00190836001811104823d6c3b44183830600320aac0dd00063b040aa86cf1b3e1c2c41141f5889a1b8a0edcda1055e363a0e3cd330006111476086cf0e16055c0b98d4c838b3b0406e829a83770a9c06c41ad97ea000c03d419d898203620b6c44d1b2905862468c6882ab03b40018ec10d961b5c7c2823a828714146ce4121800222dc1568da11b8a364a088c0010922043e7bf8c68820711b45fa40fb8652415207bc5031b3d03c6282874b1b3d038600182410da61ce416180db8dc6366205fc24109160f447fd86ca815b367c055cd970a063672043c50719e5006e2338d9c8013)) (q (ReplayFast.packedGroup 6 0x123c1bb810b1a6501460048cb3008236540248d9f03c6000401f84b31c7e362c0f380331b320ad40288d710132025c6998b0518d21dac247891680a300cc6cc8d8b0bb200246598d8f04be35cc1048f09021d01066cf803f00822fd422f81e3000212cc71f8d8b0066097c1308d731b1e01446d08643059a1aac3188f4f1cd9014607580331b3200049c98148808300fc0088d9d008210fc011404181ca0024659803b1b3e078c000803f096638fc6c580111b3a4dec36586d71d2a31a40d880a70e92262c12e8d8e807f00446ce8d9f006636640048cb3000600046cd804f18d2025c6e28da1007e2fd401d80db088e4dec9aa8d950d9218e402c8f0d1b1e02c47de8f010506362c6b98209246d00fe0278c69002236746cd80ed1b3e00cc6cc8009196600d401f8d9700823654245805d00a10106232804080a3122c958404184c2079c0048011009e31a46f281891b3e366c0768035007e365c0348001012e37146d081e30066366404a8d8f055e18e415881bd219234ca01fc001012e37146d081e30066366425e804101b238fc15382bf1b16363c6da86390eb60e943938d950c120f6c2278f3e806b36742198441087636546708d968023367c0198d99012a002465980030022365c03484a3007e00d42e18d9b009e2424076843518d211446ca8de504c2097c0be8d8f1ae633cc08481191b26354c6d082af0c721bdc33e841d0d46182a020c0330002354c0f18e3f0f3500d66cf8553000600246598d9f00a22fd401d80e500ee1b247cd8ee31e0e01040198d990022365c2518069012a013c6348059006a33cc08481bf029a1d0402f81dd03c634cc6c9837f0e3100d66cf8041009e31a402c80970022365c0198d9909460f4c0018009196601445fa803b01ca01dc3648743084219e478380690a2602540f0805f037a03cc0e08d331b26046c767834507c200d410284e90d6d017e04b80331b32128c034809500021d04153812101b2363c2608da101263ef46c54051808200fc2a98110809f002465981b1002501066ca80331b3200446cb84a3001232cc00185531b3603b424580db099a2fd43aa86d72036043a01fc4611b2a00cc6cc80030aa6366c06d81028023154c0084033807e31a40198d4d001232cc0d8805f002500fe0198d4d001232cc001800100be366c076804f01aa12e46cf8041038607c40d5803e809f000495640418176365402080030e123c1c1208bf5009e4ddc6cb404f800602ec6ca87091e0e09045fa8d9f006635340208009027e03dc2868039807233ca019c0410abe01046cd8033009e365a019c003017636540198bf504823c1c074806300a231a402080ad19e63b5c04381d3003a34cc04880dd039202a206ec49d013a000437282a701b212ec6d08093055e362c7de8d8e815b02b40204079801232cc083810900f100ce0288c690082000402681850065014600480411966014469981af0abe004a028c041010e33cc2aa8d9f01ba038c028410184c2363a071d37100810376020808719e615546cf81cd001232cc032808f0176365402480011b36038c286849f1b2e12dc3718c59086611641538ebd035902ee02080091966010c63482531b2e017c00981b1035e3534699808719e602b628680a98aaa367a043c11b1dad017e2ac80408087016402f4041808612e4955804118d2017e00080b280bb1cf43ab81f28087017c6cf40419b3a002465980410086353406f81b100be004c6cf805d1a6639446ca84f52566451c679405d8086353402f8d9f001232cc0d880131b3a05140f0805d0dde05d202ec70902c1010e6ce8009196601745fa80dd008634cc0d786ed02ae004a021c4710086367c6ce8e571b2e4acc043405d9cae365c6ce80a9010e00040e9817900b902a62358d971b3a00246598013035e34cc04381d12191017e23880439b3a36642818e571b2d00960048cb303a607640128d4c805f12c42818d96804711246cb40138086363c0178bf50026008c02f80030b1e02a43b28283050e193a054cce31211010e12e8022805f097c011c02f1ae600246598023021634cc04c810919e6004c6cd80e30082000c0008261206e363c0bc828b1f32353436e834f273a1cc405d81c31b260b6c6cf8dc5020100be0178bf5000618b2017c21517ea00246598023021233cc0858d3303b2041c0098d9b01c6010404f80030002262c74c80750d961b5c7c28d99045a12dc25c8d971b3e083c2818d4d1dae3672011c0130086366c0048cb30082027c04780030002008c6ce802f07ba02a40568bf500c63b043b286c90d960a0c7658137026a13c418e813d1b2e05546b9821513160c7c110821b057a1adc17d83d50332102c20985c10ba6007c924825712fe2a6c32c4199a37a172c2e68fa311a505562c78f8e827b004c0fa802e815b004c029802f07ba119420640a988764e546cb402f804636740098d9b01c6002465980410006366424680a90dbe1ce40178bf5015a10ec6cb8e6904c232fc6c781018c723682056c009196601046cd8d99091a038c05486df0e72126c266402f888e0712011cd9b01c6002465980410006008c5fa802f1b323dd47c2402f80462fd40098d9b01c6002404f800304a6365c484833d0eca1b241418f9b015a35342aa8d9f0a1a33cc0bd8ed7248e00bc3e08d33039206641a88211229d) (q (ReplayFast.packedGroup 6 0x1cec7c180228003006400d84290042003c6ca80331b32000424780b318d100960198d99001e36540098bf50006036a00dc00f1b2a004c5fa80190066366400184b101b6366a007c01317ea00641ed84490852366c24c800f1b3a111c012400f80320f6c2148f7123c2002c6a680790036003c0bd8cf900ae39da00dc019097a367c0098bf50892366c0748da10932164c0048cb3007600cc6cc8095000633cc0e680290036363c1578f4c805307340098bf501d2368403180331b3202540048cb30006362c3cd8093056a3c1c3e88f41245a1c9c3a6860d0c121504264847e8037006425e8d9f19e607340098bf501d2368406a80d700c6002c6a680331b3202540048cb30006006c3648f071dc63e6c9be83411b260cd41e08c03075216bc699401b80262fd40748009196600ec00180748027004c6ce80190036113c1ed800b1a9a0004029808d02f203c4679401b8032116c0048cb31b2a00cc6cc801b1b36122c0098d9d09ea110458a4013803600640058d4d001232cc22c81851dee379400e8c69002606bc011d0831a65006e0058d4d0abe006422a84b10016353400d8cf303a605e479e401b9b3a002c6a68505002100666cb801b1b3a140c6cf800b1a9a00640198d990946155c6cd843b004a2fd40bc8022804b002c6a680331b3200246598003007603a406d80771b2a1b4c39c84cd091a308c6344023801236740058d4d03a632cc001800104060564923910b1d3a3a7c69992790a2e47b40ca851e8037002c6a6801903a600240008ed702f600a408f811d0112049200cccf31b2e002c6a6850d1b3e141c2aa8d9c8023155c6cf400b8016013c63480430016013c6348d9b0066366400180db00f9002e2ac80331b3202540088d95001612940e180191b3a01045fa801b1b3a002465980331b32002c0088d95004634cc04a84a5038600640208bf5006a07642818ecf1b2e12c477f842f07ca323c7784023821606ac29893d91dea0d5200cc0111b2a002c0198d99001232cc00082a700322fd400d80231b2e12c477f842f005a03642ac8d9d006a16fc27a81d91a6614c48f88b868047002c0048503027e143407b80391b39006e22a846901550066005801908a6365c281801a803301cc008803300321e84258842f0b4216946d086f327a20aec15a8d9320e6362a00cc01100e60a9c0048cb31b2a002c0f380010032365c2588eff005a0364012818700fe16c200cc00301720a9c0198d99094a0004303850d0b2633cc0118d8f004a006425a8647010615fc01340199b4217fc00c838c804b00cc6cc81d9256e0092011c001055a0aa41578d931b16368404d83868033192432181da8023002c00c801100462fd401f8d330132076401780491b3900be03180331b32002c25281c3012a000c000802f03760c52024c02317ea03940048cb300224e9c367870b030500fe5fa8009196600cc6cc82710015008e0058e5302fa36742818022803333cc28680228023002465981b11d2a31a2005c0331b32367c00584a30936365c6cd8011256a3652008cd9f002200cc6cc800b0946365c24d8d9b094e36843108d9d001232cc01f8bf500764dec36587110d923c3400084f507a2100c247847508e631a40cd80971a66077400c8f151b16363c7778d391ae500fe0198d990016128c6cb849b1b36129c6d08455271d00d60048cb31b3a13d40f380331b32000c67981890212379402e8c68801700446cf800b007e00d46cd403f80a236840088d9d001618645fa8059086600fc6c981c11b3e079c0198d99012a002400080491b2a394c0c481e119c200646cb8d8b225601a4374873104be09846b990571b1d01260288da1002236740058433086e4e3c6cb400b80a2368401f8d93038200446ce8d9f0066366404a8009196600040058bf5007603949bd80870d9e44ac38580e10031002e01f8d9300b2002c02682ad0201002e0088d9d1b3e00cc6cc800919660194005806919e6365c0538d9b00be365427a848b0091029e0348d971b3a002465992b508aa365427a880e809b367c0288da1098200fc6c981c10066366404a8009196600047a086e90e821b5c3988705014e31a404b804d015206ac0588d330506077406c82c117d2363a054c1c10066366404a87410e0a000c0a18100814f07040048cb3000606c402786fd028607bc1418d8f076a3c9a043c063014d01460438c69009e002465981b101be01446ca803f1b260aec0e08d9f0066366404a8003256a365c0348ed2814f3af49bd408780a2010e0218d9480bf113c6704051807e364c15d81c1002236740198d99012a0024659800309ea01045fa8051001601740874049806636641e880091966012400184030e7e1bc409b81ab219634ca02ec48f06ed01460088d9d00a211046cd854f1b3d01460198d99012a00446ce803f1b26070415d804117ea014402cc0eb020101460198d99012a070415d804117ea0f440048cb309ea0124372873d0806123c087404180c611140728ebd038d00fe0088d9d1b3e079c0198d99001232cc00081e3007e12cc71f8d8b0082365402484f507a201445fa818f00c6111407281c70d963c1c3888403091e31a404b8dc51b42024c0de81bf1a6633cc0d4811b0736064a028c009196600446ce80411b2a13d46cf80331b32000c00080511b42354c6e28c690132) (ReplayFast.packedGroup 6 0x8649c283ef0b8e242c19585cd11a503a603f80e8821716e447f41079fba13b484a41038b8e242a07dc5b90a490256147918f0bbd0246504892b014a264a047d1bd00fe024404780fb012a1ea43eb8d21106103ee0838091011e1e7408887cc812b01fc048808f012a03ec0da810303d61dfa07dcd690f49025604a928101f502560488095021e042c426410f81f6172c08b883f104e043c41841178122025429d41119a42200a087c095011e41a2085cc611079041e07d80030a5207ec083810b1ad21f5a085c0030a5a41946b48782820f03ec001852d0a5207ec048808f0fa61dfc8a287a4820702440478d21036e04bc0044101871e468a07dc84909ce024404a8538819b46f40d340059aba0bdc00240cb8a4e1a3a04ec5fb01f5026e04d809d0196033469340f780f627fa079c37316b503c629089e481d33c44004405780ae1aba071cdc91bb60edc6ad40c983ae067204cc9f920ca2ca200cc867003224cc098891a8007173c03f80f10006398474e809913ba038c2fd85d313961f8c4e640998006026407480088133000c071809922ae398474e85d301e6032450040f381e2038c2fd86990cd203ea064c15d02960322078c07f01d2000c071809922ae3a744ec800902960304064c41d0a3a032468d8ca519b9000e07480028183174c1c640038006173c2e985cb01820c7404c80f1028233141c6851d11d903c618e8099243903062e780c100060c74071809922ae174c2e591e100c6107496e80f126ae3372078c515171d03062c080758ba6102a001c0e31cc23a7407980c100062a1c03a85d314b901d68428a66800703cc7308e9d018218dc07191570b02172403a841d0006145453a40039bea3ecc55d80031c1503062e58e9d1cc2026407180f30ba603042b280f701e224c45288657080e4282060c0c100f503ee3d886a08183030453540f781c617ec34c8669027103ce04c8c8c81e3026419140058aba001432540e38b96038c04c91571d3a03c46468a6c81e3038c04c91571d3a03cc0788937063a0c9c8d586c71db621ca079c0e30132455c74e8c4481e340748788a63235626bc76d88dc81c701fc8ab8a0f00fe3a748ab8e61145a038c074c1ff1d3a13bc1e540e393aa00247ed85411435026604c812701c5026604c86990cbe049c1969157124903966fb85051a0502662e585d30d32197c093832d01c616c43d180990f95038e0ff932f1f4503864e981331269037e130830681bb288430d88f681b701fc00840bf8582091a05dc5c10a4902e615482091f3902c605880a7116202ac85285cb116502c62e980aba37a22d2054c8a5106601da01ac55b0069029e05480a7071902a64d980ab0162227c054802b119d02c619a80ab0b7e2334058887d0b960ba41cb8062816302ac2df88cd03f60024056d2970b96018a055c8b901561ecc46a85bf185a2332055c0ab10fa01fc00487b300f608847008d0e81571ecc44f88b900fe235405588af06ea162c00440ab8152233c2bb837110fd02a64d985cb1366009c46a80a90b7e173c4668671071902a601388d50cea009c46a80631172029c1c69199113e17e435091b306e20dd41328e3d115d029e2e789b281331e8c21983fb07fa0f9c4af812d140501de1bc913f07760b5c03b40938a823fe2044c1c10285021e08b80fa8023004451a407d8fc2121a03dc06300ea01ec2e585b906a62d6c5a98525164236c459d407b8b9601ec2e391bd16b6022412b8add071a01f404980871351024e2b882c4811316e41b9408784ae454c56e407d96b60e34a0789a90b720dcc8a9407b8b9646f4556895b00f30c04890407580c629742e583ad14b5018e83a85cf00c62b540fd89f700ea294c8de8b450b3a2a9c180832300c62b540fd89f700ea294c8de8b45164e04c494488ca80eb018c56a81fb13ee0bfc4aa8fdd164d018e0318b4714a60de41c6881707720eec16b807f185a01dc4fb406380fe27dc5a38063154e29244aa406380ea0dc45a3838d2132018c59f407785fe435c7f78d2f067212b40e18be480c746f40314075a37a2d1494486830695018e2df8b4480bf0e3c199405d8fe60fec2b1832a80b319fc1864057873e0c448b786eb22b5014e11082d505260c9c0d8902880a341f499f404f870618f2026c7df146900b601689968017002c44b85d3110e2264444804f112a13248b2804c809f002c2e788968013002c0048896809b224400585bf112d0026004804d110e174c027404d8b262224448804d009f40cc44b404d9122172c842888e80171a340054049932626e41a390f4808b16c420e8924808708a4483404191ee2e1c2918b3a807f01fc4ff403b9126180451b40398726276a01ac55d0aa207f4325403391c64b8443b40058ab61544002402f82ee0112016c2e7150900a610081f9029e4f5c06c402582a2473a011d2792545006e2a38f96803304bc09689ce802708cc28040119a3e284a007c19122a9002e8de8896801316fc448400395262a2c2fb8a8e8003000400c816d001232cc0058d9d09ea000c0098bf50066366400c8001007610cc05f84531b35002e0008457003100060058d4d004a366c00780010021003e0128d9b001e36540098bf500163534222820c80030024659801317ea00ec001807b006636640008019003610a4018800f1b2a0f440058d4d0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x42fc8de869b00d901f68de867f00b201f45eb8bcb0a7e211203ec67f237a016402785d1004e069c74440598b8e19fc342852500b22f5c2b5867f0b8e01fc00886850a4a48bc34381291521016633f804f0d0e01fc02c88a711260bfc7ee898680b319fc91786850a4a1a1c334807d00b215ac818407d8bee01fc5108d23141101b626a805994fa465c532404f8cfe1a1403e85c7222a14945d18059173e01b4027405980fa19fc88a807f142a1a14292868714e602cc4dc85c717462e1c917896d01e20164064810d157903c603f8a151a5e08642e6814f165d032600e9172816746f433f807f142a01f43438a7305fe171c5d1922f0d0a149432d909307de2d9c2e68b2f1a2a0cac5cf407d80fe19fc34386850cd24454292922f142a29cc85f8b90809f173459740298aca15ac5e3401d83fe0e3c8ba8201003a45ac35783a10191007601491bd004a0e3c100801f24d601fc32f8e81270e068c00e80310166121c93c802300fa013c848822508262f84504906516cd01f68de8fdf137d00a62ad8002804b009430e8d570051009603e81ff02ae01fc00285d5086646f400f81e70d3607e4100802b008e33e4078838f26164d24012895881e346f403f81a501e224ac832896c81e305844ed80f11c3105860968ea9192629020abc67f2082000c100802b0b0e15543b7885318b90556562822113c901f60ff82010b9646f400f802b02aa07e411a92a902ae35ac1f8858f07ba098c1e0807c82af4aa40158cf90ae201fca079167270a08ac985829d1f5e1c0406b86b30906155486f8be682ab15c481b859080bb1fac02e8c6518e1054617082ef0a923172097c009123e04bc501414fa70a0fbc16a92031d122d9a0a4d20f064d05160ea91de824b435c7f784ad06f20bfc1dc83bb1a5e0ce407581c30249050e0c88dd08243048402c85bf15d904fe077849f023d0166090813f00b204868de8af280b3048457a807f13d2050c2c981450292016494b899c829301fc4f48a9906022ba47ea4121875a2bcc0a48120829b19cc2fd85651c020c6c2cc41498286053c578414582862bc40a68ad302922bb40a28af5029f17ec3f18ae0828b252c0a28af3148a01fc4f49281192622ea0a4c5bf029105362e9814995e605167f08a448287173c57985bb20662bb209fc5cb15d504862e98ad28113070415680890e160482091cb830bf22e12076c0ed0279023e091902e80ef023c03b413d811e3b4a09cc08f075504de0478ed8826b023c75f4125811e2f9200bc08f002d048e04786ba8243023c373411f811e1ba208ec08f0d81046604786bc822f3fc40c3801e82230ee456e410f8a8e169a086c19502460d72082d31d0a49040e05d8af7018b018433f91d501760314074c5cb11e50316023843300c219fc8ea80bb0b9621042df82df175208e453b80c18fca450a05dc0bb008e2d7484291d28177429402340b7a5020182023c047237a02dc0608bb8816f01848de84170b8a085c59d40aba0ce1bac2d5830e808f46f403080ab1676031405b8047017603a456040f582662e1a05dc5cd175e1db42928b6b27c62e1a023c0610156031405b80bb176e011c5d78b8720a62daa05dc0ab176e2cec07a8265017503d60558b3b04322edc2e085250bee440c31e4047811e2edc42382830b0216e4292917b04ca03a456087c322b229f417f8d2f191a34540238209044e04341eb871281d325dc063d077170d02ee8bd80ba818b018405b80ab018a46f459d40c58b9a03145d785c120662ea2062d1bd137a088470080ba816f02ac03f8a210cde01fc0558691144102c646c906516b902ae2e987b280c302ac0308bba815702ac59e85c120662ed2055c061177602ac34a4061971201842e58bb0815702ac5d8851b22d102ae5c4806180fe01842e980ab00fe288a055cb3d07fa43cc4bc4061971225e4511813321822eea02ec7eb26be0a246bb404fa2ea0682021c989130e17e44c6403387de42d200fc04f00fe0184021805d110200cc93c81410c3e008c06280c7016e03d4242801f198232c413d82851975017643b805d118201fc00488ef24f239f40558495214622a2030c06100fe49e2030c21900fe0c9c004404f90ee013c058807f001241dc477404f80ba2304030804f11fe01fc02f80330f0e008a030c04f11fe01744608257115201fc004890d11ee23bc93c8324809f013c454887700fe002485188ee809f013c486805d118201fc00493070a4a4a5c9868880809f0174460807f0f1e013c00388a8809f023c074890b0d36017403f80090f1601842ba8525020a3fe484c9165252e013a030c0610162161498f406180fe160402e88c10206086495d8060820701fc697800881d3171c2dd85250ba2238c47f9085014d017602e88ff00fe002443b88e321e223ba02ec10301d223fc31b805d120e23dc47180431d8e17d42d185f70a4a042e7f38c2e81f74bbc7258ddc81d3017448380430f8603ea02ec05d0a4a238c07489fb11fd03a6471810f121603a405580130b9a22049a880a680bb042c087890b11c6170402e80a6821f16ec29280e90156238c087801311fe4214088410f8b8e220403f8009252e23fa074c0e9021d04462e888d281d301fc00480e91e22018410c93190b1622a41ba824b121a50a472b93f8821f238c074890311fd03a6471857101d2) (ReplayFast.packedGroup 6 0x25dc09681eb24622b046498a7d2762003c629404180e601fc04e815d016201fc4428073086601f402090c5170d02c6039897700fb19bc065407380e601f428e8007086605742df824912e610746fa40ad8b7e001c57c88050b9e172c74e8afb02062bdc523910f01e101f60ae807f028201f409680730a3a3332039c073015a07ac4b285cb214a25c2056c0070b9e172c2df8afb02062bdc1f68af880e701f4058815d00fe05040038433193e3df42af807317c61b3477b9035027501ce21980731f6a38dc068407d80fe01f44904099800e27ac50f85cb0b7e286450d8c2d0175024e07981248017174c0134007800e46f4056400781324a2404980990006144c944881b004e173c062869b0b96002c2df802b0c5601fc0a080b119a2001c5d5812323d21eaa005c07f001623cc47291e910dd02c6096813112c902b60568edb01622b044bb807f01b902c6056809901624c3403040b1815a02641c58577176e01fc510897724be2ee4188836704ca17e407a8572815b02640568bb924be02b45dc8ac10162171c5d740b1937a01fc62d8a20815b02b403080991096426a056c9bd00fe288404c80ad175e00ac5db85b90a4a4d1c7388ac0815b08847008f110a4a469c56040a7815a2e1a04cc0a7237a02645c3809912ee02b68518a7c814f01fc04c809da37a288204cc0030a5a024c04c896514d2324c47240998ba6009c8c580030a5a02c4049c07f1242002403eceb1141501ee17c8c3480f3110401340778ba2009a036cad1159e17e45664067a55e4fc201fc03f0c0217dc5e64059977a33fc5df403f8be22f12013c07f007e009c001852d014e01642df8098804f01e40138067007e016456b8b2900da0dc41bc837514aa2aa494480a712ae07ac0a18fc880db016456b803f00da295494480a72762255a036c06700da016459480772356029a03bd1d5007d01b602c8b2900ce00fc3418a55191a04cc4ab4027807e01642e585bf004e2d3a033c05900f227e2031c3750b15016604e806300da19cc02c80c10b2600fc2e78c9906764342031c0590182164c03b838d0676018c13291c900ce01b402c8a57185a2b62031c09d018201642c9833b071a00fc2e580631c02441431e406780da016403b838d00fa019c56c920515560c4406080590b260cec03686730d420dc406080590b260cec01f8683066a01b4339807b047a0d22033c07d018201642c9807706760e3419a806d0ce615ac2ee869f0d420acc0e7807b0ef2317c8b2863d00ce40fc764813e80fb030402c859300ee0cec03f806d0ce6224c73883430d4101b6060806d00fe2802036c0c100da29744ae82ff015901b6060833500fe280403d80c100b22d5404e803f0b9e1e7c1c64059813a030402c807d15be024c0598311085601b4405806281670164060807f14022abc180807f14022574056cfdd1661024e02c80c114ba0164060807f14020bfc33d806d00c61f2c7088c8d09e62cc203ec05901822574036806300b2030421881fb140243c4598405980fa016403b838d0bf619cc04e807f13ce30b435089cb06e215dc1a1407d80ee01f41c685fb0ce602741418e0122ca1a8434f821d039e1de431e8067056e03c409f80571d9208fa02cc07d007e000c2898077071a01640498b17162a4a1c4a8409381264f8c592409d80da018c06080ad013a4a5c4d5409d80c6039c3df80ad013a00fc07985cf071a02cc2fd863d2132284416b814d06fa3b2408f40f38ce615948188d790a123fba073c063252e02b604e807f018228044c7803f0b9e1c6c1c6409d818200fc07381fb015a280433985cf013a0e32056c03f00da018c2e7838d015a1efc06089ab01e317ec33986a10c761a7c0e787790c7a0adc09a40ad815a00fa073c99b00da018c03f929713cd03063d9803e816715942fd86730b2e12a47fc407d80da018a03cc5bf007d01de2e7803e80db172c01f4059807e000c28981fb13e643b44fa404f8dc630942ba8a26807f46f401f804f12b5015e616807680a3139c086404f80f2013c1c68aad00b2009c0368a5b00ae26a48ad839f0d0e45642a58b5300a2099459781330ae501462fa85f70d6a14942b7805080b32ab402b89a9009e0e345ad80590bea17e428c80f280b32ab402b89a900b22b7403e8b53020e2cba03ec04f00b22b74556807d00c62d6c02b806d14b60c441c6882123663b1c132836706e2044435286a107760b5c252865103d23f1410e832080fb01b418e858101ed015e0368a5b063a013c02c8add071a0a0c02980f7073e1384343805680db0bfc890405983f627fc4ad8b2f026639f46468aad04ae296a027cb2f0b8e01fc3bb404da37a2e4494085bf0b9e2e3c5c591bd172200a42e98027009a3a74073841d16be13246f9863b0aa6466a026ca6b004e239c5c5802901ce0302014d11500fe19fc0148a09009e0134512918b0b9a27fa026c02900fe19fc50486850a4a4f8c0274029a22a0134014806d270a0fbc2e6867f245e013c41c805880db01342e6867f0432013c84a805992c6462c4ad404d8cfe1a14292804f0d0e013454293e314c90136027867f245e1a14292866905fe01349f18fdd12fd013685f8b7280531a1c8de80590cfe48bc342852500fe19a403e8637005228945108893009a0d5c5044029a37a1494014806d20622a12036d1bd0a4a)) (q (ReplayFast.packedGroup 6 0x1c0c3847903c602748c686ac813b0064003818708f2171c875801680df1844014809d00de054c05d40d3836208840dd40cd86e20c441b683b9032204340ed81b6806b0bb4066803501a60a8414f8e67044a0c4418c808702b6045a112c36d2732432c08b40d385da033406985c7002e099413a835f030e3d6411240cd85da171c00b83bd04ca09d411384d9019a21140c34227830e005c112c64b0bea46ca01ac2ed00690806178822504020f2a112c2f1044a192c2fa85c7002e358413291b30902061a112c2f109ba358426b912f0fe24002109d03b030d07d616a81afa406009a0cdc5bb0419061e03f81870336224c0fa90c5042617340d790f1002d03ae2dc8016813319d41dc83bb0d46419435080eb05a6070c04c421b8b8e46d400b42178b720832062d1bd0189005e8de8016801746f4005406da37a01b2056d1bd015905568de8154812346f40484117a37a045a01cd1bd0071010e8de8042803f46f400f402da37a00b201dd1bd0075008e8de8022809346f40244215a37a0d1a108d1bd0725083e8de8588841b46f42924205a37a09da0fed1bd244d07ee8de924a83f346f42d441f5a37a17ba0f9d1bd213907c68de933483df46f429f41e3a37a48ba0f0d1bd04a907768de8ee083b746f448741d9a37a1f6a0ebd1bd0fd9074e8de87b4839f46f43dc41c9a37a1f1a0e3d1bd10c107168de8a9e837f46f45b341bda37a29920ddd1bd136106c68de8a08835f46f45bc41ada37a2b9a0d5d1bd16f506a68de882a834f46f44b141a1a37a26220ced1bd1231066e8de8986833346f44f84197a37a27920c9d1bd13b5063e8de8a14830f46f45cf4185a37a29320c1d1bd14e505f68de89b882f746f44e34177a37a267a0bad1bd139105b68de87c882c346f45894157a37a2f6a0a7d1bd16f905368de8ad0828746f454a413fa37a2e9a09dd1bd156904d68de8998825f46f45674129a37a2902092d1bd1579048e8de87f6823f46f451b4111a37a265a087d1bd152104368de894e820b46f44a34103a37a263207bd1bd132503d68de892a81e746f449e40eda37a25b2074d1bd106d00f6343839f21ee433c624831106d2171c83e803d034502ae1cf870309c20c4434380ab06d101668de8a8d152217e454a4047a37a28dc0238010807f00fc02c408b811614ac7d1408981d60222073c667282248d49d140df8a8a03b206ecef10849034608c8722818f0fe401340c5868e108c913813304ce17ba05fc515004d005e4bf80bf172204cc062801709ce001a00bc007002e2f3c2a080c70cea14cc34f86a308e217d41b88e970322401c1b440cba1c6001a063c017000e2f1c340824c802f25fc00b807f144a2e4487985d1034d005e03f8a2501962c0c00380d1158a2e44272813316e621445e58fdd21e6323417e8305060610041fa8a85002e43e41cf87030ea214f42fa8e4d04a2031c7958843233a270206cc4772319032e06c897f00fe28945c88133138203740658ac481bb206406e40d992fe3b6c06c40dd92fe036603f801f144a04b406c807f144a095c06240d9825a44b2068c07f144a41dc5c840cb96e6029420d8006818f09b45c840c59cfa2b12060c38f003a41aa05fc07f144902ce8de8ba280bb16fc21640199cc215342e58e610a5a030488b80bf0a52009c059807f271e16fc2e7814108160c1c6f2826104be04ec00c88650e42017200cc141027631cc00c812e8183445c7308529271e02fc01385cb018a096406040c5818a198c2708e610a5214b433f834d262a09f496e80c6818b398429480b100fe19fc730852d0a5202fc88b80c5018f3984294852d017e009c33f86b1222e4e3c1838de5016643e403f813b04be0984063805d10c9031e37a857b1e71031601390df24163dc492a92d3060d02fe2ac8e60816702cc73040b7946211bc01340b3816e097c2ac8529016614a401380bf0183102c18340bf846602de05b82eb1cc202dc294854d222e156433f86b1017e12fc2e580c0817f01fc6948027017e19fc06c822f07460bcc2e5840b01bd03061308529081601ca05bc0b7054902ee2a4810e816f398429480270a9a445c2ac8e670b96102c18385a1047102ce2df823880331e8c00c910f10c902c62e5840a815b00b47008a84814f0c44873409d8c221ab204cc4ad027901f61f6802680e70c1c01340478bf2224a020c1970e2d002e2fa85fb0209001e8de800b12ee01cc0538041237a002c5dc884712ee01cc00380470d362dac524933b170e04cc8798fdd212a43c498183ef07f2012c1fa86550ca208645d78027023a4e142db8f49176e3b8497794051bba0acc8ce8f3680c313240134047a37a002c4bb8073008e031c5604047808246f4005804717722dac2648061000e4c24187854b1c8626f2005c00b251201f42e58a770ba616fc0138a79210a298203ec07300820bfc03e89751fba2e1203ec00700fa015c039407d816e002a039c07f001646f4510928913a20264020d1bd00fe173c51085d1004e46f42e780410b8e2ebc4bb807f170e04cc1fe8515199a019c6f64041a37a002c2e785c7175e14ac5c390a5004d001e003807f13d6002c8de8afd0a5a02b2005c00b237a007c074800b11ca46f400f886f00fe002487985d3001f0ff4013400b8082011c1d6800f0082002a007c07f14420104023800715fa) (ReplayFast.packedGroup 6 0x24463e86a3008e19dc0a540c5800601d41e283710a7a00ec07580c5202605d40a78103014a15e2075c5511bfd03162a38eb2810739f409a813b1866041203ac075000601fc01d808280eb170403a4083828214bc65c8ccc80df01bc191407580ea000c17a82e9003e01fc05a80c50106008c832820481070ba417a80b50105031603f803b039e03d484d808b991a03ca041c2e9000601fc048802280eb022c001820d05ca0bdc03f803b00ea00ac2b8823d0c2a05041f880010b9a09843208be3198e09542ca8ccb0106334203ac2f700060774315820d00ea031410682f7007639f4075812f1ff20532075c20d05ee00ec12b8c8d021e3fe40a140c58a7a0bdc167807f000600ec31e81571d6a050434e407585ee0b3c001807f00e9022e00182e905ee0b3c03f820d00ea005c045929702e9022e00b9297232605ea03ac11f23260042034c22f07d1000e2e580030ba616fc03f803b076a050403a8cc50116332c2a9855f25e6333c6ff8c9f198e12a40e1806904ba2f8c789826104be096461a8cbd195609a4000408b804e0944663824317c500ee03f803b03fe0a042e7807f007607fc14080190b7e105443a87b100fe00ec0ff82810b7e249400c8879082a3ad201dc03b0b7e0064137807f10f224943398d5d078e1054868403b824e00ec099808b017e001c0d380c7201500ee03f8281007645cc0ec80f5032e426c01c80c5036a0dc400e40c58252001c2a38d2d12b2117201dc12700fe0a0476d8271035e03ac0cb8273030e027406285c7002e46cc03f803b033509ce03f802b00720e0433b91bb003903ae03f812704e206bc099810500fe0a0476d821504e6061c06293dd041a316c075427380fe0a0476d8215011600ac01c838125fe19dc13286a10bea4aa400b800f201109c608f8133020506be03f82811fda0b3c2a183712652083c12b8039024e022c33b86a30a7a007409981af034d049e03f812705ee083c167808b035e06fa093c07f1fda0a02045c07f024e174c0458280825303540618549025109be29680028417004403081b083e3063c8878182834b06ac2fc814e82bf341c0af8d5e829700ac0c94071831e009404881b102a2066407b80f51d6200240dc81ff029601c41c480c68297130c82c87c5018e13d42958c6282533e5c0da401d841607c40a88199004a03d404890590252001c00e81ff036a0e641c78197034a312a00ec7fd032606c40a5826f003a065a094c025041602440d881290022130c08f8497213209dc1064129898603dc07a85c709b2005c0d881290f89082e0f8815103320094105409d808e0272105c0910362063c03880c704e207fc9e5802280e3082c0ff80708417008c14081410f7a4f2c65141f183ce082c2e3801704e615840038513031e07c480542738416171c00b8025012206c426184d90252125a105c025036205440cc820b023e079c07b80f50022426410682730f8a09de0d8818f03e2031c2db801684e7130c03082718ac20e242898007031e0a0464b414b803e1ff40c980f701ea0294137819721f60e3c3ca924120e2052c621426f800e08ce69680f484171ff40c9800701ea06d41c78d2d032d054601280f702a200447cf802501ee054400882d501220a3c1328371036a047c1ba8379032e38f40c941b580521ac20a8c025012203d401e811f02a206d41dd819106e20dd41bc8233032d054601285c7002e02440d880f503ce07ac00491330252063c24b84c300e315844f08006804b00940cc822d01ea042c0cb828300e205442eb800700d60654106927503261a1c87b86ad06e217d41ac835b04161954328859882a303d408581970a7a505c003407181ea06c44498007021642f40cb4025800e08b40d8810b032e03d40ca818f00524624449807103b208b416581930216065c012802902a2204c1e442678b820832013c435004d098e21d802684bb10e40134255887a009a129c43f004d09462218026849b1114013424b87e6009a123c437004d091622380268483107401340ab8a9602aa11fc03d212d05161e08144847b15c48b3400580fe0012026c04d172508be2c083e6821708f400b81b1045e061c116803d0022001c085820d0bee0d5a085c1b1045e061c0038479047a005c875822d045e061c0d8810b000d08f610b81b1045a00f4008822f030e08ee2fb8d23000d08be116876d0026083400b81f10f9508b611d8011045a17d411e822f006a4a2a11ec1970476004408f820103320dd4065422d847a061c11f823b002208040cc822d023d08fe33a811e847b08ec00882010332047c2eb822f032e0dd47c4423b8476001c08f823d030e08d42fd820d0de611c485d423d823e0e54003422d845a1a8211dc5f5046b001c831811e83fb39c410b409d83fa061c04e82348473085c00b409d830e07f42dc809c846b175c02391c9041908ce7e48192845f061c2e380170ace08bc13280071fae06c2117c03d002e159c08f803506ce0bf418881930cee196400384e5031d040630e8100845b0dc41ba90d7032e15dc0c9422b8b9a005a114c71b0419089e03f811e844b018c08241e3804e0a4412290271479054e842802682530fec013409da366005a03bc3fd00ed01be18082ff025100f600c806f013a01fc0d881a7037e41dc851813b007a06f205dce010419027603780290032))) (q (q (ReplayFast.packedGroup 6 0x65c0038029024a139405680332272005a016c00700aa00d4016831106ce099403781910106005c02d8187050617840a781ad2366180c302807f021606a40d38127037e42d40d981b7064e012c0f481ed0e8d00b603f806f0322020c00b805b030e042c01c856702964224724802c80df01540418017006a41747e4810b06d20bf419180398072076c04980f080b7015401a827500b6030c1768d6080b74a2c8ba80a71b9501560378087062235b402a93b70136045402d80dc813701bc02a940b04ea021c8a093b704b60c4404d809f022e03fc198824f2521027e0378055276e021c1888d6d023608c406e405580de021c13a8577013e015474f80e7015e358416780cc81cf01bc0438055062235b406e811b1cce304408b40dd862235b413a914121d2026c2be8a6f0dd6037202ac3111ada09d48a0809b022a01542be8a6f0d12039a043d04d01d20ec403782751ac2021c07484db06e201bc13a807f052e042c33185ed0bea03cc3508167027d021e074806f04ea4edca05814523be44d40ef825b010e045a074c06f09f24a2c3c484bb255a029e13a836706320dac06181a280df01bc0c3807f014d01be0378083030e005c074879f041903a6037818700fe020c00b8567021603a409f80f121ea170400740e9862219d407d406f8106005c03f806f0215020e041808f80fe08b2041c083030e03a404781fd0205023e2e38083030e03a4083815706220cd40998fdd212a43cc99d93030caa194410c804b07de03ec9728161038e08340ee87c30b3228441e8808e82af06840ab909521e639c410c83ef25ca0832083c0e90106061c0fe813e81d3020c0c3831d0b8e029e074810681070c742e380a701d2042c0b4808321cd05a6083818682cf04cc0a541078166048409f9199030503a601280f302663234191810f030a03a40838186829732340a140f381e606820a3c32722c615ca079c10301e6015c086412ba70a005a093c1bf0266069a078c271027d03a632a82fd0ca20bfc07d8142818b09942b940bb9db6049a05acd071c0605a40b38c051cf6357a03ac12103f601d2020c1b1008208349f1818e808306c407b83b506a2001c0208fd9030d022e97f931f04ca002a03ac0c709ed01ae03f800700d603d40d88199004a054407b84e70a7a0b5429a8d371c9a19340c88197030e09941b5839d06d901ae003807500d6005a03ac2ff00ea022c7ee81a6811701d4697822100a244040c3407585fe001c03f80ed024203a40df80531a5e0c8c02882150432088c09581872632159c23c8fd7191209941fb91c3054501ae0358c8d0026061c03a81bf08f21f0c10b407585fe04cc27281a71a2a08342db8061018e124a035c02900fe02cc107807f002206840d590f31cfa0ffc063812f002e004c2db8323191a0bf40879171073e08fa028c0510026005c035806f83e602cc0f790f480d701ac0d381bf037641dc083813a80d701c4035806f017501c60ce90f102f901be10e82230432175c035820d0f964f8c50883f701da03a4003933b02321c8c13590d5024a109c199406ba7f201ac3b684710a7a001c037826d0249014603f8013002e06b400381db269e0482009c00700a2004c2738070802701fc2b8802905f204340ed81ad038a004c3c3941d02ed01c603880510052001c03a8033011602b608281330249022e2b880e7010743f428040338ae20c8c19382fd0432039c9c28033024901d6038805100fe15c401482f90f0e01d40d581a103e650740bd407580fe15c401482f900ea1ac41b88f9f033a05f409a90a321f2044203ac787000e14f42a7853308e235ac2fa9153037606740be81f9187643ca038c00700fe0094008819902a2139c07b80910a7a0b5414781470a65014603f800700a203d40cc815109ce185a028c00700a203b47888219270a0fbc80585cd017d0146028800680df09b429b819501d901b62dc822880b301fc0cc402d9f1a06f200dc01b1db601fc00b803b005a006c76d807f041a01b40ec80592136095c05a405980363b6c03f820d00da03dc01d801700b24f8c0f8406d8076005c00d8edb076a40740b681c900da426c078817480db006c76d803b191a02b202cc1bb203a06c2016c17b203a0042011c9c50035007605f8ea2803700ec0018075024e022c00e801b06e2008c1e481e70295008e01d82570786079c041401b8036007400180230116049c00f803b00da095c6498323064e050c328802d0b8e0164350406d803600740018023000a01b200dc01d0006006c03a803b26161ff403740238056022c09380030076008c261801d00e204440de83270f8a086478e802c80e3031400ec01b00ea000c03f8071211600720a5cc8d033606e2011c1270006007c03a801b0116052c9e581e7005601fc01d802300e232340cdc111014a06f20a5c02b00fe00ec2b0851307920dc400e8c93218a060a045c00300fe03d401d8129020a095c0454129807639f2093c00300ea049c094802b19320e2c1b8807f004a0804036c03b1cfa0c8c0a6806d0ca21a82094c00300ea049c03f8025040200ec6468323064e01bc08781430caa0bf4328821901f6084a093c07f004a00ec986930b00dd03ae89c822a818b00ec646401ba2fa006a05ac02b0139006e03a8003000a14f403f83c506e203140ec8dc5003601fc08f822d016a) (ReplayFast.packedGroup 6 0x7c506807d141d00a6473807d11d10096001800500fe4a240a085bf1d3a174c00c85cf02422e9450b88f1003f0014001801903d604b464f83851efa157c319842f199608dc130801e8007001413780028047174c002401f97c60954663401d8b96001200dc0010fb238342828d12802f038c1239218802716fc00240118b9e0012005cc071bda09746fa40058026002c002807f0022063c01d82570035001600b807f0022065c0028637013a047c005802b0116064a008c00b0176002c009801f04ae0c74005803b064e00440928135006a007200fc023063a002c012813f20ca007c4e28060804b008c00580250306324c00f854306e2032a012c00b0076006a011c00b0076006c076401186020044191401b80460072008c03b001500160058005016606ac03f8011003643cc0d040178176002e019800b01b6005c019800b03e639f4097801300a9005e019800b0166036c0f980410066002c0bd81a1226202ca005c00b005205dc012810d024200e48799131212a0fbc31180168053009418e800b03b600e40198e7d038a01542a5805a801700940098043001600b4014400b8086004c01e802500164254081400b8086009401e8039212a0c9c0e9819d026240a414682d51f3e0704132829306f6052400580a1027a13148ce4043802600f4012831d0432010c0238017044208540ba80491d4600742c1840704cd011e01c8025007a004c10c8043063a4e141f790f5009201b41384043802600940168043044a040a021c025002600b401c803d02663f7483b90f50cae04ec1f79139025500f60098043004a03b4019813f00aa05f4029803c8087009418e812500a2004c09f402580b201fc0a8853d004a03dc009811f1ff23fbc10681931f3e20b41b89109032d00e6009818700be00e403f819903b6010c73e81c48087076c0b08063008308ac00e40398066010402f8043009600e403f80468073089c01c83750d4a14f403f81508097061c0d3806b0bf2012a035d0770299012e099832700d60dd41bd81231fba43cc99d93030ae6195402585db07a21afc08e8edf1e923c3c3288d21033e1a7a035c6a10ca23f72021c05f0066015403f806b0206074c0ce804301ea467404c90650cea40a41be837b01be1a7a035c07f00be061c0198055008206940dd81b10266051a031c4e30ace19d432c82fd01f5018608f82c92305017e0c3813f0066078402f80550242454c0be40418066061c020813f0242078402f805502fa0b5433a807f031e467434f81470986018429e828123220efa02fc12500fe014609080ed1492063a020c033030e01042fc805100be048c082807f032e3f74056909521e64cec32b830300de15cc02583f5023218fc39180b880bf00cc020818722be017c0c38033008217e486b805106fa0dec03f823500660154031819109c601ac8ce84cb098a40a403781330262074c09e406f89fa0c8c32a940480d707240ce81f91a420c9c27e933b260615cc0518f0f07ea0342031c3710066015403181f90222031489e406386e20b5404a8265227a0dbc07982fd1fb9017e271807500fe076c075405180660104028810d20ee0162028c18706ea457a020c18702c2040c020814d18de05d483b808e8083058402a817505aa029432682650082050c8518f9f234a047a020c3111f3e0dc483f836f21fe047a01ec06d002d006e00d80c6807301fc0cb4033807201fc01e8051031e00cc0be802d00820492019c05100fe063c2e3801700664022028c03309c613dc2e880be807300e40e2807f0332048483b810c807300f403f8199006600b42e381772012005a019c03900660482020c03d00c604fa01cc033007201fc0be821b031d00e603f803d005a0094019813f024a292407640338b8e01dc00b40299e2202b4193401b87fe08aa009c013007a01fc0198011041e39f2009c013030e006c00b8029000e11e476385f5007100a603f81b1005200ca00dc03300fe006c0d88029824e39f200dc1870476085a009c01300fe0094009801b050600f4028401b8176004e009801b025200ca00dc03300fe00f400380290036309c98383710466064a014c03b00fe02440144013802600cc03f803d0332010400b80f70b9a082c7214013806601fc00980171e22034c1108070802700f40094033800e01fc019805f01e900ce037805f006601ac0ce81a700f6061c04180c9041a4a5c00b810d0b9a07d2041c1010c3a04347cf8371234501ee27384791f0245dc3e1853d021a08348478f9e80df017c01e81a080bf01ac4f1806f00fe00cc02f80f7033206c4273807f007a004416a81510c9a14f413285331c9a11c40c385fd104a005c10687cb0916390a02fc06f006600f402f81bd0222061408781d709ce0b549fd821f0c9a08247cf83bf26760dc415981e903da03640da405f80de0bfc02f8322805300a403f85710f0e01ea037c0c900d7001c09d807f032e049405684e700d6031c27e406b806601fc0928105032e04d484a80358b9a0552019c033006a04ec0c3803d025e001c23c87c3041a1a142dc80171d8e17d47f386ac806b030401a405b991a061201ac007007a02ac0c3805b0069017e01e807f041e01ac108405b88f200e42fa8ec71a4608e201cc02910ad00d601e81ab00d606f2019c283007a01fc019810b00be0142019c13b00fe)) (q (ReplayFast.packedGroup 5 0x174600824d1bcd0176123825317fd016e0fb80230aae00747048df50a22013402a92dd001500fe01f815d0046004c006805b02f205fc130825f04b201746e78ccd01de10bc684800d00260044029871d1bea353c9fa849d1bc2033c0e58dba80bb004c011800d003a01e4131842f0816379a02dc05b180e094412a8ded1d1637d202dc079048a098c5ff8e8b180100fe02d8013004610bc00e8053009e00cc32f803f03aa07441b4840b00b900fe0098023085e016c00e803f01f2102c05b405b804600447a14031809e01fc02d842d00624abc13f405d8006017470e8e25004e385202ec05d1c36091c709405d80f2098c7074041804a25a200cc00f018e0102001c00303c5001600c800480b7000c12440598006136a02bc0031ef90156503800480a73984002405180060ec2027ce9d000901360018e6e809714a400240498a5a0012023c003100d010e00181208083000c571403f8006080a01ec003118500ee00189ec8073000c45e403780062bfa01ac003149500ce34c8004805f000c585402d804a25aa010c02512cd00560128932801b00142e98005001a14b400285bf1c0600b400a8021180900560028003005a398412c800104be35ec00a8335085e10b406a84db0062056c6154015800a00b473085cf006600dc70382b9203e10bc06a91e11bd6172c130802f1b9a00d400a8c76806f12fc3194035812e0034042804e8067035c217402f807e003c0c6402d800a37cc2e58e03048e0e42010c24d23c237aa006c013004237ac0068ccb00fe01148f08df28043008400285cb00d100ae0588004804301fc0158d5f004600b40109253030202d2016c02b1abe00846028173199605bc701802b0ab6357a015c02300fe0084602815d02e205ac0b28e03199600bc039827d01aa437c214402180fe0084015815f199605740a0402b800a01fc0ae802b199600642e7887910ea16fc8b289248057044c9694021800a008419a815d0ba6220c6f2825904c235ec63b8001017a3732010c00501f205742e98cf911064a146f2808d09fe341c6bd8ccb004200dc6f5806502c6042470185551c0a0734015805d1be500ae1e784a904b209840008dcd283e081c1558136804b00940148005003201fc50b8a750b9601342df8b9b0812001a014c0050cea00942e585cf0ba616fc0148a7114da29ac12085fb280500a6002802500fe172c2e785bf005600a45c7800301260482014c003000a009403f85cf0b7e00a4015c0030242273c5098c2d141d00a602b8120804b00142e785cb0ba616fc0128b8f172e054c5b2402580060014012807f251205042e785bf1d3a174c2e581210052) (q (ReplayFast.packedGroup 4 0xd400384df00b212cc47d401580120964005800d01fa004c979801109be12d4259801a800f150400340098006005400580010026014c8568bef0072459401e40038016003400880530006014402c84de8007002c006800100264bcc01580170012000c7298dd91b8e0edc6ac400380120204005800d00264bcc000802b002e0074029807f0066197c2058dd900060da4767908d03110026005800d0002004400492e321590026005800d00264bcc000802b01c6002c0068013002a0004008805300fe4b8c82d8bef001207948b280a8805700540058c8a804f09046fa40158022004c00a807f145200745df8b97017e003c94a8982802b0904008800b001a004c9798df5017e00b2005c023003a102c2618001002600546f68027001637d200ac4c30002004c03c82631bce002e63585608003013c01f805700a600fc02c8023003a01fc02e800b031600ac12f8259000200c46f08ccd1a1235f40678139002a092c0704031807e008c1238079001a12c402d400b807e0354011801d002605e40ad803125ba0134005402b80ba014c01f80590046062c12c8001005637b46808dd9066e02fc00a402b804600aa02ec07f003a008c0338e7b002600c42ae80b6807f008c0088f43007d016e00e802300b601342ab80e4809b07dc026805525ba) (ReplayFast.packedGroup 3 0x5002201fc00080490282000c00e80130096001c034800f018e00645b88961003e2812003c00100960074205807f009205040098cc5082a37bc9c780451bcd000e00e80130002012c00180290042010401693a10aca38d2001c02512dd0006011804f0016003400892e3006619a4001800b001a004c9798001003a014c03f800920b601540ac826100863e4c0ae80bf09c6005401780370076011c0038fff001e428434f8dd51ace38bc2558088802b000c02180bf0016003400992f3004d002600a800904b2002c00680fd0006004c0088053005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31389 : (runProg 6 (evenMask 217) (s31389,get4 s31389 0) p31389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4423,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z804 112),Z5362,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1730,(R (R Z6841 u28 28) u92 92),Z1730,Z1730⟩,⟨Z2836,(R (R Z7758 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R u84 Z181 84),Z4782,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1075,Z5495,Z1075,Z1075⟩,⟨Z1909,Z7003,Z1909,Z1909⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z369 71),Z4893,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5639,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2190 43),(R (R Z7249 u28 28) u92 92),(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3446⟩,⟨⟨Z585,(R Z5046 u78 78),Z585,Z585⟩,⟨Z1566,(R (R Z5763 u106 106) u109 109),Z1566,Z1566⟩,⟨Z2560,Z7533,Z2560,Z2560⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5395 u109 109),Z882,Z882⟩,⟨Z1788,Z6860,Z1788,Z1788⟩,⟨Z2864,Z7782,Z2864,Z2864⟩⟩,⟨⟨Z263,(R Z4803 u106 106),Z263,Z263⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5521 u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z7073,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z430 65),(R (R Z4944 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5661 u102 102),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,Z7280,Z2256,Z2256⟩,Z3519⟩,⟨⟨Z637,(R Z5248 u106 106),Z637,Z637⟩,⟨Z1594,(R Z5785 u106 106),Z1594,Z1594⟩,⟨(R u116 Z2645 116),(R (R Z7596 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4076 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4628 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5429,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1829,(R (R Z6907 u28 28) u92 92),Z1829,Z1829⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),Z4836,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5564 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z7122,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4969 u78 78) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1384,Z5694,Z1384,Z1384⟩,⟨(R u43 Z2413 43),(R (R Z7356 u28 28) u92 92),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3641⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5855,Z1640,Z1640⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7654,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨Z87,Z4729,Z87,Z87⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5456 u102 102) u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1858 116),Z6940,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R Z4856 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5598 u102 102) u106 106),Z1210,Z1210⟩,⟨Z2083,Z7160,Z2083,Z2083⟩,Z3382⟩,⟨⟨Z548,(R (R Z5006 u78 78) u102 102),Z548,Z548⟩,⟨Z1485,(R (R Z5712 u102 102) u106 106),Z1485,Z1485⟩,⟨(R (R u112 Z2505 112) u128 128),(R (R Z7449 u28 28) u92 92),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5330 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7737 u28 28) u92 92),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4328 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4450,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5371 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R (R Z6845 u28 28) u92 92),Z1754,Z1754⟩,⟨Z2848,(R (R Z7763 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u84 Z186 84),(R Z4788 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z5501,Z1082,Z1082⟩,⟨(R Z1923 u109 109),Z7016,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z389 1),Z4900,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5645,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u43 Z2202 43),(R (R Z7253 u28 28) u92 92),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3471⟩,⟨⟨(R Z595 u92 92),(R Z5054 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1579,(R (R Z5767 u106 106) u109 109),Z1579,Z1579⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7546,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4524 u102 102) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z5409,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u107 107),Z6869,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2869,Z7793,Z2869,Z2869⟩⟩,⟨⟨Z269,Z4811,Z269,Z269⟩,⟨(R u7 Z1132 7),Z5527,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3255⟩,⟨⟨Z441,(R Z4949 u78 78),Z441,Z441⟩,⟨Z1322,(R Z5667 u106 106),Z1322,Z1322⟩,⟨(R u112 Z2285 112),Z7295,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3545⟩,⟨⟨(R Z651 u109 109),Z5256,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1600,(R Z5823 u109 109),Z1600,Z1600⟩,⟨Z2651,Z7604,Z2651,Z2651⟩,(R (R Z4091 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4643 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5437,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1845,Z6912,Z1845,Z1845⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z324 71),(R Z4841 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R (R Z7131 u28 28) u92 92),Z2042,Z2042⟩,Z3351⟩,⟨⟨Z493,(R Z4979 u78 78),Z493,Z493⟩,⟨(R Z1389 u92 92),Z5698,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u112 Z2437 112),Z7364,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),Z5312,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5859,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2706 116),(R (R Z7690 u28 28) u92 92),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4737 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5465 u106 106) u109 109),Z1044,Z1044⟩,⟨Z1862,(R (R Z6961 u28 28) u92 92),Z1862,Z1862⟩,Z3018⟩,⟨⟨(R u7 Z341 7),(R Z4863 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),(R (R Z5609 u106 106) u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z7178 u28 28) u92 92),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3388⟩,⟨⟨Z555,(R (R Z5016 u78 78) u106 106),Z555,Z555⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5716 u102 102) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2515 57),Z7468,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3868⟩,⟨⟨Z761,(R Z5342 u106 106),Z761,Z761⟩,⟨(R u65 Z1703 65),Z6758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2764,(R (R Z7742 u28 28) u92 92),Z2764,Z2764⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4474 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5378 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u106 106),Z6850,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2853,Z7770,Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4794,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5506,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z7054,Z1937,Z1937⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z405 1),(R Z4925 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z5649,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u43 Z2212 43) u171 171),Z7259,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,Z3489⟩,⟨⟨Z599,(R Z5198 u106 106),Z599,Z599⟩,⟨Z1584,(R Z5777 u106 106),Z1584,Z1584⟩,⟨(R (R Z2611 u118 118) u122 122),Z7582,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4559 u106 106) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5413,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z6887,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2875,Z7800,Z2875,Z2875⟩⟩,⟨⟨(R Z294 u78 78),(R Z4816 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5532 u102 102) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z7089,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z456,(R Z4954 u78 78),Z456,Z456⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5671 u106 106),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2310,Z7311,Z2310,Z2310⟩,Z3550⟩,⟨⟨Z663,(R Z5266 u102 102),Z663,Z663⟩,⟨Z1604,(R Z5827 u109 109),Z1604,Z1604⟩,⟨Z2665,(R (R Z7633 u28 28) u92 92),Z2665,Z2665⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4685,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5444 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1849,(R (R Z6922 u28 28) u92 92),Z1849,Z1849⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z329 71),Z4846,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z5586,Z1184,Z1184⟩,⟨(R Z2054 u48 48),(R (R Z7136 u28 28) u92 92),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3357⟩,⟨⟨Z525,(R (R Z4991 u78 78) u102 102),Z525,Z525⟩,⟨Z1447,Z5702,Z1447,Z1447⟩,⟨(R u112 (R u110 Z2484 110) 112),Z7418,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R Z5319 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7696 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4745 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5470 u106 106),Z1051,Z1051⟩,⟨Z1871,(R (R Z6982 u28 28) u92 92),Z1871,Z1871⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),(R Z4867 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R Z5614 u106 106),Z1223,Z1223⟩,⟨Z2140,Z7209,Z2140,Z2140⟩,Z3417⟩,⟨⟨Z564,(R (R Z5030 u78 78) u109 109),Z564,Z564⟩,⟨Z1553,(R Z5740 u102 102),Z1553,Z1553⟩,⟨(R u121 Z2538 121),Z7478,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3984⟩,⟨⟨(R Z780 u48 48),Z5350,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1713,Z6787,Z1713,Z1713⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7748 u28 28) u92 92),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z5391 u109 109),Z864,Z864⟩,⟨Z1768,Z6855,Z1768,Z1768⟩,⟨Z2859,Z7776,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4798,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5511 u106 106),Z1108,Z1108⟩,⟨Z1977,Z7062,Z1977,Z1977⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4935 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5657 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2246 43),Z7272,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3501⟩,⟨⟨Z620,Z5233,Z620,Z620⟩,⟨Z1589,(R Z5781 u106 106),Z1589,Z1589⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7591 u28 28) u92 92),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4582 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z5419,Z908,Z908⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,⟨Z2888,Z7823,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z305 7),Z4826,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5545 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z7110,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨Z469,(R Z4962 u78 78),Z469,Z469⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5684 u109 109),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7337,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5275 u106 106),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5835 u109 109),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7647 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4702,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5451,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1853,Z6932,Z1853,Z1853⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z333 71),(R (R Z4851 u102 102) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z5594,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u112 Z2073 112),Z7148,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3375⟩,⟨⟨(R Z544 u107 107),(R Z4999 u78 78),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5706,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R (R Z7445 u28 28) u92 92),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3692⟩,⟨⟨(R u71 Z742 71),Z5324,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1680 u161 161),Z5871,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2735,(R (R Z7733 u28 28) u92 92),Z2735,Z2735⟩,Z4306⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4750 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1070,(R Z5483 u109 109),Z1070,Z1070⟩,⟨Z1879,(R (R Z6997 u28 28) u92 92),Z1879,Z1879⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u71 Z365 71),Z4889,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),(R Z5627 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7232,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨Z577,(R (R Z5035 u78 78) u109 109),Z577,Z577⟩,⟨Z1560,(R Z5748 u102 102),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R (R Z7525 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3996⟩,⟨⟨(R u112 Z794 112),Z5358,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1723,(R (R Z6819 u28 28) u92 92),Z1723,Z1723⟩,⟨Z2827,(R (R Z7753 u28 28) u92 92),Z2827,Z2827⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4431 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u78 78),(R (R Z5363 u102 102) u106 106),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1734,(R (R Z6842 u28 28) u92 92),Z1734,Z1734⟩,⟨Z2839,(R (R Z7759 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u84 Z183 84),Z4784,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,Z5496,Z1076,Z1076⟩,⟨(R (R Z1919 u102 102) u109 109),Z7008,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z370 71),Z4896,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5641,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2194 43),(R (R Z7250 u28 28) u92 92),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3447⟩,⟨⟨Z587,(R Z5048 u78 78),Z587,Z587⟩,⟨Z1571,(R (R Z5764 u106 106) u109 109),Z1571,Z1571⟩,⟨Z2570,Z7538,Z2570,Z2570⟩,(R Z4019 u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z5396 u109 109),Z884,Z884⟩,⟨Z1792,Z6864,Z1792,Z1792⟩,⟨Z2865,Z7784,Z2865,Z2865⟩⟩,⟨⟨Z265,Z4807,Z265,Z265⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5522 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z7074,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z431 65),(R Z4946 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5662 u102 102),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2257,Z7282,Z2257,Z2257⟩,Z3521⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5252,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1595,(R Z5786 u106 106),Z1595,Z1595⟩,⟨(R u116 Z2646 116),Z7597,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4631 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5431,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6908,Z1831,Z1831⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z320 71),Z4837,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5572,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R Z7128 u28 28) u92 92),Z2030,Z2030⟩,Z3326⟩,⟨⟨(R Z490 u106 106),(R Z4973 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1385,Z5695,Z1385,Z1385⟩,⟨Z2415,(R (R Z7357 u28 28) u92 92),Z2415,Z2415⟩,Z3642⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5856,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u116 Z2703 116),Z7659,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4732,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5459 u102 102),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1859,Z6942,Z1859,Z1859⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),(R Z4857 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z5602 u102 102),Z1212,Z1212⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7162,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3384⟩,⟨⟨Z550,(R (R Z5010 u78 78) u102 102),Z550,Z550⟩,⟨Z1487,(R (R Z5713 u102 102) u106 106),Z1487,Z1487⟩,⟨Z2507,(R (R Z7450 u28 28) u92 92),Z2507,Z2507⟩,Z3824⟩,⟨⟨(R u71 Z751 71),Z5336,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R Z6738 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,(R (R Z7738 u28 28) u92 92),Z2757,Z2757⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R (R Z5374 u106 106) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z6847 u28 28) u92 92),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2850,(R (R Z7765 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u84 Z187 84),(R Z4789 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,Z5502,Z1088,Z1088⟩,⟨Z1925,Z7037,Z1925,Z1925⟩,(R Z3069 u107 107)⟩,⟨⟨(R u1 Z392 1),Z4901,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5646,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2204 43),(R (R Z7254 u28 28) u92 92),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3472⟩,⟨⟨(R Z596 u92 92),(R Z5055 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1580,(R Z5774 u106 106),Z1580,Z1580⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7568 u28 28) u92 92),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4545 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z5410,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1814,Z6874,Z1814,Z1814⟩,⟨Z2872,Z7795,Z2872,Z2872⟩⟩,⟨⟨Z270,Z4812,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5528,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R Z7085 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257⟩,⟨⟨Z446,(R Z4950 u78 78),Z446,Z446⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5668 u106 106),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u112 Z2286 112),(R (R Z7297 u28 28) u92 92),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3546⟩,⟨⟨Z653,Z5257,Z653,Z653⟩,⟨Z1601,(R Z5824 u109 109),Z1601,Z1601⟩,⟨Z2652,Z7618,Z2652,Z2652⟩,(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4644 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z5438,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1846,Z6917,Z1846,Z1846⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4843,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5580,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2046,(R (R Z7132 u28 28) u92 92),Z2046,Z2046⟩,Z3352⟩,⟨⟨(R u43 Z503 43),(R (R Z4981 u78 78) u106 106),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1390 u92 92),Z5699,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2453 u107 107) u109 109),Z7377,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z5315,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5860,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7691 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4252⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4739 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5467 u106 106),Z1046,Z1046⟩,⟨(R u116 Z1863 116),Z6965,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z342 7),(R Z4864 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),(R Z5611 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),Z7182,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨Z557,(R (R Z5018 u78 78) u106 106),Z557,Z557⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5730 u102 102) u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7474,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3898 u78 78)⟩,⟨⟨Z770,(R Z5344 u109 109),Z770,Z770⟩,⟨(R u65 Z1704 65),Z6760,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7743 u28 28) u92 92),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4476 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z5379 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6851,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2854,Z7771,Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5507,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7056,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z415 65),(R (R Z4927 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5652,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z7266,Z2242,Z2242⟩,Z3495⟩,⟨⟨Z602,Z5206,Z602,Z602⟩,⟨Z1585,(R Z5778 u106 106),Z1585,Z1585⟩,⟨Z2613,(R (R Z7588 u28 28) u92 92),Z2613,Z2613⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4571 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5414,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z6889,Z1818,Z1818⟩,⟨Z2876,Z7808,Z2876,Z2876⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4820,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1143 7),(R Z5536 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R (R Z7097 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z4956 u78 78) u106 106),Z459,Z459⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5681 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7322 u28 28) u92 92),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3608⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5271 u106 106),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1605,(R Z5830 u109 109),Z1605,Z1605⟩,⟨(R u116 Z2693 116),Z7637,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5448,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1850 116),Z6923,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z330 71),Z4847,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,(R Z5588 u106 106),Z1191,Z1191⟩,⟨(R Z2055 u48 48),Z7139,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3359⟩,⟨⟨Z540,(R (R Z4992 u78 78) u106 106),Z540,Z540⟩,⟨Z1461,Z5703,Z1461,Z1461⟩,⟨(R u112 Z2485 112),Z7428,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3689⟩,⟨⟨(R u71 Z736 71),Z5321,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z5866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7699,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4746 u78 78),Z141,Z141⟩,⟨Z1053,(R Z5471 u106 106),Z1053,Z1053⟩,⟨Z1873,(R (R Z6993 u28 28) u92 92),Z1873,Z1873⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z362 71),(R Z4877 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,(R Z5615 u106 106),Z1224,Z1224⟩,⟨Z2145,(R (R Z7217 u28 28) u92 92),Z2145,Z2145⟩,Z3422⟩,⟨⟨Z573,(R (R Z5031 u78 78) u109 109),Z573,Z573⟩,⟨Z1554,(R Z5741 u102 102),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3986⟩,⟨⟨(R Z782 u48 48),(R Z5352 u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1715,Z6797,Z1715,Z1715⟩,⟨(R Z2771 u125 125),(R (R Z7749 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,(R Z5392 u109 109),Z869,Z869⟩,⟨Z1771,Z6856,Z1771,Z1771⟩,⟨Z2860,Z7777,Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4799,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z7068,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R Z4937 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,(R Z5658 u102 102),Z1282,Z1282⟩,⟨(R u43 Z2250 43),Z7274,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3505⟩,⟨⟨Z621,Z5235,Z621,Z621⟩,⟨Z1590,(R Z5782 u106 106),Z1590,Z1590⟩,⟨(R u116 Z2640 116),(R (R Z7592 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4584 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z5421 u106 106),Z915,Z915⟩,⟨Z1823,Z6895,Z1823,Z1823⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7827,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4828 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5548 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z7112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319⟩,⟨⟨Z480,(R Z4963 u78 78),Z480,Z480⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5685 u109 109),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7347,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z705,(R Z5276 u106 106),Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5837 u109 109),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7648 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5452,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1854 116),Z6934,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2955 121)⟩,⟨⟨Z334,(R Z4853 u102 102),Z334,Z334⟩,⟨(R Z1205 u20 20),Z5595,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2074 112),Z7152,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3376⟩,⟨⟨(R Z545 u107 107),(R Z5000 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5707,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R (R Z7446 u28 28) u92 92),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3694⟩,⟨⟨(R u71 Z745 71),Z5325,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7734 u28 28) u92 92),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4308⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4768,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1072,(R Z5484 u109 109),Z1072,Z1072⟩,⟨Z1893,(R (R Z6998 u28 28) u92 92),Z1893,Z1893⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),Z4890,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,(R Z5629 u109 109),Z1232,Z1232⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7238 u28 28) u92 92),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3441⟩,⟨⟨Z579,(R Z5042 u78 78),Z579,Z579⟩,⟨Z1562,(R Z5750 u102 102),Z1562,Z1562⟩,⟨(R u121 Z2550 121),(R (R Z7526 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4002⟩,⟨⟨Z801,Z5359,Z801,Z801⟩,⟨Z1724,Z6823,Z1724,Z1724⟩,⟨Z2830,(R (R Z7754 u28 28) u92 92),Z2830,Z2830⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4437 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5367 u102 102),Z811,Z811⟩,⟨Z1735,(R (R Z6843 u28 28) u92 92),Z1735,Z1735⟩,⟨Z2840,(R (R Z7760 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z184 84),Z4785,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1077,Z5497,Z1077,Z1077⟩,⟨(R (R Z1921 u102 102) u109 109),Z7010,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,(R u121 Z3055 121)⟩,⟨⟨Z386,Z4897,Z386,Z386⟩,⟨(R u57 Z1245 57),Z5642,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2196 43),(R (R Z7251 u28 28) u92 92),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3469⟩,⟨⟨Z590,(R Z5049 u78 78),Z590,Z590⟩,⟨Z1574,(R (R Z5765 u106 106) u109 109),Z1574,Z1574⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7540,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z5406,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1794,Z6865,Z1794,Z1794⟩,⟨Z2866,Z7787,Z2866,Z2866⟩⟩,⟨⟨Z267,Z4808,Z267,Z267⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5524 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z7076,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z436,(R Z4947 u78 78),Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5664 u106 106) u109 109),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2258,Z7283,Z2258,Z2258⟩,Z3522⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5253,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1597,(R Z5787 u106 106),Z1597,Z1597⟩,⟨(R u116 Z2647 116),Z7599,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4636 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5433 u106 106),Z943,Z943⟩,⟨Z1833,Z6909,Z1833,Z1833⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z321 71),(R Z4838 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5575,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2033,(R (R Z7129 u28 28) u92 92),Z2033,Z2033⟩,Z3327⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4976 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1386,Z5696,Z1386,Z1386⟩,⟨(R u43 Z2418 43),(R (R Z7358 u28 28) u92 92),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5308,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5857,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2704 116),Z7674,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4734 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5462 u102 102),Z1023,Z1023⟩,⟨(R u116 Z1860 116),(R (R Z6949 u28 28) u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4860 u106 106) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),(R Z5604 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),Z7169,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨Z551,(R (R (R Z5013 u78 78) u106 106) u109 109),Z551,Z551⟩,⟨Z1490,(R (R Z5714 u102 102) u106 106),Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z7455,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨Z754,Z5338,Z754,Z754⟩,⟨(R u65 Z1700 65),Z6742,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,(R (R Z7740 u28 28) u92 92),Z2758,Z2758⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4464,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z5376 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6848,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2851,(R (R Z7767 u28 28) u92 92),Z2851,Z2851⟩⟩,⟨⟨Z189,(R Z4791 u109 109),Z189,Z189⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5504,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z7038,Z1928,Z1928⟩,Z3071⟩,⟨⟨(R u1 Z396 1),Z4903,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5647,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2207 43),(R (R Z7256 u28 28) u92 92),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3475⟩,⟨⟨(R Z597 u92 92),(R Z5056 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1582,(R Z5775 u106 106),Z1582,Z1582⟩,⟨(R u116 Z2589 116),Z7572,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4546 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,Z5411,Z895,Z895⟩,⟨(R Z1815 u107 107),Z6878,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2873,Z7798,Z2873,Z2873⟩⟩,⟨⟨Z271,Z4813,Z271,Z271⟩,⟨(R u7 Z1137 7),Z5530,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z7086,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z452,(R Z4951 u78 78),Z452,Z452⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5669 u106 106),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u112 Z2287 112),Z7298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3547⟩,⟨⟨Z654,(R Z5262 u102 102),Z654,Z654⟩,⟨Z1602,(R Z5825 u109 109),Z1602,Z1602⟩,⟨Z2656,Z7619,Z2656,Z2656⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4647 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5441,Z969,Z969⟩,⟨(R u116 Z1847 116),Z6918,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4844,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5582,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u48 48),(R (R Z7133 u28 28) u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3353⟩,⟨⟨Z514,(R Z4987 u78 78),Z514,Z514⟩,⟨(R Z1391 u92 92),Z5700,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R (R Z7413 u28 28) u92 92),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5316 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7692 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4741 u78 78) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R Z5468 u106 106),Z1047,Z1047⟩,⟨(R u116 Z1864 116),(R (R Z6972 u28 28) u92 92),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),(R Z4865 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),(R Z5612 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z7192 u28 28) u92 92),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3413⟩,⟨⟨Z559,(R (R Z5019 u78 78) u106 106),Z559,Z559⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5738 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z7475,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z3974 u78 78)⟩,⟨⟨Z772,Z5347,Z772,Z772⟩,⟨Z1706,Z6773,Z1706,Z1706⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7744 u28 28) u92 92),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4490,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5380 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6852,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2855,Z7772,Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4796,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5508,Z1103,Z1103⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7058 u28 28) u92 92),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z418 65),(R Z4931 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5653 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2244 43),Z7267,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3498⟩,⟨⟨Z609,Z5210,Z609,Z609⟩,⟨Z1586,(R Z5779 u106 106),Z1586,Z1586⟩,⟨Z2632,(R (R Z7589 u28 28) u92 92),Z2632,Z2632⟩,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4580 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z5415,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,(R (R Z6891 u28 28) u92 92),Z1819,Z1819⟩,⟨Z2877,Z7812,Z2877,Z2877⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4824,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1145 7),(R Z5540 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z7101,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3263 u125 125)⟩,⟨⟨Z461,(R Z4960 u78 78),Z461,Z461⟩,⟨Z1341,(R Z5682 u109 109),Z1341,Z1341⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7326,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5272 u106 106),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z5831 u109 109),Z1606,Z1606⟩,⟨(R u116 Z2694 116),(R (R Z7643 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4113 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),Z5449,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1851,Z6924,Z1851,Z1851⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z331 71),Z4848,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5592,Z1197,Z1197⟩,⟨(R u112 Z2061 112),Z7146,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3372⟩,⟨⟨(R Z541 u107 107),(R Z4996 u78 78),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1464,Z5704,Z1464,Z1464⟩,⟨(R u112 Z2487 112),Z7438,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3690⟩,⟨⟨(R u71 Z739 71),Z5322,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z5868,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2713 116),Z7708,(R u116 Z2713 116),(R u116 Z2713 116)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4748 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1058,(R Z5472 u106 106),Z1058,Z1058⟩,⟨Z1874,(R (R Z6995 u28 28) u92 92),Z1874,Z1874⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u71 Z363 71),(R Z4879 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R Z5616 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,Z7221,Z2151,Z2151⟩,Z3425⟩,⟨⟨Z574,(R (R Z5033 u78 78) u109 109),Z574,Z574⟩,⟨Z1557,(R Z5745 u102 102),Z1557,Z1557⟩,⟨(R u121 Z2544 121),(R (R Z7502 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3988⟩,⟨⟨(R Z783 u48 48),(R Z5353 u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1717,(R (R Z6808 u28 28) u92 92),Z1717,Z1717⟩,⟨Z2825,(R (R Z7750 u28 28) u92 92),Z2825,Z2825⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z5393 u109 109),Z873,Z873⟩,⟨(R u43 Z1773 43),Z6858,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2862,Z7778,Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4800,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5516,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z7070,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3231⟩,⟨⟨(R u65 Z427 65),(R Z4940 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5659 u102 102),Z1288,Z1288⟩,⟨(R u43 Z2251 43),Z7278,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3506⟩,⟨⟨Z623,(R Z5237 u106 106),Z623,Z623⟩,⟨Z1591,(R Z5783 u106 106),Z1591,Z1591⟩,⟨(R u116 Z2642 116),(R (R Z7593 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4587 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5425,Z917,Z917⟩,⟨Z1825,Z6896,Z1825,Z1825⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7841,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z317 7),Z4833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5549 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R (R Z7118 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3321⟩,⟨⟨(R Z487 u78 78),(R Z4964 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1378,(R Z5686 u109 109),Z1378,Z1378⟩,⟨Z2401,(R (R Z7353 u28 28) u92 92),Z2401,Z2401⟩,Z3635⟩,⟨⟨(R u7 Z707 7),(R Z5290 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5853,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2700 116),(R (R Z7651 u28 28) u92 92),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5453,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1856 116),(R (R Z6936 u28 28) u92 92),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z335 7),(R Z4854 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5596,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 Z2076 112),Z7154,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3378⟩,⟨⟨Z546,(R Z5001 u78 78),Z546,Z546⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z5709 u102 102) u106 106) u109 109),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z7447 u28 28) u92 92),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z5326,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z6721 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7735 u28 28) u92 92),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4316⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4772,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1073,(R Z5486 u109 109),Z1073,Z1073⟩,⟨Z1894,(R (R Z7000 u28 28) u92 92),Z1894,Z1894⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 Z367 71),Z4891,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5630 u109 109),Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7242,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨Z581,(R Z5044 u78 78),Z581,Z581⟩,⟨Z1563,(R Z5752 u102 102),Z1563,Z1563⟩,⟨(R u121 Z2551 121),(R (R Z7527 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u112 Z802 112),Z5360,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1726,(R (R Z6839 u28 28) u92 92),Z1726,Z1726⟩,⟨Z2831,(R (R Z7755 u28 28) u92 92),Z2831,Z2831⟩,Z4420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4449,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5369 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R (R Z6844 u28 28) u92 92),Z1741,Z1741⟩,⟨Z2842,(R (R Z7762 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨Z185,Z4787,Z185,Z185⟩,⟨Z1079,Z5498,Z1079,Z1079⟩,⟨(R (R Z1922 u102 102) u109 109),Z7012,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,(R u121 Z3057 121)⟩,⟨⟨Z387,Z4899,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5643,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2198 43),(R (R Z7252 u28 28) u92 92),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3470⟩,⟨⟨(R Z593 u92 92),(R Z5052 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1577,(R (R Z5766 u106 106) u109 109),Z1577,Z1577⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7542,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4523 u102 102) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z5408,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1797,Z6866,Z1797,Z1797⟩,⟨Z2868,Z7788,Z2868,Z2868⟩⟩,⟨⟨Z268,Z4809,Z268,Z268⟩,⟨Z1129,Z5526,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z7083,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3254⟩,⟨⟨Z440,(R Z4948 u78 78),Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5666 u106 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2262,Z7293,Z2262,Z2262⟩,Z3524⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5255,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1598,(R Z5788 u106 106),Z1598,Z1598⟩,⟨(R u116 Z2649 116),Z7602,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4641 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R Z5435 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1836,Z6911,Z1836,Z1836⟩,Z2914⟩,⟨⟨(R u71 Z322 71),(R Z4839 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5576,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2036,(R (R Z7130 u28 28) u92 92),Z2036,Z2036⟩,Z3328⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4977 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1388 u92 92),Z5697,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u112 Z2435 112),(R (R Z7359 u28 28) u92 92),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z5310,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5858,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7689 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4736 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5463 u102 102),Z1032,Z1032⟩,⟨(R u116 Z1861 116),Z6950,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4862 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),(R Z5606 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7176,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3386⟩,⟨⟨Z553,(R (R Z5015 u78 78) u106 106),Z553,Z553⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5715 u102 102) u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7464,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨Z758,Z5340,Z758,Z758⟩,⟨(R u65 Z1701 65),(R (R Z6754 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,(R (R Z7741 u28 28) u92 92),Z2761,Z2761⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4473 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z5377 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),Z6849,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2852,Z7769,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5505,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,(R (R Z7043 u28 28) u92 92),Z1931,Z1931⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u1 Z398 1),(R Z4921 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5648,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u43 Z2210 43) u171 171),Z7258,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3488⟩,⟨⟨(R Z598 u92 92),Z5196,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1583,(R Z5776 u106 106),Z1583,Z1583⟩,⟨(R u116 Z2602 116),(R (R Z7578 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4548 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5412,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),Z6884,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2874,Z7799,Z2874,Z2874⟩⟩,⟨⟨Z285,Z4814,Z285,Z285⟩,⟨(R u7 Z1139 7),Z5531,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z7087,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z453,(R Z4953 u78 78),Z453,Z453⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5670 u106 106),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2292 u106 106) u107 107),Z7301,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,Z3548⟩,⟨⟨Z657,(R Z5263 u102 102),Z657,Z657⟩,⟨Z1603,(R Z5826 u109 109),Z1603,Z1603⟩,⟨Z2657,Z7620,Z2657,Z2657⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4648 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z5443 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,Z6920,Z1848,Z1848⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z4845,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨Z2053,(R (R Z7134 u28 28) u92 92),Z2053,Z2053⟩,Z3355⟩,⟨⟨Z522,(R Z4989 u78 78),Z522,Z522⟩,⟨(R Z1392 u92 92),Z5701,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u112 (R u110 Z2482 110) 112),Z7417,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z5317 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7693 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4743 u78 78) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5469 u106 106),Z1049,Z1049⟩,⟨Z1866,Z6976,Z1866,Z1866⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u7 Z344 7),(R Z4866 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5613 u106 106),Z1222,Z1222⟩,⟨Z2138,Z7196,Z2138,Z2138⟩,Z3415⟩,⟨⟨Z561,(R (R Z5020 u78 78) u106 106),Z561,Z561⟩,⟨(R Z1499 u125 125),(R Z5739 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),Z7476,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z3976 u78 78)⟩,⟨⟨Z779,Z5348,Z779,Z779⟩,⟨Z1712,(R (R Z6783 u28 28) u92 92),Z1712,Z1712⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7747 u28 28) u92 92),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5381 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,Z6853,Z1766,Z1766⟩,⟨Z2856,Z7775,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4797,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5509,Z1105,Z1105⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7059,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u65 Z421 65),(R Z4932 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5655 u102 102) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2245 43),Z7268,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3500⟩,⟨⟨Z611,Z5220,Z611,Z611⟩,⟨Z1588,(R Z5780 u106 106),Z1588,Z1588⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7590 u28 28) u92 92),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4581 u106 106),Z35,Z35⟩,⟨(R u84 Z905 84),Z5417,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,⟨Z2878,Z7818,Z2878,Z2878⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4825,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z5543 u106 106) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z7108 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨Z462,(R Z4961 u78 78),Z462,Z462⟩,⟨Z1358,(R Z5683 u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7333 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5274 u106 106),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R Z5833 u109 109),Z1614,Z1614⟩,⟨(R u116 Z2695 116),(R (R Z7646 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5450,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1852 116),Z6926,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4849 u102 102) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,Z5593,Z1202,Z1202⟩,⟨(R u112 Z2064 112),Z7147,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3373⟩,⟨⟨(R Z543 u107 107),(R Z4997 u78 78),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5705,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u112 Z2489 112),(R (R Z7444 u28 28) u92 92),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3691⟩,⟨⟨(R u71 Z740 71),Z5323,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1677 1),Z5869,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2719,Z7720,Z2719,Z2719⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨Z163,(R Z4749 u78 78),Z163,Z163⟩,⟨Z1064,(R Z5482 u109 109),Z1064,Z1064⟩,⟨Z1876,(R (R Z6996 u28 28) u92 92),Z1876,Z1876⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z364 71),(R Z4881 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),(R Z5626 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7228 u28 28) u92 92),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z576,(R (R Z5034 u78 78) u109 109),Z576,Z576⟩,⟨Z1559,(R Z5746 u102 102),Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R (R Z7512 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3990⟩,⟨⟨(R u112 Z791 112),Z5357,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1718,Z6812,Z1718,Z1718⟩,⟨Z2826,(R (R Z7751 u28 28) u92 92),Z2826,Z2826⟩,Z4413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4502,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z5394 u109 109),Z881,Z881⟩,⟨Z1777,Z6859,Z1777,Z1777⟩,⟨Z2863,Z7779,Z2863,Z2863⟩⟩,⟨⟨Z247,Z4801,Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),Z5519,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z7072 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z428 65),(R (R Z4941 u78 78) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z5660 u102 102),Z1296,Z1296⟩,⟨(R u43 Z2252 43),Z7279,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3517⟩,⟨⟨Z625,Z5245,Z625,Z625⟩,⟨Z1592,(R Z5784 u106 106),Z1592,Z1592⟩,⟨(R u116 Z2644 116),(R (R Z7594 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4627 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5426,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z6901,Z1827,Z1827⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z318 71),Z4834,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5550 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z7120,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3323⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4965 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,Z5693,Z1379,Z1379⟩,⟨(R u43 Z2412 43),(R (R Z7354 u28 28) u92 92),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3637⟩,⟨⟨(R u7 Z710 7),Z5298,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5854,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7652,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4720,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5454 u102 102) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1857,Z6937,Z1857,Z1857⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z336 7),(R Z4855 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5597,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u102 102),Z7158,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3380⟩,⟨⟨Z547,(R (R (R Z5002 u78 78) u102 102) u106 106),Z547,Z547⟩,⟨Z1484,(R (R Z5711 u102 102) u106 106),Z1484,Z1484⟩,⟨(R u112 Z2498 112),(R (R Z7448 u28 28) u92 92),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),Z5328,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z6725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7736 u28 28) u92 92),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4322⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4774 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1074,Z5494,Z1074,Z1074⟩,⟨Z1895,Z7001,Z1895,Z1895⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z368 71),Z4892,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7248 u28 28) u92 92),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨Z583,(R Z5045 u78 78),Z583,Z583⟩,⟨Z1564,(R (R Z5762 u106 106) u109 109),Z1564,Z1564⟩,⟨Z2556,Z7531,Z2556,Z2556⟩,(R Z4011 u106 106)⟩,⟨⟨(R u112 Z803 112),Z5361,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1729,(R (R Z6840 u28 28) u92 92),Z1729,Z1729⟩,⟨Z2832,(R (R Z7756 u28 28) u92 92),Z2832,Z2832⟩,Z4422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31389 ok31389)
