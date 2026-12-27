import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s13475 : Store4 := (node (node (node (node (node (lf 155653) (lf 104465551376534) (lf 69826908110942) (lf 8043735289215570313288)) (node (lf 3288604689) (lf 55531042086981) (lf 98961147199499) (lf 139646433362020)) (node (lf 1286173) (lf 1728707) (lf 9150593950447406153752) (lf 720658410730946582)) (node (lf 15503515811) (lf 1859747) (lf 9150485879449511854132) (lf 15503515811))) (node (node (lf 2483101701) (lf 34088820293658) (lf 3244303) (lf 1035937872975020104)) (node (lf 7748434236364146507923) (lf 57729796874311) (lf 1117002667811340360) (lf 6125039683181291503624)) (node (lf 2080595991) (lf 1843413) (lf 9150422815860589019164) (lf 7231871362397781671968)) (node (lf 26391299309580) (lf 66528037642343) (lf 1116991671688265780) (lf 26391299309580))) (node (node (lf 1237127) (lf 12953575583) (lf 3244351) (lf 1117019159478976588)) (node (lf 117110136283269) (lf 42336164282380) (lf 8486204919017992585240) (lf 8191237149027105013768)) (node (lf 53330676293657) (lf 51683154083914) (lf 1116978477548830748) (lf 8191246171619522560036)) (node (lf 62126769446957) (lf 17114718439) (lf 9150539925943575281722) (lf 62126769446957))) (node (node (lf 85771571798148) (lf 106115221553312) (lf 83571944030232) (lf 9372062998708729348180)) (node (lf 10805780631) (lf 62128917192781) (lf 9150422813661565763608) (lf 7305631310497920057364)) (node (lf 2886000675) (lf 1843297) (lf 126450683117612) (lf 114361558171728)) (node (lf 1482805) (lf 679987) (lf 9150539929242110165056) (lf 1482805)))) (node (node (node (lf 548899) (lf 1581241) (lf 17114710238) (lf 954873079682203720)) (node (lf 10805715085) (lf 954873085387358340) (lf 1035926879402246196) (lf 1144050653250650224)) (node (lf 17594132414484) (lf 5704925252) (lf 1143997876692353048) (lf 7674737329858134196246)) (node (lf 11208532105) (lf 55531914428452) (lf 8486457135990288580660) (lf 11208532105))) (node (node (lf 11074084997) (lf 104466155454634) (lf 3162395) (lf 1144024264971518024)) (node (lf 46732801155093) (lf 44535120437257) (lf 1035944471588290644) (lf 7674566185375712411656)) (node (lf 10805829787) (lf 1843401) (lf 954848889621086236) (lf 7305793446681575456800)) (node (lf 7449485359) (lf 62129454227529) (lf 1116991671688364084) (lf 7449485359))) (node (node (lf 9740205138888510980100) (lf 1581121) (lf 3293511) (lf 1008922871475208276)) (node (lf 7822230220957885309060) (lf 5302214727) (lf 900803493190008856) (lf 891787499989942280)) (node (lf 88521223381137) (lf 122060489244874) (lf 1116994970222805036) (lf 891803992664358950)) (node (lf 105564995960976) (lf 1144045712428351662) (lf 1035930175722520634) (lf 105564995960976))) (node (node (lf 1302673) (lf 14161584323) (lf 1035911486239457304) (lf 9150621008329054142554)) (node (lf 1269787) (lf 123159329751240) (lf 7822320290746845429784) (lf 828755799856988180)) (node (lf 12013887651) (lf 53332622835744) (lf 1144050653250650156) (lf 7674737351848366751806)) (node (lf 3557064724) (lf 15168323762) (lf 105560633278528) (lf 3557064724)))) (node (node (node (lf 1204359) (lf 12953526453) (lf 3252619) (lf 981894677446475848)) (node (lf 1812127763) (lf 15503794375) (lf 105562176880704) (lf 7674512142180183867400)) (node (lf 86322065875085) (lf 14295802005) (lf 9372062965723380514840) (lf 7674566195271317061658)) (node (lf 1400875) (lf 130857387704518) (lf 9150566944242804670516) (lf 1400875))) (node (node (lf 13221666949) (lf 1564735) (lf 3244321) (lf 1117012562409111628)) (node (lf 99516339626131) (lf 1663051) (lf 123154362925152) (lf 7305703361494888349704)) (node (lf 12819095707) (lf 1646745) (lf 9371900838335818137628) (lf 7674737335355692335136)) (node (lf 7449468967) (lf 1958059) (lf 7822320309438543102010) (lf 7449468967))) (node (node (lf 106507) (lf 4362469408) (lf 3187075) (lf 9371954912317672259668)) (node (lf 10671562903) (lf 16040714439) (lf 8486313005409049673752) (lf 7674566187574735667212)) (node (lf 123708011454621) (lf 69825498701915) (lf 109957874253868) (lf 891809490222497840)) (node (lf 12550840499) (lf 62129789796400) (lf 1116994970223247418) (lf 12550840499))) (node (node (lf 1433735) (lf 15235342531) (lf 954848891969896476) (lf 1117015860944076896)) (node (lf 102814874558611) (lf 123159329702032) (lf 1116976278525280280) (lf 7674737328758622568468)) (node (lf 55528894341157) (lf 15101206689) (lf 8265006135112823734324) (lf 891820485338775620)) (node (lf 101167217918100) (lf 2039929) (lf 1116998268758130752) (lf 101167217918100)))) (node (node (node (lf 1597587) (lf 16711688377) (lf 3260681) (lf 1035937872303915080)) (node (lf 10403111059) (lf 1646665) (lf 109960223293512) (lf 7305586267904576503816)) (node (lf 86321998758028) (lf 1826967) (lf 810733702350274588) (lf 6125057710773940551712)) (node (lf 26941055131685) (lf 1071983720075411622) (lf 9150593965840568942644) (lf 26941055131685))) (node (node (lf 188423) (lf 11732417495893935505438) (lf 3227943) (lf 7517012044)) (node (lf 99516339658901) (lf 44535388921925) (lf 1117019160485757030) (lf 101164197412872)) (node (lf 35736342732825) (lf 15101239449) (lf 85769423978524) (lf 936849888569327652)) (node (lf 11745452199) (lf 15235375275) (lf 900822187572265018) (lf 11745452199))) (node (node (lf 1155085) (lf 869299194036617376) (lf 116557292929035) (lf 1144030862041186388)) (node (lf 18143619768341) (lf 53331750412361) (lf 7379535382582227583000) (lf 828744804740546580)) (node (lf 8264866511433774596240) (lf 17114603743) (lf 1117009263874179116) (lf 107764488405060)) (node (lf 1466531) (lf 974931) (lf 900825486107148352) (lf 1466531))) (node (node (lf 2214731789) (lf 1613893) (lf 123151745122315) (lf 126451354222692)) (node (lf 837756402579759250) (lf 14698586323) (lf 9150539907251877609496) (lf 999880488116797460)) (node (lf 98967120789636) (lf 1892579) (lf 7822320306140008218676) (lf 999906876395864132)) (node (lf 104465954128038) (lf 991336) (lf 109957874286664) (lf 104465954128038))))) (node (node (node (node (lf 286725) (lf 12953526453) (lf 69826908110910) (lf 8265096218100487585864)) (node (lf 5436088337) (lf 116561655931074) (lf 954862086109429812) (lf 1144050653250650212)) (node (lf 18143888236565) (lf 1728659) (lf 1035911484024848408) (lf 7305793441184017317910)) (node (lf 1433767) (lf 57731139018789) (lf 1116991671688069172) (lf 1433767))) (node (node (lf 4630585349) (lf 32438948806682) (lf 3162391) (lf 9150620998433449492552)) (node (lf 1220629) (lf 44535120453641) (lf 6711509003) (lf 828750301493461000)) (node (lf 4228112411) (lf 1745097) (lf 9150449837458353291292) (lf 7305658338692754096160)) (node (lf 24741830492172) (lf 62129454243913) (lf 1144013269855141940) (lf 24741830492172))) (node (node (lf 1368199) (lf 17114341567) (lf 3309887) (lf 136347495825484)) (node (lf 7822122132367603810436) (lf 43985633050636) (lf 702645112269930520) (lf 882780300735184904)) (node (lf 87046200935750735069642768) (lf 51683154083866) (lf 9372062967922403770396) (lf 101166210678822)) (node (lf 11215908654132681342992) (lf 16040911055) (lf 1008908577824047162) (lf 11215908654132681342992))) (node (node (lf 9664831620) (lf 4765294659) (lf 954846692946640920) (lf 1035947767908565082)) (node (lf 12416393365) (lf 62127843418129) (lf 864774698050256920) (lf 7674566191972782178324)) (node (lf 12013838499) (lf 53332689952801) (lf 136347495727148) (lf 130854232637544)) (node (lf 29140480991253) (lf 1859795) (lf 1008911876358930496) (lf 29140480991253)))) (node (node (node (lf 1106053) (lf 12953526425) (lf 17114710206) (lf 9150539933640156676168)) (node (lf 11879587985) (lf 116561655931012) (lf 98963563118603) (lf 7305541231908302716936)) (node (lf 17594132365324) (lf 5704925204) (lf 1035911484695953432) (lf 8191246163922941165590)) (node (lf 101166882275492) (lf 57181383196708) (lf 954862084565925940) (lf 101166882275492))) (node (node (lf 10000375941) (lf 104466155454618) (lf 3244315) (lf 9372062992111659581512)) (node (lf 46732801187861) (lf 57729259970569) (lf 1117009264881107028) (lf 720650714149552136)) (node (lf 12819112095) (lf 2040033) (lf 8486457122796149047324) (lf 7674728328156437577760)) (node (lf 3154468903) (lf 66527500738633) (lf 9372062981116543303732) (lf 3154468903))) (node (node (lf 10268778629) (lf 35738356162593) (lf 3318163) (lf 8486511196778003169364)) (node (lf 10256524826167014998022) (lf 7449862223) (lf 1116976278525018136) (lf 8781541966586139164680)) (node (lf 106113677893785) (lf 122060489244826) (lf 1116998268757737516) (lf 101166479114282)) (node (lf 1466419) (lf 62129856913489) (lf 102262098395194) (lf 1466419))) (node (node (lf 1433745) (lf 15235326147) (lf 1116976279532273688) (lf 1117012562409291866)) (node (lf 85231410240267290920763402) (lf 1008921229322158224) (lf 900803495069286424) (lf 855785094202769428)) (node (lf 15235113123) (lf 6510215200) (lf 7822257255745224917044) (lf 891817186803892286)) (node (lf 99517816152213) (lf 8523817079) (lf 1116998268758032448) (lf 99517816152213)))) (node (node (node (lf 1335431) (lf 12416622745) (lf 3178761) (lf 9150566955237920948296)) (node (lf 10134659219) (lf 15503777987) (lf 1116998269764829248) (lf 8191020976244990836744)) (node (lf 720662262378037388) (lf 117112082825364) (lf 1116978477548273692) (lf 101165405372442)) (node (lf 10994466657705893576714) (lf 130857387704486) (lf 1008905279289163828) (lf 10994466657705893576714))) (node (node (lf 13221798021) (lf 35738356244527) (lf 3277089) (lf 1117015860944044108)) (node (lf 117108525670547) (lf 14698537163) (lf 1117015861950873696) (lf 882806691161735176)) (node (lf 14966579355) (lf 2039961) (lf 1008892085149630492) (lf 891800694129475616)) (node (lf 11879702699) (lf 1859755) (lf 8265042167208377647162) (lf 11879702699))) (node (node (lf 221195) (lf 106115691389105) (lf 3219847) (lf 1035944469373681748)) (node (lf 1253527) (lf 16040845519) (lf 810731503327019032) (lf 7674737324360576057356)) (node (lf 123708011454617) (lf 15101321435) (lf 1117002666804314156) (lf 104465953521726)) (node (lf 12148170915) (lf 62129789599792) (lf 900825483691229248) (lf 12148170915))) (node (node (lf 1695879) (lf 14161633475) (lf 1116978478555529244) (lf 1144037459110953056)) (node (lf 120407060603027) (lf 1728595) (lf 954846690597830680) (lf 8191246162823429537812)) (node (lf 10773348927598900822020) (lf 123709957996704) (lf 864790091213045812) (lf 909834883848290372)) (node (lf 101167217803412) (lf 8121139304) (lf 9372062987713613070400) (lf 101167217803412)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 3293449) (lf 109958679789640)) (node (lf 12013723795) (lf 44535120453701) (lf 109957874253835) (lf 7674521149379438624776)) (node (lf 87971467526284) (lf 14967005383) (lf 9150395794262824747036) (lf 7305649331493499338784)) (node (lf 24741897609229) (lf 62129454243941) (lf 9371954894725486215220) (lf 24741897609229))) (node (node (lf 319495) (lf 12953575611) (lf 3309863) (lf 136347495727180)) (node (lf 99516339626117) (lf 44535388872717) (lf 136348502524016) (lf 7305766411889671651336)) (node (lf 53328528777241) (lf 1117015867118911640) (lf 1116978477548732444) (lf 7305793448880598712356)) (node (lf 12819226795) (lf 130857051963562) (lf 9150485882748046737466) (lf 12819226795))) (node (node (lf 42334217805837) (lf 106115624272048) (lf 702645113813434392) (lf 1035944470044786772)) (node (lf 13745439023113) (lf 62127843434569) (lf 7822257240352062128152) (lf 828747003763834900)) (node (lf 8265006124671624741008) (lf 17114587355) (lf 1117012562409111596) (lf 936857586492899398)) (node (lf 1466515) (lf 974899) (lf 9150485886046581620800) (lf 1466515))) (node (node (lf 2214731785) (lf 46734412161093) (lf 7516553227) (lf 1117019159478976612)) (node (lf 981871590655615122) (lf 14295916739) (lf 9371900836136794882072) (lf 6125039690877872898070)) (node (lf 1324083581831888902) (lf 15504007363) (lf 8265042163909842763828) (lf 8191291226307494019142)) (node (lf 104465954128022) (lf 2039992) (lf 1035937872303718472) (lf 104465954128022))))) (node (node (node (node (lf 548869) (lf 1515701) (lf 69826907979838) (lf 954873078876897352)) (node (lf 5436219409) (lf 954873085387358340) (lf 1008905281637974068) (lf 1117019159479058534)) (node (lf 18143888236557) (lf 14698569923) (lf 83570400722968) (lf 7674728322658879438870)) (node (lf 1892519) (lf 57181383442500) (lf 8265096207105371308084) (lf 1892519))) (node (node (lf 2483134469) (lf 105015911211163) (lf 3227927) (lf 9371981927318366765128)) (node (lf 29139004497941) (lf 57729259986953) (lf 1008922873824018516) (lf 7231844327605877866504)) (node (lf 4228112407) (lf 2040021) (lf 900805694092541980) (lf 7674593220167616217120)) (node (lf 26391299260428) (lf 66527500755017) (lf 1035926877858742324) (lf 26391299260428))) (node (node (lf 1630343) (lf 17114325179) (lf 3162439) (lf 1144050653250650188)) (node (lf 7822230220957885309074) (lf 5436465223) (lf 9150287705672744402968) (lf 7674737322161552801800)) (node (lf 106113677910173) (lf 122610245066955) (lf 1008905279020367916) (lf 7305793449980110340134)) (node (lf 12953460911) (lf 16040911023) (lf 1008908578629353530) (lf 12953460911))) (node (node (lf 81605370723245044590002182) (lf 5033746499) (lf 1008889888475185176) (lf 119854284439642)) (node (lf 12416458905) (lf 62128917192777) (lf 9150449835259330035736) (lf 720657311219318804)) (node (lf 15235063971) (lf 6510329936) (lf 1117019159478976556) (lf 7305793463174249873470)) (node (lf 3557179428) (lf 1859763) (lf 9150593972437638709312) (lf 3557179428)))) (node (node (node (lf 1204357) (lf 1515673) (lf 17114579134) (lf 981894676641169480)) (node (lf 1543675923) (lf 12027628456416746422278) (lf 900825487650652224) (lf 828743704423596040)) (node (lf 88521223397525) (lf 46734747664404) (lf 9150620972045170425880) (lf 891795196571336726)) (node (lf 101166211170440) (lf 1892455) (lf 9150539922645040398388) (lf 101166211170440))) (node (node (lf 13221601413) (lf 104466155389082) (lf 3293467) (lf 116555749425228)) (node (lf 86321931657363) (lf 57729796874249) (lf 123154362826848) (lf 7305658325498614562824)) (node (lf 14966595743) (lf 1843353) (lf 954848890426392604) (lf 8191237162221244547104)) (node (lf 4228243499) (lf 66528037642313) (lf 9150449853951027707962) (lf 4228243499))) (node (node (lf 13490135177) (lf 4362584112) (lf 3285391) (lf 1008922872280514644)) (node (lf 10256524826167014998022) (lf 13893198023) (lf 6862999526919656341528) (lf 936823496263729160)) (node (lf 123705863938201) (lf 120410617757850) (lf 109956263641132) (lf 882798992432857130)) (node (lf 3959857203) (lf 62129454063665) (lf 1116994970223149114) (lf 3959857203))) (node (node (lf 1695889) (lf 13624729795) (lf 1143997877296545816) (lf 1035951066443448416)) (node (lf 85232590831888008332066826) (lf 114912791167120) (lf 8486403077401597247512) (lf 101165002719252)) (node (lf 8338730055520019054755) (lf 15101321425) (lf 8264979113515059462196) (lf 7674737355146901635140)) (node (lf 101716973625493) (lf 8121147495) (lf 1144019866924908608) (lf 101716973625493)))) (node (node (node (lf 1597575) (lf 16711622837) (lf 3211529) (lf 1008916274405441608)) (node (lf 10403094675) (lf 15503843527) (lf 954873081225707592) (lf 666607518621007880)) (node (lf 87971467575444) (lf 1827027) (lf 810733701544968220) (lf 7305793443383040573466)) (node (lf 12550758563) (lf 127008761233574) (lf 8486511179185817124916) (lf 12550758563))) (node (node (lf 1105927) (lf 35738356244511) (lf 3178789) (lf 1144037459110920268)) (node (lf 117110136283283) (lf 14698504387) (lf 7517011979) (lf 891813890416492552)) (node (lf 14966841503) (lf 15101239497) (lf 9150593952646429409308) (lf 7674755349754201849888)) (node (lf 12819243183) (lf 1663147) (lf 900822186766958650) (lf 12819243183))) (node (node (lf 352267) (lf 106115691389089) (lf 83571943604235) (lf 116555749556308)) (node (lf 1237139) (lf 1712209) (lf 9150395792063801491480) (lf 891789699013197836)) (node (lf 123708011454609) (lf 123710025195727) (lf 136347495530540) (lf 891820490707484740)) (node (lf 12148170899) (lf 62129386946608) (lf 7822320312737077985344) (lf 12148170899))) (node (node (lf 927837191354318982) (lf 15235375299) (lf 5100634123) (lf 9150621011627589025888)) (node (lf 120409073885339) (lf 6107603027) (lf 8486457120597125791768) (lf 891794097059708948)) (node (lf 12148056227) (lf 1859683) (lf 9150449850652492824628) (lf 8191291225207982391364)) (node (lf 12819259559) (lf 8121139304) (lf 954873077803089992) (lf 12819259559)))) (node (node (node (lf 872488965) (lf 34638576050203) (lf 3293453) (lf 1117002666804543560)) (node (lf 12013756563) (lf 57729259987013) (lf 1035937874518523976) (lf 675614717875765256)) (node (lf 2214846487) (lf 14161600663) (lf 9371756723147742019612) (lf 7674584212968361459744)) (node (lf 26941055082509) (lf 66527500755045) (lf 1035926877187637300) (lf 26941055082509))) (node (node (lf 581639) (lf 140200686117051) (lf 3309867) (lf 139646433263692)) (node (lf 117108525670533) (lf 43985633099844) (lf 6862891440528599253016) (lf 7305793433487435923464)) (node (lf 53330676293661) (lf 1794139) (lf 1144000075715608604) (lf 7674728330355460833316)) (node (lf 16040583343) (lf 1957999) (lf 1116994970222952506) (lf 16040583343))) (node (node (lf 80999653353768227677749252) (lf 106115624272032) (lf 810731504870522904) (lf 9150621005030519259220)) (node (lf 18143619768329) (lf 53331750395977) (lf 837753100285984792) (lf 6125039689778361270292)) (node (lf 2617548835) (lf 17114587343) (lf 123152013983788) (lf 999907981276201030)) (node (lf 12550824099) (lf 811091) (lf 1116998268757835840) (lf 12550824099))) (node (node (lf 3288473609) (lf 55530505183301) (lf 136347495268359) (lf 1144040757645852772)) (node (lf 981886983818403986) (lf 14295916691) (lf 9150566928849641881624) (lf 828750302432985110)) (node (lf 1324114368157466630) (lf 15504007331) (lf 900818888232075316) (lf 936857581124190278)) (node (lf 101167016493206) (lf 2089087) (lf 109958679593032) (lf 101167016493206))))) (node (node (node (node (lf 286739) (lf 12416622745) (lf 140203773386943) (lf 8486457146985404858440)) (node (lf 9731940489) (lf 109964384813188) (lf 1008905279020367883) (lf 9372063008604333998182)) (node (lf 18143888187405) (lf 14698569875) (lf 1116976278525476888) (lf 8191237156723686408214)) (node (lf 11879637157) (lf 57181383442468) (lf 954862083760619572) (lf 11879637157))) (node (node (lf 9463472261) (lf 102816351084699) (lf 3293463) (lf 1117002666804641864)) (node (lf 46731190542357) (lf 57729796874309) (lf 116554944118795) (lf 7305631303900850290696)) (node (lf 6375596055) (lf 1745049) (lf 9150485866255372320796) (lf 747685506053357600)) (node (lf 3288719399) (lf 66528037642341) (lf 9150620987438333214772) (lf 3288719399))) (node (node (lf 9739988966106397196292) (lf 9371810785588751483038) (lf 3227975) (lf 9150566961834990714964)) (node (lf 7822230218758660702340) (lf 6376005711) (lf 9371648634557661675544) (lf 8191246156226359771144)) (node (lf 123708011454623) (lf 122610245066907) (lf 1116991671687872556) (lf 7674737338654227218470)) (node (lf 12953460881) (lf 17114718415) (lf 9150593969139103825978) (lf 12953460881))) (node (node (lf 1187975) (lf 13624713411) (lf 83571944226840) (lf 1117012562409193562)) (node (lf 6789122479188201341064) (lf 53331750363153) (lf 900803493458673688) (lf 828753600833699860)) (node (lf 11476983971) (lf 6510329888) (lf 136347495825452) (lf 882809987549134910)) (node (lf 3557179412) (lf 1728691) (lf 1035933474257403968) (lf 3557179412)))) (node (node (node (lf 1597573) (lf 2039993) (lf 140203706269886) (lf 8486484168583169130568)) (node (lf 1812111379) (lf 12027736546106405347334) (lf 105562176782400) (lf 7305577260705321746440)) (node (lf 88521223397517) (lf 5704810516) (lf 1116976278525575192) (lf 936831192845123606)) (node (lf 101166882275464) (lf 57731273252903) (lf 9371900851529957670964) (lf 101166882275464))) (node (node (lf 11074183301) (lf 102816283967642) (lf 3178785) (lf 1117009263874179148)) (node (lf 99516071190675) (lf 936859236700815496) (lf 123152013983755) (lf 7305676339897124077576)) (node (lf 10671579287) (lf 2040009) (lf 9150539909450900865052) (lf 882793494874718240)) (node (lf 4228243495) (lf 1958091) (lf 900822185156345914) (lf 4228243495))) (node (node (lf 7379382255801213173892) (lf 4362584096) (lf 3252619) (lf 9150593983432754987092)) (node (lf 1252017190627065862) (lf 14966972619) (lf 810731502521712664) (lf 999873891047030792)) (node (lf 106113677893777) (lf 1826911) (lf 954873077803057196) (lf 7674737344151785357360)) (node (lf 1482931) (lf 62129789796432) (lf 9150620990736868098106) (lf 1482931))) (node (node (lf 1302663) (lf 14161600707) (lf 810733703893778460) (lf 123152819322976)) (node (lf 102815008792731) (lf 1008921229322158224) (lf 9150485864056349065240) (lf 7305793440084505690132)) (node (lf 1351717) (lf 15101321377) (lf 9150422829054728552500) (lf 8191246189211708604484)) (node (lf 101167217918116) (lf 8523800679) (lf 9150620994035402981440) (lf 101167217918116)))) (node (node (node (lf 1335443) (lf 12953526425) (lf 3227913) (lf 9150593976835685220424)) (node (lf 14161191059) (lf 8486430125394151096454) (lf 1008916276754251848) (lf 828744803935240200)) (node (lf 87971467575436) (lf 1728663) (lf 8486313007608072929308) (lf 882790196339834906)) (node (lf 102266259726498) (lf 130857387475110) (lf 1008905280094470196) (lf 102266259726498))) (node (node (lf 73735) (lf 69823350956091) (lf 3195173) (lf 126450683117644)) (node (lf 86321931657349) (lf 119860593516738) (lf 136347495727111) (lf 936849886690279432)) (node (lf 1318945) (lf 16711950549) (lf 1035913683048103964) (lf 936836690403262496)) (node (lf 16040468655) (lf 16040878283) (lf 8486403096093294919738) (lf 16040468655))) (node (node (lf 614411) (lf 106115288670369) (lf 9060319243) (lf 1117009263874310228)) (node (lf 1253401) (lf 62127843434573) (lf 9371756720948718764056) (lf 5903633724897170210836)) (node (lf 7084274890716363292816) (lf 140202833862875) (lf 1008922871206674476) (lf 936856486981271620)) (node (lf 1532083) (lf 974947) (lf 900825485301841984) (lf 1532083))) (node (node (lf 1140957193) (lf 8338874188302428700867) (lf 116553870049291) (lf 1117015860944175200)) (node (lf 120409073868947) (lf 1745107) (lf 954846691403137048) (lf 936830093333495828)) (node (lf 12148056197) (lf 6913040483) (lf 900818886621462580) (lf 936856481612562500)) (node (lf 12819161239) (lf 991350) (lf 981894675969966152) (lf 12819161239)))) (node (node (node (lf 1409359877) (lf 34088820293674) (lf 3162383) (lf 1144024264971419720)) (node (lf 14161240211) (lf 40136939708425) (lf 109960223391816) (lf 7305604282303086018568)) (node (lf 6375612447) (lf 122059885166742) (lf 7822257242551085383708) (lf 738678306798600224)) (node (lf 26391299309604) (lf 57731273498697) (lf 98963563511860) (lf 26391299309604))) (node (node (lf 1122439) (lf 12953575599) (lf 3178801) (lf 126451354222668)) (node (lf 117110136348821) (lf 43985633099788) (lf 702645111464624152) (lf 7674728314962298044424)) (node (lf 53328528744465) (lf 52232909840411) (lf 9150620974244193681436) (lf 7674737337554715590692)) (node (lf 1450033) (lf 69826572574823) (lf 8265096210403906191418) (lf 1450033))) (node (node (lf 85771571798148) (lf 106115624206496) (lf 900803497418096664) (lf 1117009263874408532)) (node (lf 18143619751945) (lf 62127843418185) (lf 837753101091291160) (lf 828750302298767380)) (node (lf 2885984291) (lf 9371954918371161129118) (lf 1117015860944044076) (lf 108864000032838)) (node (lf 12550824083) (lf 811059) (lf 8265096213702441074752) (lf 12550824083))) (node (node (lf 5435957257) (lf 55531042054213) (lf 900818886352863243) (lf 136347495825508)) (node (lf 981886983952621714) (lf 1794259) (lf 1008889886126374936) (lf 7305631311597431685142)) (node (lf 1368227) (lf 1859779) (lf 900818889037381684) (lf 999907975907491910)) (node (lf 104465954029718) (lf 69826438225983) (lf 1117002666804346952) (lf 104465954029718))))))
set_option maxRecDepth 524288 in
private def p13475 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19c3f7445788ae0aac14f875e88af1d54152875885cf1d6c14f8756836301cc033804505d61d6a01cc045007e12ec01c810d8d6a03b6156875e807300e415484bb05b20b9c14c8621008a010407680d7036204343f8870304a70374394410d80de019c022804300820054005815902b6043412a82870e061d143b280cd0e2906c60768039055a12ec02280410362036c38641b1897600e415681ab808a1bd2076c03909760b9c0d580ed055a0114020870d0dea039400f808d00921cca076c2ad0c4203b20d5c039055a188407180ed87f211aa01cc2dd097600fc02286c708ae0b64173846101ae038c072868f0d4e00fc02280410d32047404680430d5a01cc038806f007206c40d581af034e1b2c35786bb0d62101c129835f048e0cf411280ed0d3d118602284bb007e010c35680410d320b64173806f00ce1184353815902b6095435d8125035e033434f810f021a1a2c3478051011a033a230c2990c42011425d803f00821a6416e86c9054e1af43f8868f01b2118225dc2e5054218841fc84ba8fe3038c188833a8fdf03940ad47ed85ea0c2236fc06f00ce035c0ad86de8fd7011401f86b505421ae234ac045007e1a54150868e8d3b0114020803f0d3a0a8434c46df808200fc36f47e985460aa43aa44138826111401e46fd81520c3a11cc1cb04710fbe1f783bf08011b7e36c86df0d1a010401f869781b21a5a36fc0410db200fc35146d98dbe037406f86d88dbf1b7c06d86fc8e1f01cc03382ee8c7f08540634621841e0fea246c49708be0504246446f854a1c3a12fc23d04bd116e237845a8b0f075c1004347808601040e781fc84cf099c15b4275868e03fa081c30104ea0fa2076c1210122040c06c80ec83270fb41ec85290642196c1948621032618fa294c3c10859133e053830a897f0d643ee445d88ba133c25f80a90a51133e05280ab09e511762678515014e161a22dc45b08c602ac22e446f8fd211bc05484708fd3029c05284828fcf016c08547e587da0fca3f1c2f707d11f861d387988fbf0f741c4426d81a60cc41364207840e1e423eec243081909b617f834904da0c7a3edc38707af0f5c1fa47d984320fea3ebc117022a00ac03147d580b60b0a3e9c29107291f46051830a8f9f0f8c18f47cd85c20d923e5c15304c11f2614083848f8f08c421c47c585ea04b6054830a81170d441a1404f811604b403a40298052013a3e1c3ab074e18823e0c3a1074a0e7430d4421838209320bec2c5054610840be47bf805e031a0ddc1bb00e91ef604e80fe8f3b04ac03a403980721e72136c2cd04d91eee190832905091ee611d87b783ae08a23dac2b906c91ece1bb83868193025407c40c581920034062426d84da0a5a3d8c05100aa1ebe0b881a285170f7c1c442838506003c14542c180ae014414082c08f5b0be418947ab81a607ea3d4c0f50f47075c115416b82a209720b4c16902d60fa23cdc3eb07ed114e18583d907ed11460a0836a889f0b541b5444d85f20d22225c0f508930bfc1a5444783820682221c231049d110602b805108530b8415f4421884200da20ec2ff06910266097809901f1105e17f835306910f2620b83c884e30e04214426f84e209bc1f4403b883a00ea21dc1cf03dd106e20982c7083510e61ac840c885f0f1c204442b86ee0e22211c26905111076224817c882f0de41ca419b882e050a012c19b004909ae0e6821e82c7106c217415f816205d400d40ed819610ac029409b82c605e202ec017013607c40bc4049808e104c2118048804b00940af805d083a03b2134c26b04d20fa2216c35908110a3e209842301950a3617a819384f60c22066c1af0859012608e80cc806f00dc0244047806e011a076c0550325014e02980ec80bb014402e403d807a0a320bec03d051d00ee01d817c819700e406542bd85c20af220dc451083510ce2268432886f114c21b4297808a0a5a027c03f009d10a61bf801a884b01f4212417b825a0dbc0ac416185fe0d32091c1af0076048c0bd81610872113c220442788a210a20e2c1c500e910862228412883f08340fc406580ca107c2108451089e104c2238427051910b609180530f45109e0028048819b00dc06e80cc8837107c032423984620802003c037000d05ee10e8238800f00840234001806e0004225843b02f6001c001879a800300dc20d8427000110ae3cf842a81d7048c029823901d6110c225842c887b08dc126441d887a112c20e47a785ea0c2a3d2c1cd03cd088e0e682228f47024406744178862113c20b442580761e8a067c039019d10460e681e4819f01942108411084a033a3d1c01f008d1e860a88260889310ec22584488003011c00080ca8f3f113c212442388a2108a222c451088910be21781428f3b01942108411084a03323cdc0cb008e108c228841282c305840bd443f813203fa0e1c1c300ca10fc228841e88070fbc201479987d60fd23cbc2e506c91e560e382608f27034c0fe4791839e07c23c7c2f506851e360a0824e85e304f412742e98376065a036c2e900da0bc23c4c26d0f111e2e10881ee8c6f18dc3c5839b074e19023c5c643073a18fa31bc63b0c720e8431b416583a207ba0b1c16302ca0fa23c4c2cd056d059e0b3819685fb06140fe42fb85f60bf400d478787ee0f6c0f2478583820f523c1c1c1033d1e0616f82e50c65) (ReplayFast.packedGroup 6 0x7a023c2f30611005614c801500160a1a01cc039053200540058327050900e601c80dd053201cc033832d05dd00e60238039053201cc033801500160bac19c8284807300e400082a5053e03b4072872e8073001c06b8038808f000400380ed01ca035c01c82a3054a1cda01cc08d0091007e31086ca80030184022800105321d7c156810d0eb5000614c800700c2007c23380e5008e0114021803901b6023422a800104aa11841b7807b055a1d1c3a7877b084a049c147407b81b6011402180350e921df43a8877f034e01fc21281270835000601c8045008601ec3a4877d0ea21dac0d3807f000101ee0228043055a1d1c3a78769034e01f40004039808a010401c405f83820942023c25700e2019c0e4401f80c2011400f8733008a0a64156810d0e6100e638482ad0e19007e041803900c20ab402f800700f6007c02380ca80730d8401c40cb808a0104386408385ce01840038041008a1c2404680df009301ec00f804880bf0b9c0038067008a002c08081070106017c3694083800e040403082ad020e011406786d4808f04740234061808a00fc00382990d6a033435380e300c20434362406186c200fc02280410d32047404680d901961e7c21880670016020c0a18101020e018434540e3807e01140208699000e1ad406686a7023a023406c80cb0f3e10c414c870f0d8a020c01c81430202041c067868a80730d8c01c40cf80ce002c02f40cd808a00fc0208699011a0a64039806701f2033417586c4819b118401f804500821a6412a86bb024a010c35682570d62069c071808502b2033c06680510d3e043c345415985b20b6c25840f986e20a64190828901b9038e0728043008a00fc35680410d3201bc033801102f6055c0ac86c704ae09541b886b10d761b1404282c7019a1a7c2c380f8800f0a640398067000e0bac25680e301bb011401f80dd05421af206ec0dd0d860a6c366400781c612b4022803f000e06ac35e86a706e20a8636282a70d9106ae01f81ab0d4a0dc406e86c2835700fc14e81ab06e21aaa0d5c29d053600fc366419b808a010c1ca4007800e0d3c09b82e706e503761508744808f03740cd804681c70cdc155868f0832038c0d54419895a115a071c33700460aac154868f000e0a6402280410022002c071870d0efa049c387846706c21ccc03d80dd008e1064219814302020c84061446786e21c3a19bc68f095a011419b876d055a1dc219bc29900e6019c1758045095a1a3c3aa86ef01c60104381801100160dc439480dd0d22119c23583370c7d1a46256868f008a1dc222bc04508ad1a3e15282a3053e12b4176c29900e6019c1768776895b0a640398067002a002c256828506221a4415182a50d1e1bda348c03f053200540058285062201cc03386950d221a3e3dd82ea895b011401f82e7095a1bc437a868e895b0a64357436d808a01043e742e785320432076c299021a00fc07682e70de61ada173c0ed05461faa076c03f008a1ad4076875a84a704f41b541b182e207a2086c07300ce0bb2000c1250001001e08686930532011401f80150016001c129836d0d8e1b3c14e81b10d81094e349800704a60b9c14c84ad053600fc36186af86220a22256c253000e00fc34986cd05cf0a6401f801500160a8414e81b10d7d094e00386930532011401f801500161b1412982a703621af2129c007007e01143644007821a1a4c38a825306420a7c15582a904f20114003836d0efd001e02280410022002c173877b0e12038c1b780c701861cc40f6810100f6037408e80070e7d094e08686930e2a0114256836d04a6038c357875b0de70a943b046af808a0a8c0764253821a1c5434984ad06da0a6402280150016094c0d887e90ead094e349810d0e2a12b41b6836f0d5e094c190807b0532011402080110016031c06181ed02020a2438282a30e061bcc39d470580f60104382873d0de7047400346af8532011400a800b03621ca4151872a895b0a6400a800b095a1abc15181b10eea0dc439646af808a005400581b10edd12b6129804500820044005807b095a1dbc3ae870b0622038c08e80c7018607b408080070e8112b614c82a506421de4144c01500160a22003c19b000d094e14c8015001606c40228041095a0a8c3b7870306de094a256c4ad0eea1c141b780dd0e5512b61b683710e0e0374396410d821a1c5434986af0c4212cc14c807300ce00fc37984ad0d860a6c17786cc8de712cc14c803f0fe212b435c46af8532011400a800b05461abc22b81b186220a22086c10d0d2601140d886f3055a1abc22b46f38362043414c807300ce011417786f305521dc2379c0450ef906c638a86210966011401f84ad0d91043634981b10c420a64022803f0fe204320d8c6210d260a643f881b087b70f6c0f34693808a00fc349868f0de61bc437ac2ad0de91bce34987150de51be617b83128de7011437986f506da188425684b28d270a6403980670d260a8c15286f70df20db41774693807e1d9434944ad875612b23b2c03f0eca0db43f74765807e1d943f7c6950d211d9614c870e8e2b0d8438a4745853a1afa38ac03906c91b2e235846707f11abe35782990c4201cc03387f10d960a7c17787768d970114039806705de1df2357c29905560a94310807300ce01143f882ef0ed9119e1d584668977114c254446180de)) (q (ReplayFast.packedGroup 6 0x1fc01b436f86de0c7a28bc1ef0f2200bc061417d82fa17aa27dc5e10a4602ac2ba44c1835613ea03dc07b0cf50d8e260852b0152145a0d5c1ab06c6147208ec1410239063e0c2818e8e8b05bc21d474188a6028c39e473f80b602ac085473d840a1e4239dc0a507b51cde1a787dc8e5f06141ca83e503f10e461bc83908e5b140417084f08e2b1c542c647298b4a16741d0859e8e2b0a042c1470f89aa05c4283470d8a5e02a428d470b8a1a02a42d3470986f206140404015802a0d22383c1710fb51b561bc829107230f041c846a987820372169c6d50035013e169804e810f0f04204408187820e4a03ec07d010202143544027804e021a21dc205087501de03b803682d305a41744287880e0e6200cc00d00320a1a0edc37b03b61e4a382c29105b11c0e0e9801b015e07c21bdc37b05260e5237cc35b059e0ada37bc18506f20e4a37ac2030f211bce101843a883b0d6c20e44b386ce0d3c25a824e85930c6c0b442658592099401e44a582e202e2242c1cd04411196022804105fe1bca15fc6f108ca0c8c15f4465894a121431084b3057e0cc420184648de70d6c18f46f1840a0d1a06cc0db01b21aaa377c04300820f940fe4201808a010c020839507ca0802233c46704a1133e05281e6836f0bd4267404f836e013a36cc05507310f9e1f381fa8dab076c0d34087810e018a351c151023502860ef82fb0142006a094c12901fd1a5e01880c68903006c078848088930d4c224468d8db21a8c34b868c84d7066413541b381fe045a0cbc1b3032d1b4e0e881f084e709cc15b412b846207ea047c1ad043a023a070c1cf07d1028605980f101420454070812a8d9f1704208858c848f178411b85c080d701ac03482468d9b0f940f741d58162006a0e9c1d303aa006a0edc1d903b50c5e18b83e883b7076c00d46cb85ba0b0a364c0d303fd1b1e11b821e812b025408b46c5846e057a2d2c39d074e16920c5c56502e2169a014c18f0052062a361c39f0d091b0635281ee8327064c1fb46b185021ac235fc23d08711af61a9844a8d77159c0b885a88d6b0d6412b46b184fe17fa075c28104fe17da047c08f01d51abe1f4800786f6001a356c20d05df034c177468b82e207a40f280a307be1a2c18946a582ea05dc00d469f82de1e2a27ec35109f90e0e3c387ed07060fe21aec35d08111a7617084508d37108432f4699850209fc2fe457b865e15ea34ac0e902290f661ec834284ef0b841b5426984de040c180826906f609da349c0a902191a4605481e88d1f070424a468b84f20e2231fc17103c917b610a83fa8b930ef41a784088b0f070423a824d077a08c420540ed830a0814076453d86020fa226bc14106cd131e1a784b584621032258c089095f00b408c44ad85ba11421e8c1c107a1129e1df83d0894702a40f3449b85fe0fa224bc20d0f2512560a082508113045408c808900c5122e1fb83d90611022e17a808a890f0d6c2254295852a0e6222fc00108bd11fe0ef8228825711fc115812b0229120611581df83ba077c00d447f822a0464044815a883310640f2447b87be07921afc1c106bd11e60eb8245045510060eb824504510f2e20083cb06c90ffe1ff83d288ef070419b447583820f4a237c2e104a5119e0ce81e888c30d441f7440586a2101207dc0fb012a08ba22bc1d70fc50f6e1ed83f6886702942194455841a106a220c79b0bd90bbe0c282ee88670c9c2834033806600bc18944318296046a145c28b03c9109617a841f85020c2220dc18501d910660e58228880702a4229437d85020c3207dc1d701f50d8e05384d686bf09440d2810703d10cde09e825085df075c0fe42ed830a107a175c3ed07ed0b9e3cd853c85b706141cc42d9830a0e52163c0ab08a50b0616e836a81f708bc114813101f50afe0008496854b04ec1b542a187560fe214fc20903fd0a7600084a085370c0400d429981d20462147c0ab0f490a261d087e4850b08f42064275848a103a12bc2450819095609e810a840f0ddc1cd83848373075c1f441ab815602a426341a786060fa20d1c30301aa0c7a0bec2370b9905ee055830a82cf1504055865e82bf0efc20141598156079a0a1c0ab03d1049e09e811d846e093a087c0010929043618583e103cd024e0bb815e80bb024c02e40f9873a1f92072c07f02f9037e1ce87c281730e6c3d94039826600e202bc0b9040d01560dc816680a3015c25a80df08f605c40288055034611ea02bc0df01f2015c220810c80af037c07c8321021e047402b80510652039424d411d858203e2087c05100aa11dc3d784a6821b014402a84790f5e12ba07cc4a30f6211d2076c1d703f1037e240805700a2037c23f848b01cb0b7c15f40df81be1202071c3a707f1037e02b8051057e122c24082e10652121a06ec2430815033e1f28394819b0f9c0fe40cb85a604d4203835e813f0d6c224408d874e0e842e4408387520e8c1d6867a80f71974140864080c30e6c1d483a70c45012630e87c10c3100e604f8274803f0be41a5401582660322003c37d003500061738041000e00fc000869d0d350006000800700820a8c23740078002001c14f82a3054a00541764007802a00e40038001053200fc00f80d900c201ec16a8371009101ee00a80dc8093012414e86a480c3028c14c86210df20cea024c03f0d9a119c355401f8072) (ReplayFast.packedGroup 6 0xf041dd403d8092010402182810e9a00f438b8071043a1d9c20383bb06ea0e12038c5bb0fca16da037c16900c9019e1e0840a80cb0ec420540538bfe1f942fd40458c1a1804308860f01d6081a021c60b0fca181a020c0490c3a1f9430c403f8502081a01ec7790ee60cfc38b403b877208ba01bc60b0d62187201ac00104e1008e057801c80430d5c204401d80021b02009c00102ea1a941bf8306802306440d0400b8252046a004c00101760752002c3790db20eea000c00104121bc40058043007e004c0bc818c8007054c12e40018002043c061807105d611a2000c0cb0652123c15f8141089e01fc24782bf028201bc087806702b6008c0658071008a00fc19180010d4e1aac1c784a9061e02a43788488800301fc24782bf028201bc087806702b601040538101000201cc02280db0012000c21a8437088a109c20a801d000a1b8c398872b0da2099408887350e22099c090809100a500160658323021e03340008045002200dc0028021006a1b8408b871a806b0b1401e40098082036c0658323091e0afc0a0806f021e019c0ad802301860004022803f006a004400581e1018e093c12884530dc21b8c09281af00fa116416280648007010406d80cb0646123c15f814100de043c033815b00460334000801102ae00ec004800302ba025c37181170e3900ee01182bf00de043c033815b091e050406583230082036c0ab80cd0022039407c81170dc60b1411c803a81f31c74162803b071e1c7a01dc0010075039601182bf00de043c033815b091e050406583230082036c0ab80c3004205cc07c80e508a1055e0618071021e033402280110dc2045c399871b02ba00840b9839d097501fe0658045007e0aba011c041021e0004247806f00ce0114021803f050e0afc0ad81410e461a8406d86dd02ae1c9403f87210046098a03fc06f021e019c0ad8043007e1a84022872301860334000801106221a5c393811703c21c64010807f01ca025c20a839d001210dc0b94157889e0afa06cc33d056d014e19e80528083123c065815701b201c4065810f00de019c020801100160c8c19486f10952056c063848901521b5a06cc2eb0187032c191810f00e2032c100829d08d6123c0378067008a010c01f80c302ae0a1c0ad819b01b61a9c350838f01b10a1e19480ca84030cbc25c40c381960cbc06180cb021e123c23581578282055a061c0cb0186055e19482be818701bc087806706c2056c06680430022002c0ab80c30db9055e087806f00ce0d840ad80cd008a0044005815701861b820abc06f021e019c1b0815b019a0044005838f0dca030e10280c6814f032c038810f091e01bc0338045008600440058157065e0c8c19480c3057e0a1c09e8201097211ac25580a70dba1b8411cc38f0dc9080610080cb06520afc2478287027a0c8c087804300820c7c2318483099e08e4127431f850e01c416382eb09110a1e0658323065e043c23884730402116c2294201840a03320cdc0450086010437d86ff071e1c02065c07100021274310800105d61282038c071050e01c4087848f065e066c194846b06da0afc1a784d680e3010c0228397000201c41ca820101961262100c31f008601141cb839501970ca4232836d0196080218fc00101c6127a038c043008a0e5c039807107910a7610780cc850f188414e410f841a033618f810f07f60cc40228043008211ac06683f707d60fb4236846903fe1bbc143431f868e035c087801100160c7c06383290dbd0c7e191810e819b01140218041019a0c7a087c49308be028c1fd829d091a114c087448d891e00041908327091a1242249c48f026e12460208043088607fa22fc041007e039c346845e891f12443108493091e0fe2295c37907820e62247c3a7091d0abe13c82ae895f06541174031806212ba28fc2310825134e33383510ce10b3e1a282cf04e508a6295822901fd133614082c285a714f4169430787d20c1c182801a898f05c420844c38ace15a40af85648407146426180ab09a5013e3ee82430406013a260c0d3041a07ea131c263012d0d9e0a0878d098e0d9a0d5c1ab098214c4052858e887f147c21f84cc8a3f0294053856a897b12f438680a7014a163225ec4f9098a02ac26a44a387ca0e4a083c27b05ba0c3c1b58107058511ee0e684a2887f10fc28f80a9097910fe05580a509b507d629c859f0caa0b1c33f40fd87ca0e4c0fa840a813b027407e408186f211ea03fc2ad00fd01de1bc8080803b007403b412f825e10fa02ec00d00b918b617a87ed0f6a0d02315c2090825053e0e3814f04c1162e170873706c90d0e17a87a706861626051869489eb02ac08444d182e21eca23dc3c100aa0eea0dec3bf037905b60ca816c88470ddc3e44413809e10321d2c2e107a90d8e23d838685470ea41d3862a85371a64304827d0c59013e12e825b009e102a0f6c0310845045e0f687be822b0d8c08a80a70156134208ac4f5014a162204bc2a3058a104a015c11700560452041c0970535005600a816080930124041858b07560e9433c458b810619fc04186c2879f0b841e7402f8de600bc37a452d8ea61d2c10e87128a3314b405380a90a3114b629680a50b151d1e2b3855f05c21552295c1d70f7914761bf853c837b0e6c1e740df837a1e72024c04901be018431342a3854600da03fc021006f))) (q (q (ReplayFast.packedGroup 6 0x10ec051804f017e01742b0865300d600e433e83eb06020c2c17a83cb0cc60d3c081834880d7140c34785e680bb06141bd405380a60e8403981290215012e0c280d3018e02dc02580e680a7014c1d083f100ba0124046859d00d6140c3d280a9022101ae1f88331009101763848053075a0174106806f0f36168c28486930646196202ec053075a01ac037805d01b501be1f8806f01ca175c08e84ea81b70a44397406b830a014c36483ad07e20464026818f00d606d40e4405380a60e8406d405380a60e841f8820d0252012408b859c82530eb41f8807781020462029c3a107e201dc024859d00a6045e281840302230c8c32940538742014a03bc2ef0836091402ec23108821e3408b400780ee017433783a10cda04940038110824b08ec104841a8223164c1d0866d02220834299873b09fd04462f1841b046210842ae405d80ba14e403b8111024a167c003c205000d0496092820d0e761412092c41b046208ec17885e880bb01dc1d0805d0a6e049410283ad0a4a14543c383db03c604a2092c41b048a0b9a02ec077074201741028007024a00e40854125824a158202ec0770742017406dc23b041201cc20d810a80bb01dc1d0805d0b3a04b410680da825b014c06dc73b0a05014e0eb879b00a619f202ec05d041a036c2b9873b09c5017603b841b04620eb404082f10bad001e0b2817703ae06140fe805d003a001c1378394825314540f3833106461172092c4770bcd04860e78205088607e208bc79b0a1101de1f880770092045c1d681198f36039208bc70901f9043e30a83ad0cdd01de03b80fd01020e84085c79b0cf903f63cd868081bb070421e4081830a0de43e94077864601dc06e8039078202041d0810b0ca5020629c8655058e167a03bc10f022e01dc1c883c106f202043c48087068a03f41f4411782220e842f380db0a6d04461758678821f19bc1d087090cd9042e229833108b903e618080ca81db05543ca40eb86f21f8a072c0050c3e0a8c31440e387860f1402240df88ce042a066c2430416033206dc337079a094a005c00b02310016039800480870de422b400580860c9400240438086037c06d83f90bb6189c27785ff0d3a185a06fc327000901be03785ba81b70c84002c073000902be0e380ae8003000416940cd8002104a041c0010105001e00080068197000435740c78002076a061c00101bd02be00081c4814f000423f40a180021c0a04bc0010901024e00080a0812300040e9407f8002077a03ac0010375013e0008092808b000403a401b8002006a01ec00105f5001600285d5012e01140274005807a00140eb824504ae083c03f4053848a1eaa020c61b00be154201ec097007a0244020803d012e024402986270bfe149c237861680a7038c053403d812e001424380af007a189c2ff80370c2e184c17082f5040e13343118059061a028c14c8052807b001424380e30bfa184401e8383009215fc12280ec815f0014243861d0c3618542fc860d000a0a243168619069e0f0413a40978d6a0012048c61b0bae1854292846f0bf100163108004808b180c2598333028213a2002c091000a011430440058122025c0028627014f0a6c2454005800a038c2ff80370c2e0af4158841c8083174c2ed80410079025e04b81930c4d025e04880e3000a0d5c01b8207010e188a048c61b0c0a00142fc80970bae02442c58614812f17e430e80970afa100c275835b010e09b204bc61b012e1854170827704a60504292805709d5025e30d8357012e021c024409780420ef41e8855081230d5c3ee407f863207ea03ec17106c501ce00082430c5501be2da83a70b71013e3048605008b038c30540438e120122020c5d9074e176a01cc001009d00160028043008217d401c85f705ea025a020c043000a00e4022807d00de175430286070c1203a410c8001017205bc020851f044101be03e8605000a00e430386090736180402280e90a9e01bc1e883e1077a01cc205407d800a00e403e82810122109403ec07d008501ce1188220808b001401c80730b5d00e60438379007204cc3de83e88087010c02240538f1e0d3c0434045809201140294041839607340f78578807b0f5c3e44005807a029c02080870782019c038800505920ba2020c03d00820bcc03f80970be901fe020803d014e01fc1d880ae80df0e6c1038587057201ba057c315081101ce2da80730b61010601e83e300820f04057808107320c6c04340af87c61e2416d4043872201dc3c480808083012402980490082010a053c273059e10ba020c03d05e6107c02040978bf217ec2fe80b902de025c2bb8333025a139a04bc2150fa207ca039c28100e616e203ec07d0c19024630882070c1d00f6310803c80df0f442e48340807b00f43c4806f0bfe17f42fc83a707e60fb41c885fa80df00f43c48391008b01140248043084a010201ec06f00e200f403f85f70bfa17d42a685fb05ea02442e985f90bea0c2c05180b902de05c410c81f30aed02462fc839b07a202e41de816f02e20eec048857680ff01c4022807100fe1094304854f012e17540008607017205c40278578812f01c4303839b0382161c10382bb034a0f440b78171077a15e41dd8091842a1b3203fc60500fb0bd42f683330afa04b42754073840e16da01ec06f00e201240298071050600f4022407186f2) (ReplayFast.packedGroup 6 0x1540a38209006e000c000816b0642031425f832b01ee092404c83b5075e096c19480770162032402480530ec501ae02486ec80ab082412e40038412000c20b8209065601740b5800101ee092419080c500aa0f940ec809d04b609740cb814707760ca4071807700921d0c035875280ab0004104816b0642031420b80f7049207ec0fc812f00aa01de0c2832b00020ca402486ed0a5a01dc04740f78412075c3dc823b03f60ecc18b40f389fa144203ac13500e9039631080a10c4d0386107841a81a318540a085d6819f05c421540c98dce1bac36d81230dd1030e22e81ab0fc20392060c70f0995023e3a9874b0dda023c389406b8e26048c3a5405381ca06ac1df8114809f1cb4287402d82a2053c0358053009e00b205ec52b010e01c414986f881771974055853e816b15640558512806302f4018831281630de40e380af015b038c14a404f8f4201ac02780ae80d7090403540978b520e6c2d3404d809a06140c780c3038e025a053c39f01f9027e32282810cc1025e1bc80968137038433b810b0c4d013e17f804e812f06140718392812b066410f406f83ae01ba006c00d01e602b404440838f4a162424240358106025a016c035005a03fa046c171033d020e0ca80a680f7000404d4077820210fa037c17f02d9012e0eb84c0806f082c001402d80de00b201ac1510fad00be18a8372805b054404a81b280530de41f48087059e01c200bc113044a102a009c6710a7604f42f540018002073c102818503fa09a4067400b875203f2002c00b005a12c2000c001039e1cf421d80bb016205d403b4001800a0744102816502ee05d40008017002603dc11783b902c1005e102800502ca05d436981770106074407d83b307d100162f6802f0e7a028c00280a100521d1400b402f839e1cf43f180b5018200d2011c103006d005e088809f00f602e400e401582fa1a0a002c205039e147439e80230bda032405080050e7a028c01481cf023a005c00a849a802f005c046802f0736041a002c323040a03241fd8005039e147410280a101a21f8c1c0804a820f0484094810f0f090346141806d0092040c3bb8781021e1504083864281930ca41028321039e14740488359052e0cb40d180d0803b0074321409f87120f741bb830d0cb9005617f835b013e00540648131076e103a08ec11d0a9504a62aa85650ab200fc2b1411d8a46177408e87e68097012c3c84063877e0f42016c02d00c5035606a811d028214d2090c7a7061e0a04318411d89ca035429140698a1e1084272403980721312031c00b00c601a407f411981ea0c1415a834c821f193c32f82e10c5d040e081810f0cad04462e6867f0bd61a0c362867a821f09ec13f863a820709f413f862e81c31e0408840d5827604e42f240398a0204f42724029807200a2048c3c706b900a60148331001100a60148329001100a637a86f302ea05dc01480b103d601de01a80008053084408c80d106061bcc0f5807703fa061c0fd83fb030a098407081370462028c01480070c6e130c08182770fce1502014c0d5021e00a404882770239043e3cc80910cfa0a2434040d5821e0354014410f86ea1e6432886730f9218d2081c67701ab193c3198671007e19d2046c6670f4e195a017c53f0a1a19740db86688053190c33f86850846197a00ec2810cbd005e2a0865f0cd606dc287400984220024379802f039e06240fe80d502ea023400e40098422005c0e7851d0011005e10881cf002e048401481fd0dea098425f832b030a0c840f683710206043a014c25b04c205543e581f70051048600b821106420cb40e786f300ee061c0fe401784220fec08c81cf005e1bcc0ba800106fe005c19d4119839e00bc37a87e3016a00d2087c049021e1f9408c4107820e19da08ec63b0f3218f208cc7990c49045e1bc80f9834e03e400d41118c4e17fc1708616821f189c30586230c3a00fc2ff41038206043c15682a70d65043e35c82a90eb1042e16e864282071d8435b82ab0ead03f613f830907ba0e12072c2030a3213da063c0c70b35036e002861e81a3073c28b40cf81aa0072048c37507ca1a7c1c340178426024400b40a1800e0fe204ac151012a1a8a00bc0a1002e0072004c0cf02ee05d400440cf83de07cc05d80908013002404881f0818f15b411b85708187082c12080d103fd02361bf800080ef035428b406f801a018a035c14504b9012e060806e800f012c00383f100920e741d3806b0646196a035c3a7073a0cc428584030e821692025c3f1000e0eac03b400787e2001c061808d000e012c196850501fa14e40c283f1064210e412185e9027204840fa404b811a001c03583210b3e1954025850501521e9c23d86650d7a172a025c20d029a012a046c08d075a0fc408c40c386520122046c329000d01be05a801a80bb055410481c704b1014e11d825c809f0d541598348800f001c027866f021e0e84336818500d6164c382832307ca192424b840309fd013e003805300ba073c39e843b0146013c05f86550f361e9c340866502061072035c73d087606141bd804e80bb014c2cf83f100ba0124198850507e2012420183230ca90176029859f00ba01cc07e405d80a6001c2f4805d0a0a100c32a83230c3612b431c405d830a083402586c90f26052425180cf05a2030a029c00700a6015c0e783a10e7a)) (q (ReplayFast.packedGroup 6 0xc4c00280c30cfd015e039868280a3158c08085eb00ae009c2d08683039a104402880950499009e1fe85630436015c2d081cd0822009c2f5801500ee0932013c0570b4208343d280a3029610c401380d3013102de05b8563084219fa05bc24907fa005433880b701c20c9c26b850681c308c412483fd002a075c11580e90f52013c33880b70f1e195a06fc35107b2101206bc32d0a0d00be35e804f0cfe17ac07780f101d2158c21081c1002e08c4341805f026e075c11483b308ae0fa432b802f0f1e0b541ff40c385f21f341a7844d05620af413c8313017f028c05f87a50b41014606b85630c7617ac11a8233046212dc20583bd0cfe017c23a80c305c60b5c02840c38382030a06dc4770bd5031632b80010d26168205dc7a50b9902de1b0834f0896134a059c53b014a02ac28383390cad025e24280798002168200bc0170d7e0a1411e867108160d3c33f83bd00f218ea00bc67f08f217ac00080970b4203a431d82e1016617342008191044a089c2b1851d00be11d42238035026e05041de80590a0e02dc00b40b385c201ac24240978ce210e411884210ac5022e045832301b5022e00085a10d260cc4283407b8142197a00cc7cd079e0e9416581a9003101de0cc86c6806700cc03d40198f9a09dc03b811f01650016141801906220012027c621014200042c886310cce156c0b881e507be0e2413e8281009e0022042c27d066a002203ec2df0011014e0298108808b0a040224077810a04fc1b540238142008a030c0a10be101061cd80c4801318840508097001203940208553011605c407280090bb61044210819f00ee16ea004c5530012160405d804100121604072855300fa049403040bb817616ea06dc0e101be13cc04680a101b6195a070c0a10656195a06fc0a10666195a06dc3670fb2012a060c1dd095d01a62e681710add012e31080a10bc1012603480db009208c432f85e1011a070424a800700960004060858c80d3036c34d85e0809310b41de80db0bc20ca43058529009201a432f40db8002163407b80c18d9e05c432b405180a2058a059c0510385026e03682830136008c3ab40998d1a039c003407985c20da409b83d3037e097a027c3230c8d00de050800680431a0c0108670800f141c0038511006e01cc272400789e2000404c84cb0182143c00384c500f213bc0f483230979001e059800101320304280804f000e13e400fc2810515001e080850f07fa000404c8365069e03cc225801f000d02ce01b800309c901a61d183d0806f000404c850f016600dc12484cb018201a403b87828167000404c80c10821016e2c1851b00b6151a03fc0b300fe12bc00d40518002014206ac0a1009100e606a803881a3028404d40c987360e7c07240c7800202c2062c3a700910136105804c81870b84035824c800f137426f8037065e0c94003800b09b500de05084e0800f039401b84ef000e00dc1fc84ee806f13240008099018613640eb8041041e05c405c84ed06f200dc17e831d0371030e26480bb882205c4020406f870201ba058c0a10b51022e2ed81c10aa5010602085d701621f6430e40418176185412480db018a075c061804101a204f427585250f5208ac30680e901160c9c30240c58b6a036c11b8249049e1e6c068861d066613aa061c23101b60394127815f0c32030c35684ea8187092406880bb81620cac30e40b18f36036a053c0a10b3215ec0508599064a02342c980b1014e1652058c7090162165c2b880a10b32151410784210462106c06340b181421f642cc40af82e20d7a056c0a10b8e0cbc2e180ad0b8e0a842d940ad8b66170c2e283a9064a03f4046402186ae008417f83af0691027626585470152156203cc2df04fa1f52012c0a501bd007e22682b1003e03a417c84f104ee0af411182790626121421480a3035a01e401281e88133028431084d4812f00042c0408f8a9215a411b854a805b1ca4016408d8aae02342ef808f0c9e001c1fa879907da1944354864a811f02343ec85de811b023c2df80970c9a07040008585049a08c4070864b011a192204bc64f000e00042c287070c91023e047841102e21922047c0010b0902361cd836302e2155a041c1670b51014e11880e90f45012602985cf009217bc3428565038219ec00085a7031602341268077832208c420c405580aa093a035c231081a102c1a783bd06d2092c1e940538002014a02ec7c70841015609b808280a7169c208818b0cf50126024868500a6188c02a83270cb90156005867a80a70cc4024c04900a603dc3d285ce80a7015433a80a30dea1c2c32e83230c46014c34387dd069e0172029c0a30dea1c2c32e83230c46015433a80530cd20d4402ec36505ba1902029c0550cea028c37a870b0cba1eb413c864100a6016419186cb0c45014e02a864101461bd4385865d0cea014c08d813706460b04311405581461bd438583210cb9014e00085a701ee173c0e6853f03ce02ec05283270a19012600085a6808b1f7c1be402d812e1682001c2090002000c1218241065a0cac02281c7015e00b402e832100a501160018241047e0124022805500bb0de40c280ac80ab08240018243065a00043d083210656014e0628053018612f2029c32900d5012610480ec806f0de416c400380ba08240018055028e00dc14f83e706de060c1668044806f) (q (ReplayFast.packedGroup 6 0x340518323064e010c06a80f7025200e4018800906d50036192803b0642001419183270002048c01b803d0042039c0558009008e004c03b8411001a037a023c037054a031201ec2f7062609e41918321000a00ec0918001007a029c004800501ae0b0c1d2819d071500f617b810a8077001417b80b30002043a01ac4c7000900b606b80b1004200d406a802d013e108c10380a7010a02ea01ac0b100420704294803507a60ef437b403580c6029a015c03700021f1406180630229007600387ec801f003c07a803b023206e2007c001008e007400780f7000a004c01480350122012406c803d01aa021c03880670daa01d4112833b029200aa01ec0cf007e037c05c40358026001407b802901c20de43828005004600d41ef8389024a0e1201ac03d01c100a617b80da803b011c00e837900de00a403e8035046203e40d380cb01d603040c082f3023203a43e9808d00460c2203ec06f04d20072014c06f003a00a40ca811680df03dc0e58001003a004c002803d80fa03c200ec03d02de001406a837701720e1c1c480c90646007201ec06f01ee000406a804700260014086803d012600c408780b9013e037a087c68b01610436000800501aa0ddc08680ff003a0e22086c0f701aa011c00280130082134406180d70382043a070c0d50126033c0e080b9008205c409340cf81620074067409f838201041d24063822202c2023c0030002011c009800500c603541bc807d01ae0cb40408457006e008c37e80e080fb0de404f80b10186020403e409f82e20a2c382810080c700141c6809300c605c414580b906420072023c001008e01440458005002605c41b1828b02460cd404f40f181ae037c0f240db86461a2c05880c300fb01f40e0812307a9018e05880d5005a018a04ec0010185004e009800100420cb4190809d00cb043405b401381ee036c02380a501e2004a023c401048a0192009c099015602cc12481d7008e004c23080eb01a9011e04c8005016602dc14081bd01aa0de402381b880770f8c1f2803b0241024e0528061094a030a018c09701561294053401381ea004c09080c10062047c0494129816606c4058412780a2129c058407d816201f406b4125824603fa02dc0210162108401080b10382016c0d081910462103402882370f6e02fa027c119002a013a004c2e50011048e1d48008809f0d2c0274121869a013a08fc2b5009d04761a9804e81eb03d4027411985fe013a08ac451006d044e198803682230b8406b410f80820e94053410b8d160012084c0010031041e00080508207035c26880da820309f400440df81ae05c406d408d811a037c03f40a181c21a4c06b400581420012034c0a100d10126050804880b7028402d409b8142026a04ec0a1013900e60508038811f028404740838142020a04fc0a1013d03fe05086ba816b028405a40fd8142059a07dc0a10e290076050801c81e7028425e40f181421d1a077c0a109f503b6050824681cf028423e40e5814216b2071c0a10bc90386050862e81b702842aa40d78142160a066c0a10c8503160508512818702842ba40bf814215ba05dc0a10b1902de0508558816702842b340ab8142157a052c0a10a9502660508568812f028433b4095814217ca045c0a10d110226050864480ff02843304079814216f203bc0a10a91015e05085d080a702842e04051814216aa017c0a10a45009e0508520804b02842a140218142151a00cc0a10a35005e050852e8017002c004401586b6013a009c2f9009d003617084510031001e13d8008800b00140098076800b005c00380050ce2004c2f58683018a005400684d306460084004401580f2005c0038015004d005e00a85cd00f2073400b8331000a1a0c26980090ce200863cb867e802f008429d832700fd005600980f70bd5004e03c8005002a013c009865705ea005c0bd853a8027158c00b853b04920094338801308660222012c0170a76158c01283390a0d009609c8024802f005c0028683016e19fc2b181c10492093411881d7005e08aa00bc0050b9a09240288682800b022c00380010b42005c29d80a5000a17ac09c8053002e022c00380010b42009e29d80a50175005e01380170b99009e01383fd0642015a013c08b000e19c400085a1000a17ac010804f0f8a009c32b408b864e0cb400280010b42195c045853b002602ac27a87a501d211e42e6408b8cae18ec010804f051a022c004408988ce0952002c0cd011214ec00b85cd000a12fc33840898002001c2d080a50002168407b80ba802b008429d8089002a04e406b401580f2005404480210a760254029c053049d025601080b2811319c401082490a76158c06d867e80ff056432b4015849200542e6868300fe19c422480e9012d01fe01081270a75008600685eb00021684010868300fe173400a805480430ff42438021000a173203fc00d0bd61af405b401b846e0152006c0950ce200142e680f50232030403f814b001a00ac00d407f800e031417c80990b9a03d40188089023201fa04cc0050ce102561248077800617aa02bc6830cae0d8401080570bd6013c3ee834f02a20d0a02bc68304921f1c00085a100aa17aa028c5eb0ac6086c0be824d000216841358410800b00140288507018a17ac013c63b095a0c8c00440058c76086c02b80270a0e031405f82f70646) (ReplayFast.packedGroup 5 0x18840048001000e004400280fb001a035410480030102026a003c007002e01dc07b8010800f006400b8015015a004c029800b004e01e4007873f000e04ec0894017802e00d405b401780160a3c01a80c4801f02b417080788017003c0058017003600dc348841100a5006e0098005017203540268010802f004c002812306c5002e007800502e201dc00980b708f600dc198800a802b000c00840138022000403d80cd0162008c37e8037042e000c198809a8023004c00880c701fa1e9400c80568023004400d80130039004600980150036104400b81430022009a00ac015002e004c00d801903c2007c147806900ed007e012802701ba031200bc01b0026005c05b80af0009006e0098109013a0004009805b069e008400a805107de0354210805f01ba08c409c80bf08aa00da009c01b002a004c04a807f011202640e0805f026e007c0d280590236028c0228004803f005400980990052041a009c0010056007c009801500ee008404780548057029400fc019003e027401a80e4803f003c00d802b0382093411b80ed00f20704126823703c20014034801e8057006c00780dd0055006e00d80150115006e0638061001e006c02b402b800202fa00ec04b005e0a3c00c80e4802b01cc00480150002028400e40238502001200ac023006600c401681cd03ce005417080050c7e01ac02a80b4804700cc0168411000a05c4052401d806e0cc4018836101a201b400a80050506008c0918776802b000401980b1003a013c00a80e9096a121200ec031019a002403d801d066200aa018c033000200e40588097001201ec19680310f4900e601c803b000602ac00284a50d52035201dc0010006029a01cc039005b0004061802d000900e601c80ab01c600140b884a50f0603540c88185017900e600080050a52035402084a50206081c01f8101066a02da019c01900e6000405f803300ae01dc05680e50382125401b800501ca108411880ad00f218fc04f81cb05d900ce03b8057000601740724031815200da00cc00f0023006400881e10012020c019401981ee00640eb801103c200c4019c01103d2006401480108063002407980ef01a608340958420805305c40024007800e1f5200cc009002202d40324011800203dc00480c300b60d3c05d8019004202c423b81c10842017c0538231023a1e3c0748105002208b2006c3770712081c07f400980020c940048005001a028c019803100520082018c1b1006100ce00282f7064200e4191820900da03443ab80330202037c39c403986220032018c7a500ed0026190800f000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13475 : (runProg 5 (evenMask 217) (s13475,get4 s13475 0) p13475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s13475 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u91 Z1393 91) u123 123),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5664⟩,⟨(R u7 Z342 7),Z1729,(R Z4271 u102 102),(R (R Z5861 u114 114) u120 120)⟩,⟨Z652,(R u121 (R u107 Z2123 107) 121),Z4887,(R Z7200 u116 116)⟩,⟨(R u84 Z947 84),(R u121 (R u117 Z2551 117) 121),Z5361,(R u84 Z947 84)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3385,(R Z5699 u120 120)⟩,⟨Z436,Z1824,Z4506,Z6780⟩,⟨(R u7 Z716 7),(R u108 (R u107 Z2269 107) 108),Z4977,Z7415⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2671,(R Z5406 u114 114),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u91 Z1585 91),Z3609,(R Z5745 u102 102)⟩,⟨Z486,(R (R (R Z1949 u46 46) u54 54) u166 166),Z4746,Z6860⟩,⟨Z777,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5054 u120 120),Z7549⟩,⟨Z1197,(R u117 Z2862 117),Z5549,Z1197⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z1658 u94 94) u128 128),(R Z4006 u102 102),Z5788⟩,⟨(R u108 Z579 108),Z2044,Z4824,Z7075⟩,⟨(R u1 Z823 1),Z2454,(R (R Z5298 u86 86) u114 114),(R (R Z7761 u28 28) u116 116)⟩,⟨Z1288,(R u57 Z2947 57),Z5615,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u91 (R u84 Z1425 84) 91),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5669 u120 120)⟩,⟨(R u71 Z362 71),(R Z1762 u114 114),Z4294,(R Z5872 u120 120)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4893 u114 114),Z7273⟩,⟨(R u84 Z999 84),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5377,(R u84 Z999 84)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1495 u94 94) u125 125),Z3441,(R Z5706 u120 120)⟩,⟨Z456,Z1831,Z4570,Z6788⟩,⟨(R u71 Z733 71),(R u108 (R u107 Z2273 107) 108),(R Z5015 u114 114),Z7461⟩,⟨(R u7 Z1139 7),Z2678,(R Z5415 u120 120),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z164 u20 20),Z1606,Z3649,(R Z5768 u114 114)⟩,⟨Z492,(R u7 Z1990 7),(R Z4772 u86 86),(R Z6867 u116 116)⟩,⟨Z795,(R (R Z2342 u110 110) u125 125),(R Z5233 u86 86),(R Z7616 u116 116)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z2876 u120 120),(R Z5572 u114 114),(R (R Z1232 u86 86) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1694 65),Z4030,Z5830⟩,⟨Z599,(R (R Z2077 u102 102) u120 120),Z4839,(R Z7108 u28 28)⟩,⟨(R u65 Z854 65),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5312 u86 86),Z7777⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5640 u114 114) u120 120),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1431 84),Z3322,(R Z5684 u120 120)⟩,⟨(R u1 Z398 1),(R u107 Z1799 107),(R Z4458 u120 120),Z6743⟩,⟨Z683,(R u108 Z2177 108),Z4903,Z7302⟩,⟨Z1023,(R (R Z2660 u116 116) u123 123),Z5395,Z1023⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z3471,(R Z5730 u102 102)⟩,⟨Z472,Z1871,(R Z4662 u120 120),Z6832⟩,⟨(R u71 Z745 71),(R u108 (R u107 Z2277 107) 108),Z5020,Z7469⟩,⟨(R u7 Z1148 7),(R u118 (R u117 Z2749 117) 118),Z5522,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3866,Z5773⟩,⟨(R u91 Z525 91),(R u71 Z2022 71),Z4794,Z6941⟩,⟨Z800,Z2404,(R (R Z5252 u86 86) u114 114),(R Z7716 u116 116)⟩,⟨(R u121 Z1268 121),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5584 u120 120),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z328 71),(R u65 Z1701 65),Z4082,(R Z5841 u114 114)⟩,⟨Z631,(R (R Z2082 u102 102) u120 120),(R Z4857 u102 102),Z7153⟩,⟨Z882,(R u108 Z2498 108),Z5345,(R Z7801 u116 116)⟩,⟨(R (R Z1337 u94 94) u122 122),Z3071,(R Z5650 u120 120),(R (R Z1337 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1438 84),Z3355,(R Z5693 u114 114)⟩,⟨(R u65 Z424 65),Z1818,(R Z4490 u114 114),Z6757⟩,⟨(R (R Z703 u94 94) u110 110),(R u108 (R u107 Z2222 107) 108),(R Z4949 u120 120),Z7398⟩,⟨Z1077,(R Z2665 u123 123),Z5401,Z1077⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1574 u27 27),Z3501,(R (R (R Z5740 u102 102) u114 114) u120 120)⟩,⟨Z478,Z1925,Z4702,(R (R Z6846 u28 28) u116 116)⟩,⟨Z770,(R u108 Z2281 108),(R (R Z5044 u114 114) u120 120),(R Z7526 u28 28)⟩,⟨(R u71 Z1167 71),(R u117 Z2764 117),(R Z5529 u120 120),(R u71 Z1167 71)⟩⟩,⟨⟨Z247,(R Z1653 u94 94),Z3935,(R Z5778 u114 114)⟩,⟨Z547,Z2035,Z4814,(R Z7043 u28 28)⟩,⟨Z806,(R u107 Z2433 107),(R Z5275 u86 86),(R (R Z7746 u28 28) u116 116)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2940 57),(R Z5595 u120 120),(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z1712,(R Z4227 u86 86),(R (R Z5854 u114 114) u120 120)⟩,⟨(R Z646 u69 69),(R u121 Z2115 121),Z4866,(R Z7170 u116 116)⟩,⟨(R (R Z915 u86 86) u114 114),(R u121 (R u117 Z2544 117) 121),Z5353,(R Z7815 u116 116)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z5657 u102 102) u114 114),(R (R u91 Z1389 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1421 91),(R (R (R Z3233 u61 61) u64 64) u191 191),Z5665⟩,⟨(R u7 Z343 7),(R (R Z1759 u102 102) u114 114),Z4274,(R Z5862 u114 114)⟩,⟨Z653,(R u121 (R u107 Z2125 107) 121),(R Z4889 u114 114),Z7265⟩,⟨(R u91 (R u84 Z948 84) 91),Z2576,(R Z5371 u102 102),(R u91 (R u84 Z948 84) 91)⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1472 u30 30) u61 61) u157 157),Z3422,Z5700⟩,⟨Z440,Z1825,(R (R Z4531 u102 102) u114 114),(R Z6783 u28 28)⟩,⟨(R u7 Z719 7),(R u108 (R u107 Z2270 107) 108),Z4989,Z7416⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2672,(R Z5407 u114 114),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u91 Z1586 91),Z3611,(R (R Z5750 u102 102) u120 120)⟩,⟨Z488,(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z4748 u120 120),(R Z6861 u116 116)⟩,⟨Z780,(R (R (R Z2318 u46 46) u61 61) u173 173),Z5056,(R (R Z7595 u28 28) u116 116)⟩,⟨(R Z1203 u20 20),(R u117 Z2863 117),(R Z5566 u114 114),(R Z1203 u20 20)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u1 Z1663 1),Z4010,(R Z5823 u114 114)⟩,⟨(R u108 Z588 108),Z2046,(R Z4832 u114 114),Z7077⟩,⟨(R u65 Z845 65),Z2463,(R (R Z5301 u86 86) u114 114),(R (R Z7768 u28 28) u116 116)⟩,⟨Z1296,(R u121 Z2961 121),(R Z5632 u114 114),Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1426 91),(R (R (R Z3259 u123 123) u125 125) u128 128),Z5670⟩,⟨(R u71 Z368 71),(R (R Z1764 u102 102) u114 114),(R Z4303 u120 120),Z6724⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z4895 u120 120),Z7275⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5379 u120 120),(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1496 u94 94) u125 125),Z3445,Z5707⟩,⟨Z459,Z1834,Z4582,(R Z6791 u116 116)⟩,⟨(R u71 Z739 71),(R u108 (R u107 Z2274 107) 108),Z5016,Z7463⟩,⟨(R u7 Z1141 7),Z2680,Z5417,(R u7 Z1141 7)⟩⟩,⟨⟨(R u84 Z181 84),Z1614,Z3756,Z5769⟩,⟨(R Z514 u27 27),(R u7 Z1997 7),(R Z4782 u86 86),Z6868⟩,⟨Z796,(R (R Z2344 u110 110) u125 125),(R Z5245 u86 86),(R (R Z7650 u28 28) u116 116)⟩,⟨Z1235,Z2884,(R (R Z5574 u114 114) u120 120),Z1235⟩⟩,⟨⟨(R u71 Z321 71),(R u65 Z1695 65),Z4042,(R Z5835 u120 120)⟩,⟨Z620,(R Z2078 u102 102),(R Z4843 u114 114),(R Z7128 u28 28)⟩,⟨(R u65 Z856 65),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z5330,(R Z7780 u116 116)⟩,⟨Z1322,(R u57 Z3019 57),(R Z5641 u114 114),Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1434 84),Z3351,Z5685⟩,⟨(R u65 Z415 65),(R u107 Z1805 107),Z4462,Z6745⟩,⟨(R Z699 u94 94),(R (R Z2187 u110 110) u122 122),(R Z4935 u86 86),(R (R Z7360 u28 28) u116 116)⟩,⟨(R Z1046 u53 53),(R (R Z2661 u116 116) u123 123),(R Z5397 u114 114),(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z71 65),Z1555,Z3472,(R Z5736 u102 102)⟩,⟨Z473,(R u117 Z1911 117),Z4666,(R Z6840 u28 28)⟩,⟨(R u71 Z746 71),(R u108 (R u107 Z2278 107) 108),(R Z5036 u114 114),(R Z7472 u116 116)⟩,⟨(R u71 Z1158 71),(R u118 (R u117 Z2752 117) 118),Z5525,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1637,Z3868,(R Z5774 u114 114)⟩,⟨(R u107 (R u91 Z529 91) 107),(R u71 Z2023 71),(R Z4796 u120 120),Z7017⟩,⟨Z803,(R u107 Z2428 107),(R Z5256 u86 86),(R (R Z7739 u28 28) u116 116)⟩,⟨(R u121 Z1270 121),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5587 u102 102),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z329 71),(R u65 Z1703 65),Z4114,(R Z5842 u114 114)⟩,⟨Z632,Z2083,(R Z4862 u114 114),Z7155⟩,⟨(R Z888 u20 20),(R (R Z2504 u110 110) u128 128),(R Z5346 u114 114),(R Z7806 u116 116)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z5652,(R (R Z1340 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,Z3357,(R (R Z5695 u114 114) u120 120)⟩,⟨(R u65 Z427 65),Z1819,(R Z4491 u114 114),Z6759⟩,⟨(R (R Z704 u94 94) u110 110),(R u107 Z2226 107),Z4950,Z7404⟩,⟨Z1082,Z2667,Z5402,Z1082⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u91 Z1580 91),Z3505,(R (R Z5741 u102 102) u114 114)⟩,⟨Z483,Z1937,(R Z4722 u120 120),Z6849⟩,⟨Z771,(R u108 Z2294 108),(R Z5045 u114 114),Z7539⟩,⟨(R u71 Z1169 71),(R (R u117 Z2771 117) u125 125),Z5530,(R u71 Z1169 71)⟩⟩,⟨⟨Z267,(R (R Z1654 u94 94) u128 128),Z3974,(R Z5780 u120 120)⟩,⟨Z548,Z2036,Z4816,(R Z7058 u28 28)⟩,⟨Z809,(R u107 Z2439 107),(R Z5290 u86 86),(R Z7749 u28 28)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2941 57),Z5596,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z1723,(R (R Z4243 u86 86) u120 120),(R Z5855 u114 114)⟩,⟨(R Z647 u69 69),(R u121 Z2117 121),Z4867,Z7189⟩,⟨(R (R Z938 u20 20) u27 27),(R u121 Z2547 121),Z5356,Z7824⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R Z5658 u102 102),(R (R u91 Z1390 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u91 (R u84 Z1422 84) 91),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5666 u114 114)⟩,⟨(R u7 Z344 7),(R Z1760 u102 102),Z4286,(R Z5866 u120 120)⟩,⟨Z654,(R u121 Z2126 121),(R (R Z4891 u114 114) u120 120),Z7267⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R (R Z2581 u54 54) u58 58) u178 178),Z5375,(R u91 (R u84 Z952 84) 91)⟩⟩,⟨⟨(R u1 Z41 1),Z1487,Z3425,Z5701⟩,⟨Z452,Z1828,Z4562,Z6785⟩,⟨(R u7 Z722 7),(R u108 (R u107 Z2271 107) 108),(R Z4996 u114 114),Z7418⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z2674,(R Z5409 u120 120),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u91 Z1592 91),Z3642,(R Z5752 u102 102)⟩,⟨Z489,(R u7 Z1984 7),Z4749,Z6864⟩,⟨Z787,Z2332,(R Z5201 u86 86),Z7605⟩,⟨(R u84 Z1213 84),(R u117 Z2864 117),(R Z5569 u120 120),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z317 7),(R u1 Z1672 1),Z4022,(R (R Z5825 u114 114) u120 120)⟩,⟨(R u108 Z591 108),Z2047,Z4836,(R Z7080 u116 116)⟩,⟨(R u65 Z847 65),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z5305 u86 86),Z7769⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2962 121),Z5636,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 (R u84 Z1428 84) 91),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5681 u114 114)⟩,⟨(R u1 Z389 1),(R Z1787 u43 43),Z4422,(R Z6738 u28 28)⟩,⟨Z679,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4896,(R Z7276 u116 116)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2613,Z5380,(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1497 u94 94) u125 125),Z3447,(R (R Z5714 u102 102) u120 120)⟩,⟨Z467,Z1837,(R Z4650 u114 114),Z6811⟩,⟨(R u71 Z740 71),(R u108 (R u107 Z2275 107) 108),(R Z5018 u120 120),Z7465⟩,⟨(R u7 Z1143 7),Z2683,Z5519,(R u7 Z1143 7)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3823,(R Z5771 u120 120)⟩,⟨(R Z515 u43 43),(R u71 Z2016 71),Z4785,(R Z6876 u116 116)⟩,⟨Z797,(R (R Z2346 u110 110) u125 125),(R (R Z5247 u86 86) u102 102),(R Z7665 u116 116)⟩,⟨(R u57 Z1242 57),Z2897,(R Z5575 u114 114),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z322 71),(R u65 Z1698 65),Z4046,(R Z5838 u114 114)⟩,⟨Z621,(R (R Z2079 u102 102) u120 120),Z4844,(R (R Z7135 u28 28) u116 116)⟩,⟨Z859,(R u108 Z2485 108),Z5333,Z7798⟩,⟨Z1328,(R u57 Z3020 57),(R Z5642 u114 114),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1435 84),Z3352,(R Z5687 u114 114)⟩,⟨(R u65 Z418 65),(R u107 Z1808 107),Z4474,(R Z6746 u116 116)⟩,⟨(R (R Z701 u94 94) u110 110),(R u108 (R u107 Z2216 107) 108),(R Z4946 u114 114),Z7370⟩,⟨(R u117 Z1067 117),(R (R Z2663 u116 116) u123 123),Z5398,(R u117 Z1067 117)⟩⟩,⟨⟨Z88,Z1556,Z3488,(R Z5737 u102 102)⟩,⟨Z476,(R u117 Z1914 117),(R (R Z4683 u114 114) u120 120),(R Z6841 u28 28)⟩,⟨(R u71 Z751 71),(R u108 Z2279 108),Z5040,Z7474⟩,⟨(R u71 Z1163 71),(R u118 (R u117 Z2755 117) 118),(R Z5526 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1638,Z3895,(R (R Z5776 u114 114) u120 120)⟩,⟨(R u107 (R u91 Z535 91) 107),Z2030,Z4797,(R Z7020 u116 116)⟩,⟨Z804,Z2429,(R (R Z5266 u86 86) u102 102),(R Z7741 u28 28)⟩,⟨(R u121 Z1271 121),(R (R (R Z2904 u54 54) u64 64) u184 184),Z5588,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u65 Z1704 65),(R (R Z4211 u86 86) u102 102),Z5845⟩,⟨Z635,(R u57 Z2089 57),Z4863,(R Z7156 u116 116)⟩,⟨(R u84 Z892 84),Z2507,Z5350,Z7809⟩,⟨(R u91 Z1378 91),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5653 u102 102),(R u91 Z1378 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1461,Z3378,(R Z5696 u114 114)⟩,⟨(R u65 Z430 65),Z1821,Z4494,(R Z6762 u116 116)⟩,⟨(R u7 Z710 7),(R u107 Z2230 107),Z4951,Z7406⟩,⟨Z1088,Z2668,(R Z5403 u114 114),Z1088⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1583,Z3524,(R (R Z5742 u102 102) u114 114)⟩,⟨Z484,(R (R (R Z1945 u46 46) u54 54) u166 166),Z4737,Z6856⟩,⟨Z774,Z2295,(R Z5046 u114 114),Z7541⟩,⟨(R u71 Z1175 71),Z2825,(R Z5540 u102 102),(R u71 Z1175 71)⟩⟩,⟨⟨Z268,(R (R Z1655 u94 94) u128 128),Z3986,Z5781⟩,⟨Z551,Z2041,(R Z4820 u114 114),Z7069⟩,⟨(R u1 Z814 1),(R u107 Z2444 107),(R (R Z5292 u86 86) u114 114),(R Z7751 u28 28)⟩,⟨(R u121 Z1279 121),(R u57 Z2945 57),(R Z5606 u102 102),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1724,(R Z4245 u86 86),(R Z5856 u114 114)⟩,⟨(R Z650 u69 69),(R u121 Z2119 121),Z4881,(R Z7192 u28 28)⟩,⟨(R (R Z941 u20 20) u27 27),(R u121 Z2548 121),(R Z5357 u114 114),(R Z7825 u116 116)⟩,⟨(R (R u91 Z1391 91) u123 123),Z3211,(R (R Z5660 u102 102) u120 120),(R (R u91 Z1391 91) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u91 Z1423 91),Z3257,Z5667⟩,⟨(R u71 Z361 71),(R (R Z1761 u102 102) u114 114),Z4287,Z5868⟩,⟨Z663,(R u121 Z2128 121),(R Z4892 u114 114),Z7269⟩,⟨(R u84 Z997 84),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z5376 u114 114),(R u84 Z997 84)⟩⟩,⟨⟨(R u65 Z62 65),Z1490,Z3428,(R Z5705 u120 120)⟩,⟨Z453,Z1830,(R Z4567 u114 114),Z6786⟩,⟨(R u7 Z723 7),(R u108 (R u107 Z2272 107) 108),Z5000,(R Z7421 u116 116)⟩,⟨(R u7 Z1135 7),Z2677,Z5410,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z162 u20 20),Z1603,Z3645,Z5766⟩,⟨Z490,(R u7 Z1986 7),Z4750,Z6866⟩,⟨Z794,Z2334,(R Z5206 u86 86),Z7613⟩,⟨(R u84 Z1225 84),(R u117 Z2865 117),Z5570,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1692 65),(R Z4026 u114 114),(R Z5826 u114 114)⟩,⟨Z593,Z2048,(R Z4838 u102 102),(R Z7097 u28 28)⟩,⟨(R u65 Z849 65),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z5310 u86 86) u120 120),(R Z7774 u116 116)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2963 121),(R Z5638 u114 114),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 (R u84 Z1429 84) 91),(R (R Z3263 u123 123) u125 125),Z5682⟩,⟨(R u1 Z392 1),(R Z1790 u43 43),(R Z4446 u114 114),Z6741⟩,⟨Z680,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4901 u120 120),(R Z7285 u116 116)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2623,Z5381,(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1498 u94 94) u125 125),Z3469,(R Z5715 u102 102)⟩,⟨Z469,(R Z1867 u116 116),(R Z4651 u114 114),Z6822⟩,⟨(R u71 Z742 71),(R u108 (R u107 Z2276 107) 108),Z5019,(R Z7466 u116 116)⟩,⟨(R u7 Z1146 7),(R u118 (R u117 Z2748 117) 118),(R Z5521 u102 102),(R u7 Z1146 7)⟩⟩,⟨⟨Z189,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3854,Z5772⟩,⟨(R (R Z519 u27 27) u43 43),(R u71 Z2018 71),(R Z4793 u114 114),(R Z6881 u116 116)⟩,⟨Z798,Z2401,(R Z5248 u86 86),Z7713⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2899 u54 54) u64 64) u184 184),Z5579,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R u65 Z1700 65),Z4058,(R (R Z5840 u114 114) u120 120)⟩,⟨Z628,(R Z2081 u120 120),Z4847,Z7145⟩,⟨Z864,(R u108 Z2487 108),Z5338,Z7800⟩,⟨(R (R Z1336 u94 94) u122 122),(R u57 Z3029 57),Z5645,(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1437 84),Z3353,Z5691⟩,⟨(R u65 Z422 65),Z1814,Z4486,(R Z6754 u28 28)⟩,⟨(R (R Z702 u94 94) u110 110),(R u108 (R u107 Z2219 107) 108),Z4947,(R Z7375 u116 116)⟩,⟨(R (R Z1070 u69 69) u86 86),(R (R Z2664 u116 116) u123 123),(R Z5400 u120 120),(R (R Z1070 u69 69) u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1557,Z3489,(R (R Z5738 u102 102) u114 114)⟩,⟨Z477,(R (R Z1919 u69 69) u102 102),(R Z4685 u114 114),(R Z6843 u28 28)⟩,⟨Z758,(R u108 Z2280 108),(R Z5042 u114 114),(R Z7481 u116 116)⟩,⟨(R u71 Z1165 71),(R u117 Z2757 117),Z5527,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1649,(R Z3931 u102 102),(R Z5777 u114 114)⟩,⟨Z546,Z2033,Z4798,Z7038⟩,⟨Z805,Z2430,(R Z5270 u86 86),(R Z7743 u28 28)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u57 Z2939 57),(R Z5592 u114 114),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z1706,(R Z4215 u86 86),(R Z5850 u120 120)⟩,⟨Z644,(R u121 (R u107 Z2112 107) 121),(R Z4865 u120 120),(R Z7165 u116 116)⟩,⟨(R u84 Z904 84),(R u57 Z2509 57),(R Z5352 u102 102),(R Z7810 u116 116)⟩,⟨(R u91 Z1384 91),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5655 u102 102),(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3382,(R Z5697 u114 114)⟩,⟨(R u65 Z431 65),Z1822,(R Z4502 u120 120),Z6772⟩,⟨(R u7 Z714 7),(R (R u107 Z2241 107) u123 123),Z4969,(R Z7409 u116 116)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z2669,(R (R Z5405 u114 114) u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u91 Z1584 91),Z3545,(R (R Z5744 u102 102) u120 120)⟩,⟨Z485,(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4745 u114 114),Z6858⟩,⟨Z776,Z2310,Z5049,Z7547⟩,⟨Z1182,Z2830,Z5544,Z1182⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R (R Z1656 u94 94) u128 128),Z4002,(R Z5786 u120 120)⟩,⟨Z557,Z2042,(R Z4823 u120 120),(R Z7072 u28 28)⟩,⟨(R u1 Z817 1),Z2451,(R Z5296 u86 86),(R (R Z7752 u28 28) u116 116)⟩,⟨(R u121 Z1280 121),(R u57 Z2946 57),Z5610,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z341 7),Z1726,Z4267,(R (R Z5860 u114 114) u120 120)⟩,⟨(R Z651 u69 69),(R u121 (R u107 Z2121 107) 121),(R Z4883 u114 114),Z7195⟩,⟨(R u91 (R u84 Z945 84) 91),(R u121 (R u117 Z2550 117) 121),(R Z5360 u120 120),(R Z7830 u116 116)⟩,⟨(R (R u91 Z1392 91) u123 123),Z3231,(R Z5661 u102 102),(R (R u91 Z1392 91) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13475 ok13475)
