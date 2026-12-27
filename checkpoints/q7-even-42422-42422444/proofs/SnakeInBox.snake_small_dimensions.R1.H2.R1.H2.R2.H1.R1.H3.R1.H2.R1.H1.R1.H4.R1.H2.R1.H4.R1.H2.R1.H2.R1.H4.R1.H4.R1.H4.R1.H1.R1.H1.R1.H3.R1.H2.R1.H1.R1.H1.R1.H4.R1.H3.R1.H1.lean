import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 909801897425715208) (lf 90117)) (node (lf 12013854883) (lf 900818886352863260) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1026938374999162934) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 1130496974085505032) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 954862086377865268) (lf 792721505279934484) (lf 1269899)) (node (lf 97318390292645) (lf 14630469660) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 9150593969139103825978) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 1103478675795738646) (lf 2040053) (lf 2040053))) (node (node (lf 46731190509587) (lf 14630871130) (lf 792718202718519322) (lf 46731190509587)) (node (lf 169328347856932) (lf 1867948) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653250196) (lf 9150548940839411433544) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3449251) (lf 1103478676869480486) (lf 3449251) (lf 3449251))) (node (node (lf 32437673631771) (lf 1026922979822878744) (lf 1044926379995103270) (lf 32437673631771)) (node (lf 35738356211759) (lf 8043744285419708792884) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451407) (lf 1117009264277127252) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 1103509465611436106) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3441023) (lf 7010429357724455305228) (lf 1335435)) (node (lf 15369412773) (lf 125356539822108) (lf 15369412773) (lf 15369412773)) (node (lf 126458200178888) (lf 125356540411958) (lf 126458200178888) (lf 126458200178888)) (node (lf 15638257865) (lf 1103512759717183496) (lf 15638257865) (lf 15638257865))) (node (node (lf 253963) (lf 864793392365174842) (lf 8191210134026410508308) (lf 253963)) (node (lf 3288719399) (lf 900818893063913524) (lf 3288719399) (lf 3288719399)) (node (lf 1827023) (lf 9150485886046581620800) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 1130494776270176282) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136316053) (lf 810731499300290584) (lf 91270203244582) (lf 117110136316053)) (node (lf 12819292339) (lf 1026920782678638644) (lf 12819292339) (lf 12819292339)) (node (lf 53332287348809) (lf 1117002667207360584) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1130534359494672422) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 1026930676404387864) (lf 7453367408067613327408) (lf 15944730714125)) (node (lf 860289795624386718) (lf 125356406194228) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 1117010363788755030) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 1130531064717836382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 98965375057948) (lf 909815095054909452) (lf 4630814725)) (node (lf 15503581351) (lf 112163071459356) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 864793391492759610) (lf 13490495625) (lf 13490495625)) (node (lf 909417) (lf 134699570364428) (lf 909417) (lf 909417))) (node (node (lf 1140957193) (lf 981890277923356683) (lf 909815095725998102) (lf 1140957193)) (node (lf 12819226791) (lf 112163072344128) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322190992) (lf 117660629778496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056379) (lf 138000119103530) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279848181766) (lf 954857689203769368) (lf 114359947427920) (lf 84023517546408279848181766)) (node (lf 2039991) (lf 7379562419573154644020) (lf 2039991) (lf 2039991)) (node (lf 103971162662587912732344344) (lf 123158993551456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522841) (lf 1103492971191943216) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 8486457120597125791768) (lf 1044939574134636606) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 837769594705231926) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564942032) (lf 15302656096) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391829) (lf 720658412878348296) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 100067101294603) (lf 936825694213242892) (lf 40133852274697)) (node (lf 1450121) (lf 1671196) (lf 1450121) (lf 1450121)) (node (lf 120410416455883) (lf 8265096210403906191418) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 1103492969312894996) (lf 2023669) (lf 2023669))) (node (node (lf 7674638256168252833928) (lf 963886877818667092) (lf 909809594007109654) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 125358554054740) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1035933475868033088) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 138004682506350) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48929945329673) (lf 9150395792063801491480) (lf 8560199067492894195748) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 9150485879449511854132) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 1026940576035717204) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 138001460691006) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821472912) (lf 9150593950447406153752) (lf 8781695128555888640080) (lf 1008894837821472912)) (node (lf 46734143692867) (lf 109963377180726) (lf 46734143692867) (lf 46734143692867)) (node (lf 125909316706469) (lf 16644030584) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 7453250292487068925960) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 8191291192222633558024) (lf 286727)) (node (lf 8338730055520019054755) (lf 1008905279020367900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 8265123229802647207990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 1130507969201946632) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887580933094851559428) (lf 12080021515) (lf 87970863054868) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 1117015860944044060) (lf 103915460059277) (lf 103915460059277)) (node (lf 6376005711) (lf 125356808847418) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 1103489670912180246) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 125359358738443) (lf 8191210137324945391642) (lf 46732801155093)) (node (lf 12148170901) (lf 1117019162968784998) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 1026943873765343304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1103489671985922086) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 918839887300919320) (lf 855777393594843178) (lf 50031738724379)) (node (lf 69823350956063) (lf 1026940573888233524) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664186910) (lf 981902374967394390) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3522871) (lf 138002668650576) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 83572212072472) (lf 666609716570521612) (lf 1597603)) (node (lf 125905692565637) (lf 864793387331960860) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 12214845494) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 1130485979237498892) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187979) (lf 981886982677020730) (lf 909808494495481876) (lf 1187979)) (node (lf 4228243499) (lf 12081004596) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 125358017347648) (lf 5436465225) (lf 5436465225)) (node (lf 16577650871) (lf 1103489671180615706) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087250813074) (lf 900803493189877784) (lf 96767761383472) (lf 954862087250813074)) (node (lf 12819292311) (lf 819754096684089396) (lf 12819292311) (lf 12819292311)) (node (lf 48934106505241) (lf 14228750420) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 1103489672254357546) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514252) (lf 954875281389813784) (lf 8781560002974881234992) (lf 156132597514252)) (node (lf 21475369022) (lf 1116991672091082804) (lf 21475369022) (lf 21475369022)) (node (lf 53332690018385) (lf 9150593986731289870426) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 1130534363923857512) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 109960491499548) (lf 7453232280287582666764) (lf 13221568645)) (node (lf 1368229) (lf 125357210992668) (lf 1368229) (lf 1368229)) (node (lf 128107132035269) (lf 1026930678686089274) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944113) (lf 1130534357749841932) (lf 7449944113) (lf 7449944113))) (node (node (lf 5435957257) (lf 12886040640) (lf 738672808166719510) (lf 5435957257)) (node (lf 1450033) (lf 954873083708735560) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 119859653066816) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 138001461280830) (lf 2105589) (lf 2105589))) (node (node (lf 118209782161559) (lf 11543969816) (lf 130852622024792) (lf 118209782161559)) (node (lf 1482905) (lf 8265006135112823734324) (lf 1482905) (lf 1482905)) (node (lf 52232909840411) (lf 15302492286) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 134701986283568) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 8265105198911463276568) (lf 8191291225207982391364) (lf 14966579355)) (node (lf 5570650179) (lf 8043645207327418089526) (lf 5570650179) (lf 5570650179)) (node (lf 1153045214430625952) (lf 136354475212896) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359063) (lf 7453178234893030866952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 117659288035414) (lf 5682272796012252938260) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 981901273039798300) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982156300426) (lf 954865384040333370) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 134700107235348) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 999881586957287446) (lf 1812127763)) (node (lf 12282405043) (lf 125358688272470) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 13691846728) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17248821441) (lf 1130507971080994852) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520954929301) (lf 7379517368183718068248) (lf 765703202024013862) (lf 88520954929301)) (node (lf 9224227824150619963546) (lf 125358017249332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 1026943874570649684) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 1130531062570352702) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453030032) (lf 1117018062114979864) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125907571876035) (lf 981896881167351862) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003056068993060733092) (lf 1130484879457419272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440993) (lf 792708307113869320) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8781695088973470040072) (lf 548883)) (node (lf 160531180961796) (lf 1116991671687872540) (lf 160531180961796) (lf 160531180961796)) (node (lf 14430101705) (lf 981884782781349942) (lf 14430101705) (lf 14430101705)) (node (lf 66527500755017) (lf 1103496267042521096) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 98965375664180) (lf 747678907909849108) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 136354743648284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 12483280954) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 134700241453078) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 1867787) (lf 936833390794637338) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 136350985601144) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1035953272043389000) (lf 16577716439) (lf 16577716439)) (node (lf 3260681) (lf 1130517866820010022) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 1026926278357811224) (lf 8191264189316566958122) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 981883683269722164) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195735) (lf 1008923972731666518) (lf 123710025195735) (lf 123710025195735)) (node (lf 3506491) (lf 1103512764549021776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 864774700667502616) (lf 7453160222693544607756) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 981886979388424220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 7822284280641524072506) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927759) (lf 1130496974353940492) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 1116994970222804999) (lf 1044916484390453268) (lf 1302667)) (node (lf 7449600047) (lf 125356540788790) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 8043735284817523802176) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 1130525562596212762) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237015) (lf 125354526343192) (lf 999903581619077182) (lf 1237015)) (node (lf 105015642841255) (lf 7822257255745224917044) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 14362968150) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 138000118513706) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 1035940074682630168) (lf 8781695110963702595632) (lf 2080595991)) (node (lf 12953575601) (lf 7822257256844736544822) (lf 12953575601) (lf 12953575601)) (node (lf 193520556769360) (lf 1117018066544164954) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424585) (lf 630578720528236552) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 229383) (lf 792710506137124876) (lf 11074183301)) (node (lf 15637815463) (lf 954873077803057180) (lf 15637815463) (lf 15637815463)) (node (lf 1044949476249731208) (lf 954875283671515194) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 663601) (lf 137999447916564) (lf 663601) (lf 663601))) (node (node (lf 11879456909) (lf 112163608944712) (lf 7453277321781414592534) (lf 11879456909)) (node (lf 11879702701) (lf 109962706534472) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 9150593972437638709312) (lf 14430150867) (lf 14430150867)) (node (lf 2007229) (lf 134704134357072) (lf 2007229) (lf 2007229))) (node (node (lf 963857191877664914) (lf 6862999526919656341528) (lf 7453250307880231714852) (lf 963857191877664914)) (node (lf 16711688345) (lf 9150449850652492824628) (lf 16711688345) (lf 16711688345)) (node (lf 1558295504352788506) (lf 1671294) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 1130531061630828592) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 963853891597418520) (lf 8781695121958818873412) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 105565330604086) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1117019166726881382) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 936836692550746120) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490135177) (lf 1409035) (lf 675621313871790100) (lf 13490135177)) (node (lf 1342104577880973322) (lf 14227767324) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 112713566560397) (lf 963872583295090746) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130531059751780372) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 14362001419) (lf 855771900465889306) (lf 14161191059)) (node (lf 12550856883) (lf 125358956707930) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522401300) (lf 1026937276695478344) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 1130517866685792292) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 100065759117336) (lf 8781505954281794551846) (lf 10805780631)) (node (lf 12685107381) (lf 7896161325630509187124) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 1035953272848695380) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 134703328460868) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 10201579544) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 8043735279319965663286) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616103) (lf 1130488177992351752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424615) (lf 8781505937789120135176) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 6051198665889813790732) (lf 1204357)) (node (lf 125905692565667) (lf 112162400288796) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909071) (lf 1008906380545622070) (lf 15503909071) (lf 15503909071)) (node (lf 128108608659657) (lf 1103503963624030216) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139275) (lf 12214255627) (lf 7453277320681902964756) (lf 139275)) (node (lf 846771849111306380) (lf 16643981340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 8043681241621995257920) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 1103512760656707606) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235091) (lf 16643981323) (lf 936838893184614436) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 918834391621746740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 126457259802696) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 1130525563401519142) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 918844285347495960) (lf 1071950177185234986) (lf 981871590588432522)) (node (lf 864796144299327662) (lf 1008905281033994292) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245099679) (lf 125358687895638) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 134705744511064) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 10201686040) (lf 7453178237092054122508) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 12482723868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1026926280639512634) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 1103489670241091596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 102263037575179) (lf 7453178242589612261398) (lf 1695903)) (node (lf 16040468655) (lf 112162669690938) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 9150539929242110165056) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130793) (lf 134701181567012) (lf 16712130793) (lf 16712130793))) (node (node (lf 47832447000599) (lf 83571339657240) (lf 936859783905542218) (lf 47832447000599)) (node (lf 16711606453) (lf 8486340042399976734772) (lf 16711606453) (lf 16711606453)) (node (lf 66526963769417) (lf 1117012568046501978) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 1130534359763107882) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 7896161310237346398232) (lf 8191264200311683235902) (lf 6375596055)) (node (lf 12953559201) (lf 1026922981836144694) (lf 12953559201) (lf 12953559201)) (node (lf 123710025113761) (lf 136354072559706) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 7010429355525432049672) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 8455946251) (lf 7674755338759085572108) (lf 188423)) (node (lf 11879620745) (lf 13422362652) (lf 11879620745) (lf 11879620745)) (node (lf 1486230763019452426) (lf 13691732026) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 974899) (lf 1103478675661520916) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 123158993305611) (lf 8191210135125922136086) (lf 14026940553)) (node (lf 12953460881) (lf 136353133461624) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 1117018064799334464) (lf 14698602707) (lf 14698602707)) (node (lf 69826975096895) (lf 134705073881182) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1253401) (lf 8264952076524132401176) (lf 8781505953182282924068) (lf 1253401)) (node (lf 34638576050203) (lf 8265042163909842763828) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 117661971955796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 1130511271360757822) (lf 3195173) (lf 3195173))) (node (node (lf 123705863905425) (lf 9150566928849641881624) (lf 999913472794493008) (lf 123705863905425)) (node (lf 1859779) (lf 8043681236124437119030) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 136354743697528) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 738665111585325064) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 837768496066019380) (lf 693635712381304852) (lf 221195)) (node (lf 783720904639398026) (lf 125358687567900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 9150566947541339553850) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 137999447932950) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1008926169741606923) (lf 7010528444612839030810) (lf 12013756563)) (node (lf 12550824083) (lf 125359359361120) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 8043744296414825070664) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 1103509463061299236) (lf 3260675) (lf 3260675))) (node (node (lf 10268876937) (lf 918836588765986840) (lf 8191264187117543702566) (lf 10268876937)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 126458065109076) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 1130517869235929162) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1409052) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 116560447045686) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 1130493675550572552) (lf 16040927463) (lf 16040927463)) (node (lf 3441009) (lf 8191237149027105013768) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 8191264170624869285896) (lf 155653)) (node (lf 15235080355) (lf 112162266054684) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 8486466144289054965814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 1103478674856214536) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 981883684142137396) (lf 855771900063236116) (lf 1400971)) (node (lf 103915728511147) (lf 1117012562409111580) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989720716) (lf 1008908579568877626) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 1130500273559961622) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 119855223881735) (lf 7231979445490303877146) (lf 29139004497941)) (node (lf 169328347856916) (lf 136354744074360) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 963880279876485192) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1130500274633703462) (lf 3482023) (lf 3482023))) (node (node (lf 50029859676187) (lf 102264782405656) (lf 8781695105466144456742) (lf 50029859676187)) (node (lf 35738356211743) (lf 1026938374864945204) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451359) (lf 1026940576169934934) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 1130531063375659082) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3506559) (lf 7231790286609372577804) (lf 1597579)) (node (lf 15369281669) (lf 12214255644) (lf 15369281669) (lf 15369281669)) (node (lf 126458200178882) (lf 126456051843126) (lf 126458200178882) (lf 126458200178882)) (node (lf 136904835899593) (lf 1130534357481406472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647199) (lf 900822189384204346) (lf 7453367392674450538516) (lf 647199)) (node (lf 4228259887) (lf 112162267037748) (lf 4228259887) (lf 4228259887)) (node (lf 1958095) (lf 954875284074168384) (lf 1958095) (lf 1958095)) (node (lf 16712130743) (lf 1130496975293464602) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 819738698689249304) (lf 909820593955225642) (lf 117110136283269)) (node (lf 12282388647) (lf 8486322028001467220020) (lf 12282388647) (lf 12282388647)) (node (lf 66526963769431) (lf 981901280690258004) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 1130500274902138922) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 109961363914776) (lf 7674755358550294872112) (lf 1279038238836817932)) (node (lf 1581121) (lf 126455917625396) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 1026943874973302874) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 1103512765488545886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 100064886702108) (lf 936836692819181580) (lf 9463472261)) (node (lf 15503646887) (lf 954868679756480540) (lf 15503646887) (lf 15503646887)) (node (lf 15638077641) (lf 7822320309438543102010) (lf 15638077641) (lf 15638077641)) (node (lf 909393) (lf 1130525561656688652) (lf 909393) (lf 909393))) (node (node (lf 3288473613) (lf 981890281211904064) (lf 87970997272598) (lf 3288473613)) (node (lf 16040452263) (lf 1008911881190768704) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 963875881829974080) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105595) (lf 134701986873392) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546408279781031942) (lf 963864888458526744) (lf 1044949473497514064) (lf 84023517546408279781031942)) (node (lf 16711606425) (lf 918839889179967540) (lf 16711606425) (lf 16711606425)) (node (lf 103972048106303450790821912) (lf 126459139686502) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162395) (lf 1130514568956166192) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 116558433779736) (lf 8560289153779092930622) (lf 14966595743)) (node (lf 1597507) (lf 918839889314185270) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 1117018066946818144) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424597) (lf 7453160220494521352200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9739988966106397196292) (lf 100067101990966) (lf 999876089399148556) (lf 9739988966106397196292)) (node (lf 1908913) (lf 136353133035548) (lf 1908913) (lf 1908913)) (node (lf 120410282221763) (lf 1026937275755954234) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 1130514567077117972) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 981901276328181844) (lf 8191264178321450680342) (lf 1204243)) (node (lf 3557187619) (lf 14228488276) (lf 3557187619) (lf 3557187619)) (node (lf 8043744303020015894674) (lf 136352327729216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884026638398) (lf 1130496975964553252) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261056275853262868) (lf 810731504266543128) (lf 999889283538681892) (lf 1261056275853262868)) (node (lf 105015911211163) (lf 900818889976905780) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 119860995244116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 1103503967247908926) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079192) (lf 1008889887871205400) (lf 1044957166320730200) (lf 1008911880453079192)) (node (lf 11953868501719538221060) (lf 9150485880549023481910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474179749) (lf 1103458883646619656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342687) (lf 765686709349597192) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 8560226073697495678984) (lf 155659)) (node (lf 1351717) (lf 125356405587996) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 1026940574022451254) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 1103489669972656136) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 12080734260) (lf 1044923084413141012) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 123153758814236) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 126456320278586) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 1130514567211335702) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509573) (lf 15033171979) (lf 7674755346455666966554) (lf 46731190509573)) (node (lf 99517816152213) (lf 126455380951142) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 123158724870216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178761) (lf 1103492970520854566) (lf 3178761) (lf 3178761))) (node (node (lf 50031738740763) (lf 7822284261949826400280) (lf 7453367404769078444074) (lf 50031738740763)) (node (lf 69823216705591) (lf 8486484157588052852788) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1026943874704867414) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 1130525566220091472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 873787397950750852) (lf 94568200732683) (lf 8191020978444014092300) (lf 873787397950750852)) (node (lf 8412526040113556504708) (lf 900822184887795740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1116992771602710582) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 134700912967692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 125356808953914) (lf 8560199058696801173524) (lf 1302673)) (node (lf 7449468971) (lf 98967590256692) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 13691781184) (lf 6510223433) (lf 6510223433)) (node (lf 1117028512710705334) (lf 1103492969715548186) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7822230218758660702340) (lf 954846689523630104) (lf 909831589071503422) (lf 7822230218758660702340)) (node (lf 12282290327) (lf 7084387492795500675124) (lf 12282290327) (lf 12282290327)) (node (lf 66526426882073) (lf 1117009269511618644) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195157) (lf 1103492970789290026) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 981896879154085912) (lf 936845485422542896) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 7084387493895012302902) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 1008926171754922074) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 5460866824533992112136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 116557561364508) (lf 747674509863337996) (lf 10000375941)) (node (lf 15637733541) (lf 12885426204) (lf 15637733541) (lf 15637733541)) (node (lf 114912455598217) (lf 109963645616186) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449747505) (lf 1103464382010146836) (lf 7449747505) (lf 7449747505))) (node (node (lf 5436219409) (lf 1116998270033264704) (lf 7453232285785140805654) (lf 5436219409)) (node (lf 4362477615) (lf 125357748748360) (lf 4362477615) (lf 4362477615)) (node (lf 6107603027) (lf 9150566950839874437184) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 134703329050692) (lf 2105565) (lf 2105565))) (node (node (lf 118209782145171) (lf 1116987275789402136) (lf 1044957170078908510) (lf 118209782145171)) (node (lf 2039989) (lf 1026926280236859444) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275530) (lf 15436709990) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 138000521166896) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 1026938372985896984) (lf 8560226106682844512324) (lf 12819095703)) (node (lf 6644392003) (lf 8265006136212335362102) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 15033417824) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 693629115311538184) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 119858311290970) (lf 720658413683654676) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1008922871206674460) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 8043744288718243676218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 1103503964429336596) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 116556688949259) (lf 1044917583902081046) (lf 10134659219)) (node (lf 12550840499) (lf 1035945573582946390) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 1117004871196672072) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 141303889002688) (lf 1103489671851704356) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84122774184073) (lf 7822239225953552613400) (lf 7453277330577507614758) (lf 84122774184073)) (node (lf 9224218816401005428890) (lf 13691682868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305045) (lf 123159530176596) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 1103512763341062206) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 125354527146008) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 125358017265718) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 1103464381204840456) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 8781442887394336833544) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 5534689831825006821388) (lf 548899)) (node (lf 160532187619332) (lf 98964502642716) (lf 160532187619332) (lf 160532187619332)) (node (lf 15503843529) (lf 1026943872557383734) (lf 15503843529) (lf 15503843529)) (node (lf 8121032777) (lf 1130517864806744072) (lf 8121032777) (lf 8121032777))) (node (node (lf 774698310208405636) (lf 864791193341919286) (lf 7453250299084138692628) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 15301853212) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448523) (lf 1116994970625966138) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 1103503964563554326) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 1867915) (lf 999883785980543002) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 6863008549512073887796) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 15302459464) (lf 14967038103) (lf 14967038103)) (node (lf 3293449) (lf 134701315194918) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 105563317338136) (lf 8560199070791429079082) (lf 120409073901723)) (node (lf 105015911309487) (lf 1026943872423166004) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 1035953272982913110) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 1130534362313244752) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 900803497686532120) (lf 675616915825278988) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1008908577555300380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 7896071256936496496698) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523735087) (lf 1103478675124649996) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433739) (lf 1116994970222805003) (lf 1071938082557329428) (lf 1433739)) (node (lf 11879702699) (lf 12215222326) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 8265096213702441074752) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 1103509462390210586) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47830433718291) (lf 1035911484024258584) (lf 1044939577892864062) (lf 47830433718291)) (node (lf 105015642742935) (lf 8043618184630142189620) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 117661435412566) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 1130525563669954602) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 13691453464) (lf 882809986475393086) (lf 4228112411)) (node (lf 12953575585) (lf 7896044233139708969014) (lf 12953575585) (lf 12953575585)) (node (lf 123710025212113) (lf 125358956331098) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162443) (lf 5682263782215928414216) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 229387) (lf 7453340366678639755276) (lf 13221666949)) (node (lf 1368201) (lf 1008916274136809500) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 981896881435787322) (lf 1663051) (lf 1663051)) (node (lf 7047094321) (lf 1103472078591655956) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940557) (lf 13422362635) (lf 792716003695263766) (lf 14026940557)) (node (lf 12953460911) (lf 119860459044954) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 1008911878103760960) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 138002669240400) (lf 1810621) (lf 1810621))) (node (node (lf 963870386017198226) (lf 7084360455804573614104) (lf 8781442902787499622436) (lf 963870386017198226)) (node (lf 2039961) (lf 864790092957876276) (lf 2039961) (lf 2039961)) (node (lf 12765570287405265141786) (lf 136353133084792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 1103512762401538096) (lf 3490077) (lf 3490077))) (node (node (lf 106113677910169) (lf 8265123213309972791320) (lf 936859779073704010) (lf 106113677910169)) (node (lf 15235326147) (lf 9150449851752004452406) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 126459139047526) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 87970057748488) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900803498022609028) (lf 1409163) (lf 720660612706942996) (lf 900803498022609028)) (node (lf 10994520702000933650442) (lf 1117009263874179100) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301381) (lf 8265123232001670463546) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1103512760522489876) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 14362435670) (lf 909815095994433562) (lf 10403111059)) (node (lf 12282388643) (lf 14631141466) (lf 12282388643) (lf 12282388643)) (node (lf 121510330785989) (lf 116561655005256) (lf 121510330785989) (lf 121510330785989)) (node (lf 3219847) (lf 134701180977188) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 819738703521300504) (lf 8781532975879558823974) (lf 10268893321)) (node (lf 12685107373) (lf 8043735278220454035508) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 15302557780) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 1103509465208782916) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 1116976278928293912) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 8265096208204882935862) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012188368994) (lf 134700912934920) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3457383) (lf 7453367386077380771848) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 6124985642184786214924) (lf 1335429)) (node (lf 12148121765) (lf 954863182198259740) (lf 12148121765) (lf 12148121765)) (node (lf 117661570236610) (lf 1035953270835429430) (lf 117661570236610) (lf 117661570236610)) (node (lf 15638257893) (lf 1130525561388253192) (lf 15638257893) (lf 15638257893))) (node (node (lf 253969) (lf 12214951990) (lf 792714904183635988) (lf 253969)) (node (lf 846773498580074636) (lf 1032220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695947) (lf 8265042170506912530496) (lf 1695947) (lf 1695947)) (node (lf 7986798647) (lf 1130534358420930582) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 16644137080) (lf 90170691616804) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 7822239241346715402292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 1035937873914544200) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 1103509463195516966) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952621706) (lf 7822320290746845429784) (lf 7453340386469849055280) (lf 981886983952621706)) (node (lf 864796144299327646) (lf 1035953270701211700) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708973774) (lf 126458199326806) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309887) (lf 134706147213400) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 83571339624459) (lf 693631314334793740) (lf 4630618117)) (node (lf 12282290339) (lf 1116994970222805020) (lf 12282290339) (lf 12282290339)) (node (lf 12101532535098593320968) (lf 8486367067296275890234) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040706222) (lf 1130514566540247052) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695919) (lf 102263910547514) (lf 693636811892932630) (lf 1695919)) (node (lf 11745452199) (lf 981886984891613242) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 954868682575216704) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018089) (lf 137999716450340) (lf 17249018089) (lf 17249018089))) (node (node (lf 84022336846697872777953286) (lf 837764098891923480) (lf 111061412544586) (lf 84022336846697872777953286)) (node (lf 1581239) (lf 102266661453876) (lf 1581239) (lf 1581239)) (node (lf 53332287234073) (lf 119860458668122) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408153) (lf 1103486374122078256) (lf 3408153) (lf 3408153))) (node (node (lf 6375858207) (lf 8043735262827291246616) (lf 8560199081786545356862) (lf 6375858207)) (node (lf 106115557105825) (lf 8486340043499488362550) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 14630764634) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244369) (lf 7453151213295266594824) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 9329164316) (lf 909804096448970764) (lf 319495)) (node (lf 15637815461) (lf 109959619084316) (lf 15637815461) (lf 15637815461)) (node (lf 1486237360290619402) (lf 1117004870257147962) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 811059) (lf 1130500273425743892) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 15302492299) (lf 7453367393773962166294) (lf 11879587985)) (node (lf 864788446912544912) (lf 13691617406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 125357211500608) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 138003608764510) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13745439023113) (lf 1026919681287946264) (lf 8781532974780047196196) (lf 13745439023113)) (node (lf 1414164371814629418) (lf 1026930678283436084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 1130514569895690302) (lf 3227941) (lf 3227941))) (node (node (lf 123708011454617) (lf 981868290106933272) (lf 1044949469739286608) (lf 123708011454617)) (node (lf 14161633475) (lf 8265042165009354391606) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 136354877866086) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 8781388844198808289288) (lf 3539291) (lf 3539291)))) (node (node (node (lf 352267) (lf 864790088797028363) (lf 738678309751390228) (lf 352267)) (node (lf 837765199746654346) (lf 1117010363385823260) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989769924) (lf 981886981804605498) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 1103473178237517846) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 7453250302382673575962) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 15033794656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 8265105225299742343240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3285391) (lf 1103512761596231716) (lf 3285391) (lf 3285391))) (node (node (lf 10805780617) (lf 7822257240352062128152) (lf 8560199068592405823526) (lf 10805780617)) (node (lf 35738356244535) (lf 116560312827956) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 1035944470984310868) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 134703731114058) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 819754091852234780) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1103473177297993736) (lf 16577798375) (lf 16577798375)) (node (lf 3457393) (lf 8560172030501967134728) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8781559980984648679432) (lf 286725)) (node (lf 12013887651) (lf 954862082686615580) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 117659958689846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 1130500272620437512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 1008905281906409524) (lf 909815095591780372) (lf 1663115)) (node (lf 97318390292621) (lf 119855223881756) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 15302344762) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1103486372377247766) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 119855223881739) (lf 7453340374375221149722) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 15302230142) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 8265123239698251857992) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 1103486373450989606) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 9150422813661565763608) (lf 7453277332776530870314) (lf 32437539397651)) (node (lf 69823350956087) (lf 117659824472116) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 119861129461846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 1130534361910591562) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3539327) (lf 7453151215494289850380) (lf 1335443)) (node (lf 99517413499013) (lf 1116992771199516700) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9150620988537844842550) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1103463281961631756) (lf 16712016101) (lf 16712016101))) (node (node (lf 647215) (lf 112162669420602) (lf 882786896731209748) (lf 647215)) (node (lf 7449485359) (lf 981883686356729908) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 981896881838440512) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 1130500273828397082) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 837753097467166744) (lf 93469226500138) (lf 810731505810817156)) (node (lf 12282388631) (lf 100067638165556) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348761) (lf 1008922878454530132) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 1103486373719425066) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 9150485864056349065240) (lf 909823887658270768) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 136351522422836) (lf 175926223028272) (lf 175926223028272)) (node (lf 1004422578034032798) (lf 8486511200076538052698) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506497) (lf 1130534363252768862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 102263909990428) (lf 87970326183948) (lf 10000343173)) (node (lf 1035927981531652258) (lf 981890277923356700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399305) (lf 8043681238323460374586) (lf 14027399305) (lf 14027399305)) (node (lf 909361) (lf 1103509461450686476) (lf 909361) (lf 909361))) (node (node (lf 5435957261) (lf 1008911876090232843) (lf 1044923084547358742) (lf 5435957261)) (node (lf 16040583343) (lf 12886310976) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229187940496) (lf 8265123235300205346880) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056413) (lf 138000521756720) (lf 2056413) (lf 2056413))) (node (node (lf 118207768879251) (lf 981879286968041496) (lf 122056528871512) (lf 118207768879251)) (node (lf 1581237) (lf 7822284277342989189172) (lf 1581237) (lf 1581237)) (node (lf 103972048137830297449857048) (lf 1867980) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195163) (lf 1103496269726875696) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 9150539907251877609496) (lf 8781695118660283990078) (lf 10671579287)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564941984) (lf 125359358984288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490133) (lf 675614716802023432) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 102266125246522) (lf 1044912086343942156) (lf 79791760533807327459983364)) (node (lf 15637815433) (lf 13691240476) (lf 15637815433) (lf 15637815433)) (node (lf 8043708269824413548682) (lf 116560715481146) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 1103496267847827476) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 1008922874092453972) (lf 8560199059796312801302) (lf 1543675923)) (node (lf 3557187603) (lf 1117009267364134996) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 12885934144) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 1103478676735262756) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056275853262856) (lf 6863008534118911098904) (lf 1044925280483475492) (lf 1261056275853262856)) (node (lf 9224227824150620029098) (lf 981896881033134132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 9150566961834990714964) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 1130525565012131902) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079184) (lf 1035953268822163480) (lf 1071978764487606360) (lf 1008911880453079184)) (node (lf 1459205866317692932) (lf 954875283403079734) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1099005867797004484) (lf 1130480481410842632) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375457) (lf 7010555456314998652936) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 999873890375893000) (lf 286731)) (node (lf 1315079680977813508) (lf 1035926877187244060) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14430052547) (lf 119858981978166) (lf 14430052547) (lf 14430052547)) (node (lf 8121032807) (lf 1103492968507588616) (lf 8121032807) (lf 8121032807))) (node (node (lf 1206973497100812292) (lf 1116991671687872519) (lf 738671708655091732) (lf 1206973497100812292)) (node (lf 103915728511117) (lf 126459138850844) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 1035930177333149754) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1103496267982045206) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 1117015862219309152) (lf 909811793030365210) (lf 46732801187861)) (node (lf 12148056213) (lf 16644407416) (lf 12148056213) (lf 12148056213)) (node (lf 14967038163) (lf 9150593976835685220424) (lf 14967038163) (lf 14967038163)) (node (lf 3211529) (lf 1130514568285077542) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 8043645190834743672856) (lf 7674755355251759988778) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 119858847760436) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 123159664394326) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391803) (lf 1103509466014089296) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 94568201674776) (lf 8559955859918876213260) (lf 1089541)) (node (lf 1368103) (lf 112162668757020) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 7379562422871689527354) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 137999447851020) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 12482723851) (lf 936830092259754004) (lf 1433745)) (node (lf 4228243495) (lf 112162401255478) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 1117004870659801152) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1130514567479771162) (lf 2039929) (lf 2039929))) (node (node (lf 954862087049461892) (lf 981868287690506264) (lf 936853186835775550) (lf 954862087049461892)) (node (lf 16577388711) (lf 7379535397975390371892) (lf 16577388711) (lf 16577388711)) (node (lf 53332287332425) (lf 116561923784788) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 1130514568553513002) (lf 3277077) (lf 3277077))) (node (node (lf 156132597465100) (lf 1008918476918358040) (lf 999895880608448560) (lf 156132597465100)) (node (lf 21475369008) (lf 7379535399074901999670) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818520) (lf 1035953273251348570) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195205) (lf 720652915320127496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 117657073008668) (lf 7453250294686092181516) (lf 11074117765)) (node (lf 1450151) (lf 1116998268757737500) (lf 1450151) (lf 1450151)) (node (lf 128106595131529) (lf 9150485882748046737466) (lf 128106595131529) (lf 128106595131529)) (node (lf 860241) (lf 1130488178797658132) (lf 860241) (lf 860241))) (node (node (lf 9731940489) (lf 105561572507659) (lf 7453250300183650320406) (lf 9731940489)) (node (lf 4362477585) (lf 13423181896) (lf 4362477585) (lf 4362477585)) (node (lf 6107619411) (lf 981890280339488832) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 138001863934020) (lf 2105533) (lf 2105533))) (node (node (lf 118209782210711) (lf 94568201568280) (lf 7453232293481722200100) (lf 118209782210711)) (node (lf 1581209) (lf 8486367063997741006900) (lf 1581209) (lf 1581209)) (node (lf 1558297154224275482) (lf 126457528434790) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 1130525564072607792) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 117657945423896) (lf 999906875724726340) (lf 14966579351)) (node (lf 1614019) (lf 1026926280371077174) (lf 1614019) (lf 1614019)) (node (lf 6913024067) (lf 1117015861346893920) (lf 6913024067) (lf 6913024067)) (node (lf 3490135) (lf 855771899257929736) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13490004101) (lf 123156846174304) (lf 7010438369321756573716) (lf 13490004101)) (node (lf 10994520702000933650442) (lf 125358553333788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 1026938375267598394) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 1130525562193559572) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1008923970718318603) (lf 1071939182068957206) (lf 10403094675)) (node (lf 12148170915) (lf 14362706006) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 7896161336625625464904) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162371) (lf 1130514568150859812) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 8264961083723387158552) (lf 8781442903887011250214) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1117004869854494772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 9150593983432754987092) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 1130534361105285182) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 13691699254) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867796758692) (lf 1130485978969063432) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3514795) (lf 7453340364479616499720) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 5682263784414951669772) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 837769590141796380) (lf 11611185315) (lf 11611185315)) (node (lf 15503909065) (lf 123157516910646) (lf 15503909065) (lf 15503909065)) (node (lf 1621361843598311496) (lf 134699301928968) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918813498284261508) (lf 981884783653765174) (lf 765693306419363860) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 15435874332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712335) (lf 918844288031850560) (lf 1712335) (lf 1712335)) (node (lf 8523800663) (lf 1130525562327777302) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840614172431630340) (lf 15435874315) (lf 1071941381092212762) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 7084369478396991160372) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 1117018065336205384) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 137999850078246) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 9150449835259330035736) (lf 8781559999676346351658) (lf 120409073868947)) (node (lf 105015911309471) (lf 123157382692916) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 15302574166) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211583) (lf 134705073340504) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 954846693215076376) (lf 6272586616372495335436) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 125356808290332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 8043645209526441345082) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902862) (lf 1130500272888872972) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 8781695095570539806740) (lf 1695883)) (node (lf 11879702695) (lf 1116992774689718326) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 1026937276158607424) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307046488) (lf 1130531060154433562) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 30238650343447) (lf 10200776728) (lf 909834887606386756) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 8264979113515059462196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 125358956970074) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 1103509463463952426) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1117004867975446552) (lf 7674755366246876266558) (lf 6375596059)) (node (lf 17248559295) (lf 8043618185729653817398) (lf 17248559295) (lf 17248559295)) (node (lf 123710025212065) (lf 126458467762266) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195211) (lf 720657313366704136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 1138716) (lf 855760900920426508) (lf 13221798021)) (node (lf 1908903) (lf 125357747929116) (lf 1908903) (lf 1908903)) (node (lf 50033081278531) (lf 1008918479200059450) (lf 50033081278531) (lf 50033081278531)) (node (lf 1657385142991847472) (lf 1103473178103300116) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10805715081) (lf 13422911560) (lf 7453340372176197894166) (lf 10805715081)) (node (lf 12953460909) (lf 15302492332) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 1035953271506518080) (lf 14295916739) (lf 14295916739)) (node (lf 1153058959936684220) (lf 16442982488) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 963870386419859607) (lf 7822230218754297856024) (lf 7453340379872779288612) (lf 963870386419859607)) (node (lf 1116998272919437464) (lf 7822320306140008218676) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245066955) (lf 8265105231896812109908) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 1130534360165761072) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954585) (lf 1026940572009185304) (lf 1044946171204403274) (lf 123705863954585)) (node (lf 1663171) (lf 864791192469504054) (lf 1663171) (lf 1663171)) (node (lf 15369789603) (lf 16644866168) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 1044923083607834632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 136350985707640) (lf 7010456383720266088468) (lf 1138699)) (node (lf 102816082665643) (lf 116556688949276) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 1026940574290886714) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1130488178931875862) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 1117010364661170262) (lf 87971265708058) (lf 12013723795)) (node (lf 12282388627) (lf 1117012565899018330) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 1103503965503078436) (lf 3227907) (lf 3227907))) (node (node (lf 88520954912905) (lf 7084387477402337886232) (lf 7674755353052736733222) (lf 88520954912905)) (node (lf 12953559213) (lf 8265096207105371308084) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 1117018066141511764) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 1103512763743715396) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 119858310889500) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 1026937275487518774) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257891) (lf 137999447818248) (lf 15638257891) (lf 15638257891)) (node (lf 3309929) (lf 7674728314962298044424) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 6272559594774731063308) (lf 1597573)) (node (lf 11611185285) (lf 981884780365135900) (lf 11611185285) (lf 11611185285)) (node (lf 126457663258818) (lf 15302311990) (lf 126457663258818) (lf 126457663258818)) (node (lf 136904835915977) (lf 1103509461182251016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385041) (lf 100064014286859) (lf 7453340371076686266388) (lf 385041)) (node (lf 1433647) (lf 136347898544156) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1026930679088742464) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 134700913082394) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516071190661) (lf 1032203) (lf 909818394931970086) (lf 99516071190661)) (node (lf 11437512780695877238806) (lf 8043600170231632674868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 136352864600136) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 1130531060959739942) (lf 3326221) (lf 3326221))) (node (node (lf 981886983751221386) (lf 7896107267041817853976) (lf 855780692129726512) (lf 981886983751221386)) (node (lf 864796144299262110) (lf 15302295604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8265145767599913156766) (lf 136353804124246) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3350935) (lf 138004682096728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 11542953995) (lf 765699906978791436) (lf 2483200005)) (node (lf 15503515811) (lf 102263037575196) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 105565599039546) (lf 14027399365) (lf 14027399365)) (node (lf 131407076245678) (lf 1103496267310956556) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 927837191354318986) (lf 954868683447631936) (lf 8191048005539336503318) (lf 927837191354318986)) (node (lf 12819226795) (lf 12483657786) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 8043744292016778559552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 134701315784742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84023517438318590189256710) (lf 864785696656195608) (lf 999910178688843850) (lf 84023517438318590189256710)) (node (lf 16711688375) (lf 9150422829054728552500) (lf 16711688375) (lf 16711688375)) (node (lf 66526963769369) (lf 15034056800) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424537) (lf 1130507971886301232) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 8265096191712208519192) (lf 936853182003937342) (lf 10805829787)) (node (lf 12953460897) (lf 102266795671606) (lf 12953460897) (lf 12953460897)) (node (lf 123709890896033) (lf 1117012562812010586) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 7674512142180183867400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 98967589650443) (lf 8560199054298754662412) (lf 1122313)) (node (lf 1351817) (lf 123158993305628) (lf 1351817) (lf 1351817)) (node (lf 12175256455500754599946) (lf 112162669314106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 1103486372243030036) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 1671179) (lf 882787996242837526) (lf 14027071633)) (node (lf 1466419) (lf 963886880033259604) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 126456722931776) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 134705744969832) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945346069) (lf 8486313005409049673752) (lf 7674755351953225105444) (lf 48929945346069)) (node (lf 1414164371814629402) (lf 8486403092794760036404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 963886876946251860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 1130517868430622782) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 1026943870544117784) (lf 1071971067906162768) (lf 123708011454609)) (node (lf 15235375299) (lf 1026930678417653814) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 15436071014) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244383) (lf 7453232278088559411208) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 864790093830291508) (lf 747685509006147604) (lf 614411)) (node (lf 837764100167843978) (lf 1008926169741606940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936861435992506508) (lf 1026943872825819194) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1130494776001740822) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 125358956437594) (lf 765696604954247194) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1117015864433901664) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 1026938376207122504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 1130534359360454692) (lf 3293443) (lf 3293443))) (node (node (lf 720660063086346376) (lf 8043618169236979400728) (lf 8781559997477323096102) (lf 720660063086346376)) (node (lf 35738356244511) (lf 9150539922645040398388) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 136353669906516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 138002265997386) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 837768490630152220) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 954863185017077814) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130494775062216712) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 936823495189987336) (lf 548869)) (node (lf 15235113123) (lf 981883680853491740) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 963870384271835190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 1103486371437723656) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 12080021511) (lf 936836693356052500) (lf 1155085)) (node (lf 95119232770189) (lf 125359358738460) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1117018064396681274) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 1130507970141470742) (lf 2007221) (lf 2007221))) (node (node (lf 29138736029701) (lf 119856096591962) (lf 855768597501820954) (lf 29138736029701)) (node (lf 169328347742228) (lf 15436447846) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856315822162) (lf 981894678385999944) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3547567) (lf 1130507971215212582) (lf 3547567) (lf 3547567))) (node (node (lf 50029725442067) (lf 837753102030815256) (lf 7453340383171314171946) (lf 50029725442067)) (node (lf 69823350956079) (lf 8265123228703135580212) (lf 69823350956079) (lf 69823350956079)) (node (lf 105784551419033653416149022) (lf 9150566962934502342742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 134704133767248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 105562444922887) (lf 7674512144379207122956) (lf 1597587)) (node (lf 125906229502117) (lf 100064014286876) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 136351656640566) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 1130484879725854732) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590002182) (lf 981886979388424203) (lf 7674755343157132083220) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 125356406571060) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1008918479602712640) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1130507970409906202) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 864774695634042904) (lf 909823892490108976) (lf 954846693886673028)) (node (lf 12819292327) (lf 9150404814656219037748) (lf 12819292327) (lf 12819292327)) (node (lf 66526426882121) (lf 125358554316884) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1130507971483648042) (lf 3293455) (lf 3293455))) (node (node (lf 156132597514260) (lf 900803496814116888) (lf 8191264192615101841456) (lf 156132597514260)) (node (lf 175926223028272) (lf 12080627764) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 123159932829786) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 1103512766159634536) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 105562444922908) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 11879637157) (lf 1008911876090232860) (lf 11879637157) (lf 11879637157)) (node (lf 15638012041) (lf 8265042167208377647162) (lf 15638012041) (lf 15638012041)) (node (lf 7449944145) (lf 1103512759985618956) (lf 7449944145) (lf 7449944145))) (node (node (lf 3288473609) (lf 12885426187) (lf 7453223278585886048278) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 1116998272247857216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1026940574693539904) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 134702926397502) (lf 2056381) (lf 2056381))) (node (node (lf 118208171548823) (lf 125355869536280) (lf 127554087092312) (lf 118208171548823)) (node (lf 12953493657) (lf 8043645206227906461748) (lf 12953493657) (lf 12953493657)) (node (lf 1794139) (lf 136354744336504) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 1130517867491098672) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 954846692342661144) (lf 936856480538820676) (lf 12819095707)) (node (lf 6644342851) (lf 7896071254737473241142) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564843680) (lf 126458870415456) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539285) (lf 7010456377123196321800) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 116559776407636) (lf 1071933684510818316) (lf 9740205138888510980100)) (node (lf 1908873) (lf 963886874261880860) (lf 1908873) (lf 1908873)) (node (lf 927853687049044106) (lf 9150539925943575281722) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 1130517865612050452) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 14227767307) (lf 936831191771381782) (lf 1812111379)) (node (lf 3959873587) (lf 116559776301140) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1116998269160849472) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018049) (lf 1130500274499485732) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056275853246472) (lf 7084369463003828371480) (lf 7453250308979743342630) (lf 1261056275853246472)) (node (lf 9224227824150620029082) (lf 1008918478797406260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 981901275455766612) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 1103509464806129726) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624741008) (lf 15302066200) (lf 1071984262045827160) (lf 8265006124671624741008)) (node (lf 117111478853827) (lf 963882482657837110) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867797004452) (lf 1103463281693196296) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408225) (lf 7453277314084833198088) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 1044909887320686600) (lf 286739)) (node (lf 160532187619362) (lf 12080021532) (lf 160532187619362) (lf 160532187619362)) (node (lf 15503794371) (lf 9150566945342316298294) (lf 15503794371) (lf 15503794371)) (node (lf 7047274569) (lf 1130514566271811592) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 98964502642699) (lf 7453232284685629177876) (lf 112711552868493)) (node (lf 103915460010125) (lf 1867804) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 136351925076026) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 1130517865746268182) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 123153758814219) (lf 8560199061995336056858) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 1409150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 1008916276150272072) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 1103496269055787046) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 8265006119719660945432) (lf 909820589123387434) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 9150566944242804670516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 9150593984532266614870) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 1130531063778312272) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 810731505138958360) (lf 8781316788803793485836) (lf 872488965)) (node (lf 56628540203047) (lf 954865381221548060) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 918839889582620730) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735143) (lf 1130494775330652172) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 12483387450) (lf 999880487445659668) (lf 1695889)) (node (lf 7449468967) (lf 981884785868357686) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 112163071967296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264484952) (lf 1130517866014703642) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 954862087250813060) (lf 1008889885857382424) (lf 104464342777918) (lf 954862087250813060)) (node (lf 16577388695) (lf 918836590645035060) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769429) (lf 1008923977966157910) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 1130517867088445482) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 125358017019928) (lf 1071953475720118320) (lf 1302559)) (node (lf 12953575613) (lf 918836590779252790) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818512) (lf 15302606938) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227973) (lf 7453115184498247565320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 119856096296988) (lf 7453277316283856453644) (lf 13221601413)) (node (lf 11879637129) (lf 105561572507676) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035209) (lf 900822188511789114) (lf 128107132035209) (lf 128107132035209)) (node (lf 860209) (lf 134700913033236) (lf 860209) (lf 860209))) (node (node (lf 10805715085) (lf 105562445430848) (lf 765694405930991638) (lf 10805715085)) (node (lf 1369129474381430800) (lf 1117002670294368328) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107586627) (lf 1026943873228472384) (lf 6107586627) (lf 6107586627)) (node (lf 2007261) (lf 138002266587210) (lf 2007261) (lf 2007261))) (node (node (lf 819742003801809042) (lf 6715425574329711493144) (lf 8781397866791225835556) (lf 819742003801809042)) (node (lf 2040001) (lf 105565196386356) (lf 2040001) (lf 2040001)) (node (lf 1558297154224209946) (lf 16644669560) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 1103509463866605616) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 9150548914451132366872) (lf 1044942872669519940) (lf 14966841503)) (node (lf 13624713411) (lf 8486367065097252634678) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 15436906598) (lf 6913024035) (lf 6913024035)) (node (lf 3178841) (lf 909815094786473992) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13490069641) (lf 15302230155) (lf 7453160227091591118868) (lf 13490069641)) (node (lf 1342097980609806346) (lf 1035944469373550620) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082829) (lf 117660227125306) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1103509461987557396) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1008923973604081750) (lf 765699907918315546) (lf 12013707411)) (node (lf 12148170899) (lf 117659287928918) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 8265096218100487585864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 1103496268921569316) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 1026920780799590424) (lf 7453340380972290916390) (lf 88520954929289)) (node (lf 12953559227) (lf 112162266660916) (lf 12953559227) (lf 12953559227)) (node (lf 14832804045) (lf 1008922873220038740) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 1103496271069052996) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 112162400878646) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1103466580228128776) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 855758701897170952) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 720657313635139596) (lf 1138821)) (node (lf 15369281699) (lf 864791188308672540) (lf 15369281699) (lf 15369281699)) (node (lf 15503909059) (lf 9150593966940080570422) (lf 15503909059) (lf 15503909059)) (node (lf 136904835916005) (lf 137997836812296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 1008906378532012043) (lf 7010555462912068419604) (lf 7527046280383705464964)) (node (lf 846773498580123788) (lf 126452293746716) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14966989007) (lf 7822320312737077985344) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 1103509462121775126) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 15436177510) (lf 909817295420342308) (lf 99516071190675)) (node (lf 65424633159703) (lf 7379517383576880857140) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 125357748371528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 1103503965637296166) (lf 3195149) (lf 3195149))) (node (node (lf 837756402512576650) (lf 864774699795087384) (lf 999892582073565226) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 9150593965840568942644) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 1117018066275729494) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 138003608223832) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 10200743947) (lf 7010456379322219577356) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 1035930175722176540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 8265006138411358617658) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040902830) (lf 1130507969470382092) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433759) (lf 102263037575175) (lf 7010456384819777716246) (lf 1433759)) (node (lf 12819243183) (lf 100067101884470) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 116561118134336) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018103) (lf 1130534358689366042) (lf 17249018103) (lf 17249018103))) (node (node (lf 47830836387863) (lf 1116976278524887064) (lf 107762877661252) (lf 47830836387863)) (node (lf 1499317) (lf 1026922981701926964) (lf 1499317) (lf 1499317)) (node (lf 66526426865689) (lf 14631403610) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293463) (lf 1130531061228175402) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 112160387612696) (lf 909831584239665214) (lf 4228112407)) (node (lf 106115691323553) (lf 8264979114614571089974) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 1035947769519194202) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244363) (lf 6493920521460625080328) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 136348770959388) (lf 7453367388276404027404) (lf 73735)) (node (lf 1450149) (lf 1035937872303685660) (lf 1450149) (lf 1450149)) (node (lf 12175256455500754599946) (lf 125358017298490) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 1103475377126588436) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 119860458774618) (lf 855766398478565398) (lf 11879456905)) (node (lf 11879686289) (lf 1671340) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 15302393920) (lf 14295916691) (lf 14295916691)) (node (lf 69826975227999) (lf 16845635672) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 963870386419851410) (lf 8043591147639215128600) (lf 855774095059959844) (lf 963870386419851410)) (node (lf 1531963) (lf 8043681235024925491252) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1026938377012428884) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178789) (lf 1103489673596534846) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454623) (lf 119856968712216) (lf 1071967769371279434) (lf 123708011454623)) (node (lf 1728707) (lf 7822320307239519846454) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 1867902) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 7453223270889304653832) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 819754097556504628) (lf 7453178241490100633620) (lf 106507)) (node (lf 102815948431523) (lf 1008923970718318620) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 119859250413626) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 134700913049622) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 117656200593419) (lf 7453232287984164061210) (lf 14161207443)) (node (lf 12550824099) (lf 119858311184474) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 954873080621727816) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1130525563267301412) (lf 3252619) (lf 3252619))) (node (node (lf 10805780629) (lf 7379535382582227583000) (lf 909818390100131878) (lf 10805780629)) (node (lf 12685058221) (lf 1026937275353301044) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 125358553677908) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 1130534361507938372) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 15302230044) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 8486457137089800208438) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 1103472077786349576) (lf 128108608643239) (lf 128108608643239)) (node (lf 3285391) (lf 882780299661443080) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 6493920523659648335884) (lf 1204363)) (node (lf 15369347237) (lf 1008906378532012060) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129730) (lf 1117018064128245814) (lf 126458200129730) (lf 126458200129730)) (node (lf 16712016103) (lf 1130531058946473992) (lf 16712016103) (lf 16712016103))) (node (node (lf 647185) (lf 100064887291958) (lf 855765298966937620) (lf 647185)) (node (lf 3288719403) (lf 837768498280611892) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 109964048269376) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 137999447965722) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 1138814) (lf 936839992696242214) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 8264961099116549947444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603545) (lf 13422805064) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 1103512761730449446) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 8265042148516679974936) (lf 8781505959779352690736) (lf 8043618172539877081226)) (node (lf 864796144030826654) (lf 1117018063994028084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 14362329174) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375425) (lf 1103509466953613406) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 11543863324) (lf 855771899526365196) (lf 4630683653)) (node (lf 12282355879) (lf 900825483422728220) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 9150449853951027707962) (lf 15638012101) (lf 15638012101)) (node (lf 131407076245678) (lf 1130517865075179532) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 963875882702389312) (lf 855771900197453846) (lf 1187857)) (node (lf 16040452267) (lf 102266125140026) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 1026938375670251584) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056411) (lf 137999850668070) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 900814493675225112) (lf 1044946174962630730) (lf 84023517546404981246148614)) (node (lf 1499289) (lf 837768495193604148) (lf 1499289) (lf 1499289)) (node (lf 66526426767385) (lf 1117015866581385312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 1103489672657010736) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 1026937273474252824) (lf 999903577189843006) (lf 10805829783)) (node (lf 141300197630113) (lf 9150422830154240180278) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 1035953273654001760) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375445) (lf 666607517547266056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852209157) (lf 98967590363188) (lf 8781559983183671934988) (lf 40133852209157)) (node (lf 1908901) (lf 126457528238108) (lf 1908901) (lf 1908901)) (node (lf 113813212455107) (lf 8043735281518988918842) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 1103489670777962516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 1671307) (lf 7674755344256643710998) (lf 14027202705)) (node (lf 3691421747) (lf 981901278542774356) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9150620994035402981440) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 138004279853160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48929945346057) (lf 98966247473176) (lf 909817290588504100) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 109963242962996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 8265123246295321624660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 134702925807678) (lf 3211559) (lf 3211559))) (node (node (lf 864779649745617040) (lf 123155503644696) (lf 8560289163674697580624) (lf 864779649745617040)) (node (lf 1613893) (lf 8486403093894271664182) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 1117019159881777254) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277151) (lf 8781397851398063046664) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 900818890849321012) (lf 765699907515662356) (lf 1155211)) (node (lf 837765199679471754) (lf 125358956036124) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990906280989769868) (lf 123157785346106) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 14630469643) (lf 7453277323980437848090) (lf 1220629)) (node (lf 29140480991253) (lf 126459139424358) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 1130496976098770982) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 8264979098121896673304) (lf 999890383050309670) (lf 1269787)) (node (lf 69823350956091) (lf 954862085505450036) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451415) (lf 14228111444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 1130525565817438282) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 864790088797028380) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 8043744286519220420662) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 1103475376321282056) (lf 16040911075) (lf 16040911075)) (node (lf 3359091) (lf 7674755336560062316552) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p39000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c990d2591d9d4c1e97892e7258a4c1c2f2531f80c6000c09d531d81120b3c38b931b902e1dca98cc085092602f2978c24925e14c5e4028732a62b1ccc984c8050e451dde3258e128dff1bfc3bb46ef8c963aba004c2a5059e4af43b8800900b21bbc9848e7ea60301e403d8ea2a5e30b04360930125e14c4e75281b11d054ace03f92b2a6232054397530183823aec0e093011d894c3e03192bb814e4aec38553018bca0b0403f92ef260e07bc155807b0382071c0e780b90d8e0a4c3609301064e0e641d1930d859e1dc4985c6ef26131d9c137530180fe1afc06593011da64b2c76753079e460954982c6491e6d4c0e3fb8748a6031afc5798e9f25ff152476d52fb89224af2977c6c103fe09fa95ac43d080d4ab636083b125f5495692a82ce8bcb17949778f548bcb4ab42f286c705920a4c15e92db1dc14ab695a92aca5f70c9c1cc52f1864e0e82956d2b71d6e4bc42f282871e721afc77092db07664b0405d8e9b03624ab47ce85030a0a4bea967d2cf0eb94b0e35f92b9257a3e4c95892c2a5fb06c409d52fb8b4a3e9297cc2cf24aa08c297bc8150eb94bd636092f387420cec1ce52f18bca4b9c977d2df1dc14bb615b86c125d70ec41ce52e9902e1d12973c6c70d820a5c14d8083057a4b960fc827ea5c7029c3a292e1902e1c8296fc1c10d820adc96ec3b707394b6e36081c107660e7296cc04d01254b5e075814ea5ab1cd43fb8762a5a704ec03192d18e5e4b3e40a870a8e57205c39552cd888a01ca962c6c101064b12965c46f08d14ab696580e301d24ab291cc08524714b2e02c86c107320e74188829d0582050c790873703e208c4964c6ff0ec917962f28b00a58f1d9405386ff0e4d067e36086bf033d4b1615e827aa587483c7d252c18d820ca495fc3b307314ade36086bf255702040cd47fb83e208c22f2c6c10d7e17941cc83a30ff64adc05980b7053a0b0415b82bd1e423d5479c805b03e201ec955809b059e1dc4377876704da4afc75b818b030227d295fc6c10d7e066a0cfc0f3033d4aae1d186bf1dc24ae47c9920f1f4a4ac495e80c3018e392471192ab01254af616780a70ee24aee40a871ea5731afc06582cf0ee21bbc38f80a7090e4aba95bc5e50d820e8495ac1c11dc14ace0258092a5631afc24692afa4b23e123fdc6c1015602b41d047038e061fea955c6730cc6011c02485eaa3f31a2c36f8aeba3f21aba2f2c6c30ce619ac3318f9d15d64aac95785e50d7a3ea456784331f2648441218608a55f2bac3128b0ca55b486475b52aba556188c58652ab8d8619ac33186bd16192bae1948aeaa4331b0435f91fd8102067a575c3271f3a1b0435f86750ce619ac33183791d3647f42f28fa90c122bac28b81cf094248442d092191f260ecc1ce82b70ca63d52575c6bf15d614147d281cf09421692575c60d15d547f63058b0f07371a2c8fe4399873602dc1cc52658a7212ac3099264a4f71a141f887898ade13e2383c7070f11080e93d878a84030804101867ea5531a0430e86bca54f13ac3e286b30e0b1c144085299a50e4a0e94c881a8e134a0c384878b0fa64a961ae865d0a99184634686110d5d4a8e0c481a6a5431f1417087050f020c0a94fc68b0dc14a76181929b90121dee40c877a8e03202c38087a3074d4a6638488070d654a5e26484ea8d331a6428352958cba0c0a949c68b0d654a460fe802aa51f1c243cf528d8f8613aa945c7eb0e0a1e941d4528989961532943c6970dc14a1638492838f3e0ea2940c3a906361e7c3c2c81d0f0949fe266854c8efb1df41d487010f4549f640d927b903a1de293cc2df0605200e401865ea4ef1d443e1c80d0f8549d63e9881d0e991cfe382873ea4e720743e952718e021e1c18d47c9903a1f22937c75124db20343be526b804a009c2ed5269857609e2933c56f07f611ea932c6af24c716ac262c80b101a1fa225ec4bd015e1312930c6830bc9497e26484e8a4bb144c28680fca4b70c2c0778124a4b3021424d83d508d5495e0b480eb0249350e6a3860d1a8549563ae9253902a1dc21b5c6c106e60daa928c6c106d5167625081cd0a261672927c3750da9493605780b903c1492e20e86a50835492606a817500e5491e3fb8734a48b1074921c5f50bf619fa920c0b5005507f60fd81fd0cfd48fe352849b083948f624d841aa477021470d9239893a11aa91bc177061a049291ac6bd0d3e1a84211523381aa06fc0b781dea463129405e44e381e2138a917c56d08fd48b633686790a2d48ae24b922983861672913c0d5037e05bc0f041e98ada120a0f1c1e90156078a912cac706e630fa911c5b92443125c261521f8d82324290ec2b90c79486e042849b08c931be335851718dd486636186c50b9116f62df85bd0da916ce2db85b30da9485e70785491c35485634382210bd931be3608c6e8b6b070c0ef81e10dd216d436a52138a2e1a949085209810a0f3c9045211892a10f42cfc3cd0839166e2cf80b90b35483e0e185b9092e1682906c495088a1072905c0d9089601ca904c46d09261192903c495088a106a902c6910a7a1aca901c6750cce48062b686d4a3ff12d425d80bca3fb1ac48fdc6df23f3201c8fbc81d103547d6347852b0d6547ce07d8198a3e31a4435951ef89aa135c01551ed85ce0dec1ad51eb83fe0aec12251e9899a152a69fc4ab1a7d) (ReplayFast.packedGroup 6 0x207c3eac8190fa91e2e942878a9017203440547cd8e4e029a3e0c7cd0fda208a377c8190f81067e170830283374a3c9c586ef033e066c76452538c923da2757c63b1ed939361338f6883374e9435f86c1033508fe13f8f26833f067c9d286c70d7e1b0c3608e4d047e4e0c9d3423fa74a1b1c33b866b066a08fc977824906760a4c9cb4e4da74a1b1c33b866b07464e5c3b38335047e4bbc97a476787461b043b346efa7161b0475393750dde0e8c3b3d3992726487a377d38b1d4e4dd49cd928f1d4a0a8c36386ef1d464c049d482931d4209740f88df104de031c3b39253059d1bbe36186c7251e4e2c7539375274e0f041a683451d5e02dc75286c50cc619d415d82bf1d423adc3778ba713e230a418a8e75029e03ac9d58e4c8ddf1afc37753a78d824e9a9baceaf251e3a949c58ea705460c4411f8ea106760cdc19f937504d60afc74f8eb71d4a1afc9d793ad0dde33929d7ceb71d4a1afc90f86ef8db63ac490786eea75b1b14331867506fe2e9c4f882e106c21e2c40e8779060603fc9d5c10909f635fa9cbc6c1157a2c3c1bf8ac4a6eb016c751930126953abe9c58ea7251e1b1c36193ab1d424e5c75783c106764dd29d5cea7274a1b0497793a927562af4587837f06762b129d5c6c725e94ea675386c725ea4e6a9d3d39918794e6e360939b15793abe94793a527161b1c361822d272e0e8c1e0833b069a3aba9d2c6c7273f020c03f829710e54dd635f81bf0386075c73a8eb1062a30a4606857718293abe02d928f1d4a4e2c75382a30d7e4e7c9d28c29113230349ce875d102a1dc416780bf019602f47579375241e3adc36d8eb0a74b4e7c947938b1d4e1b1c360838b062a2c3c73a814f004a09fc149821f1bad4e7e947938b1d4e1b1c3608abd177a0c5473a814f004a09fc149821f19094e5e750928f1d4a4e2c75382a30d8e1b049cb8e9f273e487c55e88af115a30f41c28bbd273a1d8419f88050ed609c4751827f03f20a6c9d1c0cf03bd4e7e74f939727163a849478ea51d4e4e6419f939f274302fc0ef539fa7320c4402d82a3273e0dfc1be891f273a1d943f087272742247405353a1890a02f431d80dd1d6e122c757539d80b61b049ce539f80b61b0446482cf0eea20143b0939d8ff608c49658ea2a72f4e2c9cb81bf1d3d4e5e7508ea70cee19ac3608e75066a0c549cc8bbca7174a3c9c593711d494bd61248292a51f4a3c9c092f5272b4a3c96f8e9ea51f4e549478ea7272e0dfc331867304ae098c2f38dd6a51f4e5433b866b033e093419a928f27320b549cdcb0f07162aca9ccd39906f60e2c672539998520dfc5e8528f8ce6198c12b82630bce067c33b866b049a0cd49cb8c1d272a0b24173928f06b94e5e339866304ae098c2f3939719ad4a3e1d3928f0f154e5e16a8b00a72b198c33986c104ae098c2f38c84a7270e145de5391a5360c029c7c2730ed620143b092b7271b17bc31a538ba7024bd60e392f4a7131a542bc86e0a70f0b8418053859eb6123c7b653838782066e0de819a833f07140cf5381858a0adc37b537f85ce0e2c1ae537d819e4aca9bdc2c526f3126431d481b903a206c94f537785c20d743c5881d100e1ac290bd2171be14dd6242849f093212949ba92bd01963e2c7bc85491d5d4dd60c585831d614dce252863aa6e30b2437b936f858a4db6251863aa6d7126405e5369891a4d529b3c0cd25e139467288e9f034238b29b2c0b90c754d8e0e58329029d4d860bd83b301aa077a9a8c2e126a14d069a08e78a5c309bc05392e10ed14d7e40a8766a6bb1afc92c8f2ca6b720143b05359900a1c3a99dc05b26754d5e35f848f26ab4964786535380b2029c98a8142a6a30c04101835ca69f20743c54f8f8c9619247c7534d815a077a9a5c1f126554d2635f9258a68f031c6fa53458c5e33929a1d29b0d613b7e1338edea68306c474f533f8a0a3612924c04524914cf6614862f18454cee0188062a53b4a743585339902e1c5a99bc3110ff51bde2f286450ded4cd695f8f8aa667004c22e46f380f6016c37953318ebe4cbe40b8768a6134c243b0532980b64ada989c07f01a6024a379c1f10de64ada979c71f102a1c52978c07f0086024a37dc4930df54b9e39180a69dbf192476f52cb83d609fa95bc1f104651bde95b86f6a58317c42238f50a57f128498952b7a5823b1237dc07f0d7e4b2a37bc6f7017e026c2f280091e060abc02d8e8326524bcc79181f11d8a4adc95f8ea5046203a43b186fb0e6a04ec962c15924330ecc0ef46f7a6524b1403f80091e06179490c92f31e464bd405d86f725e24b9a37bc1f1055e016c35f819f1d4a1bdc11992591e864c4c7a68549265b18bc6dd46f7833e3a9499382af00b61d8437b8723014e06d49898f4ca5e71b0415e92f2a4331b0403c807b1d4a3c8c90c82bd004a09fa973d327055e016c05387230dee1d8497392bf1d894b9e02d86c104621fec0f58f23057a09fa95fc6c106224afa962d2c50d820e641d98ec4a58b002478192e7258a3c8c0f88e3500ee1794157805b06224cae11886f38ebe1bcc3b4826ea653070476253278d7e123c992d2591e85067e040819ea6271afc983c5130b494bc695b931280131b041608009035e4bca004c5e5260e4bc416092db25ce4b1416086c1064e0e641d083a303964c8c7628e2d00f6030c00453238d7e)) (q (ReplayFast.packedGroup 6 0x4e7436d93451d9e15249ed539d8bde12440d780b9016e02c43608f5b1e4e152413f80290846140c317858ea68b01e424886bf199a4d142a48f429d3f075c0df93d31d3d08fe0eb81bf27a608fc74f52c7a58e066a97dc70b07914b1e2488ed703ae06fc0e581af016e02c402b86c100f2029c38f87230e4a205440287f70e161d843ef823f25863afc7648ecf1d824f5436d854904fe4fc42c7802527c20564281831102a54b0e05c80b701621afc360845308d600a413f935c847f124476b81af00ae01e40538721102e1da40eb81cb00f23b9c783823f04dd3b9e36086db06b23242750c6bf0d823a847644ed783ae06fc0e583a527a602dc35f86c1018e03040648e9f1d923b6c7628e2d1da64f1437d8ec11d433b3c1ac854918ed39d6963823283af075c05c80b727a2075c1d28e9527a639d405b86bf26923a2c2a48dbb0db63a1c96d8e78874b075c0e681c31cf10e3e0f893b483af19dc33581311d420e9497d8379062a0cd49ce8ed7274a03049ec831506f204c49e981d1258603a418a82ad016e02c402b86c127f60d640eb823103d607b413f8ee71dc64b6471841d7835e1afc3b287610fc2201439b879702860e3c2bc857f2812075c60453a5862a4e740748079055a0de409893d3035e015c9d281d12586500c0f682310eca1d843f088050e4e1cdc3cb80a7028616141c753a5835e0c54156939d00f202e405b805703864f843b287e10e4e029c99193dca5870de49e986c103a23d341de9409274a2eaa76bcea1074a4bec18a81310cee19ac1bc8335273a015c063940d1dae4f649618fa4a7b30c54a03939ca58701e415686c125863ccc1ac8bbca58706bc05c80b701621afc360827f005211ac95e848f1efd3b5e02b82ad062a031ca06939d00f206bc76b92c30db612449ec53d7a7ae029a9cec2ad27a606bc05c80b7016250149ce8761100a1e5c1c786db0c763adaa01c0b727f60d6477383bd2812062450b53fb8d7e1b04a018bb4a5f74f4c9fd8ea71d923a8409880b70796503c1d2941325f64f4c75386bf26923d6c2a48cc8a68b0abc02b80c7014e1c8c4028761268a08ca97dd3d31d4e01e40d78057077a4f3406382a1281a4bec7b6540d817202dc31d53fb816e4f4c96d8e9f282202e405b83b127ba3abe31686f6874b4f4c05b940d07960e9475392db1d3d0f2e0e181cf1d910e9605b940d281e0e8c75080b928223abc11f8079035e02e402b86bf074a3d740648489014e1c7c3908723102a205c402870b0f6a1d8411985ef24b23d6c2a484570786001c1e4c41d084a019a1d2d413062e0c4c11f80e90262015c1e482330eca1f849a48f5b091a0e921e4c0b9016e19ac33a85ef0c7e3db42f88f690886145c21043a580f206bc02b87270dfa029c06393fb074a00543d083c90796200640c88010cbd504e11f81af00ae504c11887650fc21cdc9db815f1ec1504e05c80b71d5f0abc75754119d4202e405b86c125b60e641888ed7055e4f7276bc057026206bc02e8ed6a81f3d9496d8edaa81b04c433b866b06f2502e19a8766a74b01e415680b70162015c360835903123ccc13f93c503d6390c11880c1005e02249d28764a80f0c541568131035e015c02e81c31daf3b5c9db87350fee1d8c9f054059d62070c74f54038ae204c433586c10cea2f042bf851717653a8609893d3016e1afc33b866b1d423afc96d81c3066a3c1c78c9403280e4f6e35f86c127b60dec1c28c7aa80702dc05c94052805502635f86c1179233341c58c34a80b3afc0e18f19016e4b6c78393d31d421afc36086db280a3bfc1ac8c7b280f15249aa54059d7e070c78c80b725b63c1c36d82b126d24f4c7508079035e02e405880570d7e1b0413f802908d63c342a48ccd077a3c0c06392bca80718ec79054018bde10829f8c05727e14ffe1ac838ca7fb4aec03553fb815602c4016802f006a38dc9fb8f58847f02dc05886c103d607c411f53f9885e3d829fbc47501294fd61e6841aa7e7015c03553f18066018a77ecf3926ea3bf29f7c2a9053e3cf29f6c0b9016e123c7d293eb8c0a18fa9f4c057006a10c403253698d7e4da29f3c2b11e714f9635f93e3a4b23d6a9f0c0b701621b043fd823125974b2c76052d380ae4c7c3f087650462003c00292d2a63f015c3898737263d4f7e24892b0a6134c2411b53dd8c763b829edc6bf0d8230441bf8bb4a7b3029c1c793d78e4a1e663fb8798a7ab3b049ba8ebaa7a705fc0cd53d18c763a6a9e7c6bf091a496474553cd9e7a0c5474153cb81d206c403d8359062a06349db93c9a62e1d1a972c7e10edd3b9e3608ee71e46020c97253c7a78e3ada9bac1f926e94f1e1ac8f388f5f20143d7536381d64d8a9e2c07f0d820a1413d53c3857218ea979d2f3014d4f0639080a6a77f3c8c1ac8f3ca77b020c9cc53bba7360eb29bac6c101060a0413e4ed7a6ea3b5a9dcd3590e314ede074813aa76b0d6413653b380f609b29d8c37f074d4ebe36386c105360a649d6c2b304fd4e6636093988f1b20643c653ab8fee1db29d4c26f274f02243b793a58fc21c6a96cc07f01a20a2c96c539b90161e8a9ccc1ff057609fa9cbd38b12be2dec9c9c105141d4e2e9c58103021229c29c5c9c3021a24d29c1c76f002a1f8437e53759cf2057c6fa52f5899614dc95347058e0a1f12977c4c50b594a3e34586b0a50b) (q (ReplayFast.packedGroup 6 0x3b9c7ad53499c5215247c293011e5a0aac0e986c10e4620143b0933f1eb60e8418893491e1a4db400453019c5215247c293df036a01e49c793011dd94e3e06380c11e864f1471d5383a7023d6a9b6d2df1d9d4bee03c93b49ddb015c3608083273209fc786802903d607e41578eed014e00cc38f8e75102a17bc97d534980ae1fea99fcee71f094c0605a8e290a923e149ef81b500f2074c02b86c1273209fc786802503d607e41578eed014e00cc38f8723102a2014385876100c608c40ac8311029e0e849f283151eb538a635f92591c514b6e9ac876a9c534c04714807900ae4cfc24c9349053a0b0c15f8f1925b63cca9a4d379267f4c047bf807900ae3e2c064848726da02ec14e82c3058a0afc78c8f651e6607c40d98ecca6034db42a48e2900f21afc92c93009c6b031c0608e34a6030afc161829d0176015c7968f0d25b707c49c74ecda71a39d275bc0dd1d9d3a8636386c1010609ec13f80bd03f23ada714c18b1c523b341628ea11ec93b36750940e9c5338a476682c527a93b367668e290a923d6c16292db1d9d3a8603c86c106b23ccc0419399057e3a8413f8f191efe07ac156930126f23e2a980c0570192121c73a85ef094618fa766c49f0c753aee162863a9c5315240c580790d820d649e8808327320afc13f81eb1d424de47144eb781a60a6a750c6c101060afc13f80290d7e127c2354e2980ae3de478684a301921224156863f18df17bc73a43cb853a18ea123c49903af0afc31d41d383361afc36082470382070c0e981d707964fdc7b243cb83a61afc3608c7703ae074c12381c3038206fc35f866b0cea0d647438517267e3d820ebc0b70172075c31d81d3048e070c0e081bf277a1afc7938e7f1e663ce436d83cb1b12141479843cb848e070c0df866b0cea145a0e9c3cb0182032405c9349048e070c0e081bf03ae4ef405b866b0d8219d49ea93d11c520d6431d93e303a63dfc36d85171efa141463841d3848e070c0eb83cb018203249de93d103824f541ac81bf1c521b0433a85491f2e31bc0af898303a6075461e8c7f0ece148c1a18c8e9c534f9471486fb1d1d091e1e580c703ae3b1495683cb018238b40648ed30df63b3c0eb93bd1d821b04764824706b20f14766847518b1091e1e580c11c5a032476986fb03ae4ef476080c71d8a02749e993011d923a841ac8edb039a39e40748ea5048e3aea752c057006607bc9c182728797066c9e981d7277a4c040d780b9016e015c1e58ea5037e07040e18ea727b2029c39088170e8a1da43da93eb0d7e496475b941301d206441ac94029d6f1afc7938f331e7236ee36d8dba9d4b503475281cf07961afc36093e11d6e49649fb93849d6f4f8405b80b903ae3a940e78ea7039a0f2c9e993bd260206bc02b86bf014e1c8440b87450ed21ed492c941301d23adc0c854139d0e3a2ca08d21f08b93a960eb9411016e02e475392ad1d4950460eb8ea527b20f2c9e993bd260206bc02b80a7255a1c8440b87b526021afc7609407a7f6501692c940388b63d6a9fdc6bf0d824fde1ac8c768e531ca405343cba7a6075c9de9301035e02e405b8057079607040e193d51d4e4f449ec93ed814e1c8440b876927cf0d6413853e59d2a152474553e39f4a152495753dd9d36123c7455321a77a4fac9904ea79d4e0aa415593eb1ed93a9e9de8f2727d63a9a75bc3591d910f2e1e5940d1d6e3b82990d35d091e3ce21e5d321039e075c9de93dd07964e9675393a487974c849e981d7277a4c040d780570d7e029c39088170ed21ed49f0925907963b3c90f8458a7c3075c9de8ec0a6433b6c35f854926414f760eb80b9016e4faa9ecc0b9016e1afc31d93df27da4b2a957c6bf255d4f5635f8f6524b215247ad53d1a6ba152479953a59e4e0aac7b6539d8db60e42993c0a70e3e20543858066a58f0d640c8800f04d94ac605580b127ed3a9e15493e69d4b075c05c80b71d4e3a9479e93eb00113a9675380b9016e3a94993863b1ea93a960eb93bd1d4e3c8c15493d31d4a0d6498081af00ae4b1a90fc2a906b2004c1394ea7817202dc31d8ea69d6f123c9ce4ea783ae4ef40048eb127a64c040d780570d7e3a9c90f8eb71dc24f1c0df81c31d363e9407492b1014e1c8440b874503221524957521f80ae4f4c0eb8009277a3ac490f8ea6a73b1afc99184912749487e98086bf0336487c76081c31e661b6c6dd854926b9487e0d786bf06b2487c36d939d04e21da440b8721014e4c8c9d2c1c325954e7624792c7814e1c8440b876904e13a9e9de9301035e0f2c7538f271eca08fc0538721102e1da43da93e50a921174009826e9daf1c7c0534eb1a7de0a8c79341d7817202dc31d81d6847f1afc24693e283af075c0e5823f1d3f3a7c15782b11e0d3a7e79082ad1ed908fe0eb81bf047e3b821d2c0a70e42205c3b4838e847f3b5c0eb81cb074a4f4c35f823f1e323d947588e9f1e660d649639345891e4b2e92c8f7ea58f3a7c79981f127a63ac403c81af00ae4b0e0538ef78e42205c3b482729d3f4f4c7588079035e02e405b80b100ae1afc360827f005207ac0fc846b1dee3dfc019848f1cea029c2f7871f102a4bea11fced703ae06fc963823f1d3e4b0c75f9345037e02dc05886c125954d1624881af00ae01e405387250fee1f7c39188050ec21b0c36381cb037e0f0473a82310622) (ReplayFast.packedGroup 6 0x1c943fb87df0e42205c3da81b3001201e477e92eb0db6162c2d48f310566115c776543381b638b2a18c057014e1c7c40a870b00ce001473a5373801201e402b86bf090a4dcc7b281b524b2128c7ad8e9f014e1c7c3908815102e1c543b487b508ae001c009943104de3c9aa18d36d011a38da9b9c485001201e402b86bf0d8206cc2518e9f014e1c8440b87b524b2487c9b9938506b2117463d942d8db63dfa9c2c4a70d8a1afc97586db08ae34ec9ae936d08fd4dce02b80090946121403c81b31d3e029c90f87250fee1f7ca169385086a109439188050ec20f0c00993730a06107c2f78232a6e706cc2428eaf1f2d487e39088170ed201e477e921f26e550b635f8f191b763c829c2c6bf24b21c8440b87b5001238bc9b98dbb090a002403c92eaa6e71c8440b87b5090a002403c8457255d4bae22e8f7e9d5f1b6c2c74e2f8e3e205438593ec9c5b0ef40ef4e299dfe4db471747679c6e4db4793400983a638a43b38009017e031c06080c92682509471682b725be01fc76983cb892e02f2004ce291d5e4bac1e582c126e60022975ceaf255a4bac75782b50c76074c35f8e290b423a6c3b3938528613abea1694331d5e4bb4a19d42d0c5a1d9c35f9433285f49649c2542da5d61d9c2f28ebb079738a43b3934125d61d9c1e593d90bca122ca1780091e7a0a94a16542fa5d638a435f81d30b420f2c25386c50d860ad4a17876725d60f2c9ec85e5091650c6753942c8797129c71481d325d61d9c1e585e5091650cca1886f6a8673a7ca1654318d7e168436286c3285f4b7c2e4542d9c521afc0e992eb0b4a140c3b3807900ae4ff695f8e871ec203a40d8815f262b029c98a813c87974bac1e5876725d61afc75d93fd24b2121c7ad53fd9c52074c3b3807900ae4afc7438f610362057c21a93fca6831afc7ae920f1d910cce0bf86c126823b2419983a0a8571afc235c08508d54bae3b38e29094a125ca158f5d0dee074c05d86c10ece38a424b942b25d63d72a15c7671c52129432185e49f131b14043847f0d8231623b3ce2903a61afc33b866b0d820de43b380bf018e0304064942528460d64716807f0942509c7c4920f1d7e4afc19a94291cf13e261bc85710cee19ac36093351d1e3e247885429862a2ef2a13c2b5017938b635f8e3f241e38b2a12c6bf1d8a483c7a354238d7e50649078ec126da38b2a0cce3f26da3cba9f3cf3926da39223b3c6bf24b21d9a7bec48b1e2b4f649574e9b810a1afc23583cf08d20ad498080bd01a207a23b3cf15036638a40e986bf27ce12143b392bf1d163df40af8e9b27b23e1424594189d373a2c15493c51e191d9e7148f1527ce12141ac82a9036601e424784870ece4f64a1087350fee1db413847678d821afc0e984850b420de433b866b0ece4f0c74d8f21257e3e2618a833517791d9e1bc857103a61b1c35f86770cd61b0c36092bf066a1d9c61e83c103b6483c4c18e8f02be3e22a10c6bf03a612842d2850300ae3a6c074813d02be3e72a0fc2b50c755076a0d86349d1f4cd4747541b80ae31ba74dd2bf1d353db60d980791ed94fb602b800700cd4f9e78a82a900f206cc02b93ec9e2b1afc92c8e290d7e4f9c78a848b091e50667bc920f1d9d3c569f382b1036638a403c81d300ae1afc0538723100a1ccc78a93bd257e128473f85a501d2140c09e815f1e613c569f38e2927c2506471481b3056201e402b80a70e462014399941b1cfb074c02b86bf257e128473e85a501d2140c09e815f1e29506e1588057014e1c8c40287330e3e20543b8837903a61afc33b866b283602ec2d28503257e0cd47418767059d3a0e02b93cd1e963a0c0af8140a837020c0e986c70d8a1afc36186c104f609fc0fc829b0942168405e8ea1019e1722a0cc0831c52074c15994178d8a1afc36184a10b4202f406f80db0b914f8615880790366074c35f8eff257e12849f08e7ea82b125c2d253e79c524d2435f8f8527ce121ca07cf932807483c77053e79e72020c9cc8f2106f23a7c0d9807903a61afc95f84a11d364f862d280e9062a140c9a94efd8e4620143b0871f102a1c2c79c808327323c841bc8e9f03a6015c3608efd056607b49f8827f046205640128311062a053c74d5349894a4d249ecc2c30c754d260e984a503664d249da92bf03ae3bfc7988e7f02be4f1618a92d2a76b0a8c1568f02a7071afc25285a50a0606cc03c92bf03ae3bfc7b68e7ea69312949e14f6d81d20c549a94e298d7e49647148f6d00f2074c9a480bf018e03040648edb1e9a390c7c592df00fe3d949b68f3306b24e0c15a938f892a02f29c1c6c11922031c7a680c11c864db4799809d1f4a3c640f882730ed620143b0862f013a015c95b536d85664f129a4cf6d1efe4d247b28e290dee4bb60e992eca69338a47b68fa5091e01e402b81b30562029c39088170ed24d249de93e71e654d267148f6d1f4a123c03c81b300ae0ac40538721102e1da478c9349071e3cca9a4cf6d1c523e9424780790366015c15880a7269219147a653498e3e205438a8f6d00f20acc9e2933f1c854c06042849301be02f27b6c6bf24b24c022f2c5e51ed94cfe017808ca603152498093830a924d247968e29267d16362d3858ca69338a4980854905663d0c3228f84a60338a42a48f8526023cb415593df036a01e402b9349014e031c7678f4325be)))) (q (q (ReplayFast.packedGroup 6 0x240415181d726ba3bfc03c8057014e1c8440b87b50946002431a9333283531be0d993412689240619989010dee2404008833326f63d1a480c01106663d1c004807900ae3cf40d989011eaa0ac405387210e46205c40287690f6a1ccc6378e83277a50447914e83892a3cf47aa81b300123c0c74193571e993a2e3048db6920300441998f470932002435f86c103ae2402008c011090a122c24392af1efa3aec2458487255e4bac242800903a61afc33b866b0d8218ec15f935d24b24afc7ad8f0d066a3a2c717c359062a2ed2637c6bf2649004619980110dee31bc32580111dfa4ef49d2807900ae00246378e9b0366029c39088170f6a1da47174efda55a074c35f8efd18de192c0088e9f00f2015c053871f102a1c2c957845700ce10d47ce445780f2015c0538721102e1ed4004800708ad4ab66378011255a4ef49d28e9b036601e402b80a70e42205c3da8769277a004400484a127fa4d5c71752ad89424d140088c6f1d3e3a6c00880bb016a1b04956827f03d64c1c3258f20a60f01e402b80a70e4620143b08009257a08c418893daa55b01e402b80a70e42205c3da8769002200243258e2fa55e504479c4c6f86660044004807900ae1afc79e8f5518de06cc92c82b101064e647a180a71e061c8c4028733255a3a0c7178f4c9d07074c35f85a50a26140c7414e2f836601e402b82b1014e1c943fb87df0e42205c3da871f102a1c2c00486db0b1612ac71752ad8666002435f84a11e6f36ec7a64011a6de004478ac4a327b100460e986bf0946004477ec1b303623bf2008d2ad094601e40088f0703ae0a847c58f26802301e402b92ad0546029c39088170f6a1d1425180090d7e18d478a835903220044007941b08ae4d5278ac4a30c6a18ec15f8f150bf210dc79b52ad866601e479e81b30946075c9ec8f231e064ed47c5c1f128393c5603c8eff271a50c274dc64b0bc931be35f86c112034efc63b48a99e7a4b7c7aa43338012074c35f8c6f277a0ad419984851e2a4c8431d93df1152179424789011d3522a69ef800903a61afc36093fd06b222a4a0b4e9b8d7e3e2c7bc8e9b0b413c56242848b090e3c5290fc4a1243e4ab477693fd25bf1afc36083590db631ea956c4a3092a3e4a90fc4951e5d3a9e25284991f150cce63782b503a61afc90f8ea7036606c419992df1dfb4d149838e869d4f3a9c9568c6e9d4f487c63782b5001201e40e980571d4e029c39188050e664f74a078f651dfa505aa07d3bd0012074c35f86c127fa16949fb94058a06015c2898e7f1e6203a40af813ca7fb1afc36093f71e654f7603c8057243e31bc15a8ea7014e1c8440b87b500121afc9ee9405243e31bc15a93bd001205fc0e986bf0d824ff406d80bd1152241c36d93c6a7fb31bc9de80090d7e1b0477086db18f60d6476053dda43e507c637521f98de4ab490f84a12689487e63793bd09464e94004807900ae1afc0538721102e1ed4a028c6f277a128c9d2807900ae029c00486bf0d82487c9ab93f709423cca9abc6bf1b754d160d981b51ec9240606f890101794c26002806298df4bb46374ef1a612029a733c2a70ff531be35f8e6718de12149e1942e98df31bc7338ef11edb4d047b24ef198de399c7ae80df1e0e002403c81d300ae06d477893c31d3e029c39088170ed23bf405e82b31e4e07c41374efd8d7e2402778cc6f1cce3bb624a8f5c9ccf31bc00481d30d7e19dc3358e67090a3bb49e19259257e0cd49ee8ef126ae0c546064ef18d7e503a776c6bf1dda4f7c9a28fa49ddb12149e14e67836601e402b8e6709424f0c74f80a70e4620143998e7d1cce31bc25081d327863a7c35f85a50a0615c47b68e8f241e4afc73c4e67836601e402b8c6f1cce4f0c74f80a70e4a1fdc3ef8721102e1ed438f88150e16002435f86c11de24fdc35f9259036601e40e993e11dfa4d741598eeca7c33e2c799937381be4e1277ec1b30012074c35f86db120e162c2d38efd017a0acc7979373084a130a9b9c00900f238ba77ec0df01b63b4a778c1b300f2015c0538721102e1ed43b480091dfa50449574e67836631bc004807900ae1afc36080b50176128c74f80a70e3e205438a870b0eae12547c58f930db631ec1ac8f2f28324dd413f802f1de2006c01281eb27e20834044815905fa040c0928e6698df4f849b98c6f00f2074c02b86bf094216949e185031d3e4ff29f6c8170f694dce9b993e1890a122c24393c3255d4dce0d98c6f094e002403c81d300ae1b1435f86c326e616942d0850327863a7c05387210e46205c40287690f6a1ccca108e7d24b24afc7b694130b924f8406d938581060acc05e4469810a11a29b9c4a118dd38be9f6845698df002403c80570d7e4dcc9758e2f1eca3c1c0da92591eb64f0c74f80a70e3e1c8440a88170e161ed422b83c300264fb42128c6ea5d71afc2448487259538be9b9800903a61afc36093c31d3e38bc78c8f210db631ec48383591dfe3afc15980db017938be35f925900f206cc02b80a70e42205c3da80090d8238bc21a92eb270a0d6463d942d1f394e1639088170f6a002403c93851df94bae21280790366015c1e1801318df31bc20e4e2f8d7e496439088170f6a1d1438f88150e1606cc004807900ae1b0471792eb06b231ec0c8800300ca0564a19942d88ba50b2a19c1d328663b82975c6bf24b2) (q (ReplayFast.packedGroup 6 0x38bc19a8bb5002206bc05b80b10ce61b040e8872d26ea4db413f802912fa18fc629c2650c12483231fc0090d7e37f46f68e23242e386c18a863e92fb01e4339866b1bca09943048c528e5b1cb41ac8c6b12f91cb679c8eff1cfe0c543964e2f802206fc1308df5801237d25dad40d00211ed60048bb483a70024700835903a500469ca8e2f0022020c15980091c7e38242f280d7017a09943da8eec9c7f01e4717801101060acc9b69375036638dc1308e3e98a71b1423f8c531cb64cf418a8f110c8e3c7272dcf21062a1afc9f18be89c7f00246f28e0e9c6f037c9c74de58012388c2478dfd00b6379271ac0df079538be00884a3056618ea629c6c508fe1afc36093e518a634ec1c58be89bcb00246fe8e131bf237941568039018a31de979808c802300440cd81b303624d14393d2bf1d0d00460048727033600445da86770cd60cd41ac826103a531ae63583bd0e8931ae2a493e5062a3c625dac2611c1125f63608bbc83a700243608dfd285237b2008c011033619dc3358727066a074c00486bf1c023c9c77f8e7f1e72016c07483150e5a12842d2850302861cd43fb876304b23b8c468c1ed04611cb635f8f3327a218fe36d8c108023066c00882b90e4e1b1435f872d094618fc2fc8bb5282e169403f841508fe25f49a08f691ec210cc4684bb580220ae436286bf1152035c05e807f08fe25f49ea88d692fb1b04480c359115d22a633b866b066a002435f86c11bfa37b470492171c5d1cb615c86770cd60cd40048e011e4e3bfc73f80d7062a128c44d80bc8e4f1c9c0cd876711521c9c3968ec9257e066c770897d1dce24024bec359257e1afc36092ff18ed22a61de923285a70b4c05e47b58c8e3da23b3c0090d7e1b04704835918ee4afc90b472d89464f0a1c7c769001237f41c78e088b171c943fb87df0b164afc799458b801238040b78f2d1e72123c7518f270d7e1b6c2a4858b0b1e276c2928f308e4f00241308e008e3f035c16892f083a7074c15482a71e0d074e0e98f268df71fdc3964333894a4f62004c0090335074e1568efe802312649e1400983a6004405f80c7019200241998e351e8e01fc37b857b858a4daa199d2ed0013004406480c700120ccc37d857b284a22a47a6457b83a6002400880c7018203242bd80bf0d7e1c7c71b807f092a02f41688af28e3f1c7c37dc0090022031c06483330d7e1beca128f3d1e6e3d5237dc01101821d9c00880c10192508c19993e703a6002435f86fb1b764f82391c2630c111bee0048011018e030406484950af71afc3608f471eba4fdca0c43338022032406380bf0012074c35f86c1066612649e187231c6a3cf403f8359017a0b0c781857b0e8a2ed49e6834d12fa053c0758f4b02c2396a2bdc1d3066612649e18011018e02fc71a807f017a0b0c76286770cd60cd419d845782e2077a199c0110192030406380bf03a63d1c71f82b900fe08fe25180bc80230ccc00886f70022115c2428eba8023002435f86c10e4e4fdc22b80110d7e50ba008c45700220b0c242863a8023115c008857b047e3db22bdc7b5066600240e986c70d7e19dc33586c30af6483c1e08745257e0cd22bdc57b0d821afc004872706b21ed40e98f190df62ed43a283151d2a0d344be814f01d63e5c0b08e6c8df7074c19d833f1db603740ef457b80120ccc39387b506b215ec13586c70d7e1b0437d457b8e4e0d6436080090d7e31ec22b857b18e61614635848d26d215c419981d30d8e1b0c75b8e7d176a1d1418a83c103b60d149e78a3112fa2ccc0a7810301d6398a73ec1d30d8a19dc33586c3066a052419d8c6f83be171237dc6fb052e2aea3dac72708ae1214008800903a61afc33b866b0d823d749ec83591e2249647bc848d1d1e4cd418a833517691d169ed94088e4f115c35f872727be1d143da848f1202483c99149018d7e4b2a3dac6bf28063e923a2c45700221afc7c9848f24b23de2393c4570e4e3c9c9ae848d26923cca393c48503ad1c8e7a38f23057e3a8222bc33308ae1bdc22b82c500221c8c9bc8f151e211c8e4808723053e074c22b86c1058a0e84188801100f2015c3fd87650fc21c9c05381b51d4e18ea391c9010022115c162937b03a61b041d08311073a0e8c02b8f2f01064e6413f8f1103d60a8497c445792020044199800900f2015c35f8c6f08ae4ef475880a70e42205c3da94070e8a0044637807900ae24041998457277a3ac405387250fee1f7c39188050e66002479c8f271e5e487c73e9305088617f42104e7d9e72002428194051d5e4ff23a2c01118de01e402b89010666115c9de8eb1014e1c8440b87690e8a3a0c74d8e7d1eb93a6e0048079258d3a0e9de8f2f1cfb12649ec471f80124fea22bc01118de01e402b8e831d3e029c38f88150e16002435f84571eba3c1c92c8f5b1cfa48447ac803527f2019a73ec0a70e42205c3da85ef266639d222bc01118de01e402b8e831d3e029c39188050e66002422b8f211cfa4d5c78c4457802231bc03c80571d063a7c48080090d7e3bf474d85ef265a01e402b80a70e3e205438592af08ae48440338f77085e3e7277ec6bf1f264cb474dc0a70e3e20543b88ef106224f6c1674e83802231bc199807909463a0c9f78e9b1f163c1a74dc07900ae029c39088170ed21d1400492c69d07128c74181d71e4d3a0e0088c6f0946) (ReplayFast.packedGroup 6 0x461c7f69053054201e40f880c7005e1d14137497da1ee40e487d805b055a01dc9a548a99fc2031c3dcd2d30f6b057c8c7479b8b42168c26c85608f2f0d643fd933104e11dde1388749a7561d223b3c079055a0c548688fc3219a40c4063835903e200bc13987458ede1d0e3f0871b01191c9e3f0879a8e4b0ab40d983590ff60e443b088050f2d0e3e3178db486671e743dc427d902a1d0a0e9c077018600e404441d1900a1d6c10840978d824eb2008d3d30012004404b82531be1025e008800903a60044129838f06b2025c0e88011277a09f419982490d8e1afc3608bb48cc706fc2f2c32b029d0cce0048333242d09f60048e050d7e388c13e8744871f00449de800904a63802123c1bf0179074e1298e0883a300441298df4812f0934008c19b0022025c7ad81d303a23c1c79e80091c12091c0e19341071e0974774438f894a01e41c781b10e4d0e3e0f680cb090e0a8402d8ecc848f3d942a480091c12198c339817b04ba0e3c2c585eb048e1b1c35f829315e1162e024920a871f3d7479e80091c12194c72641d3812e3b220e8c0091c12099c2f292531e79025e00886bf03a20e3c04b920f03a63d0c7c2864b1ef1074e00881d1071e1afc04b920f03a6070c2c5872484fb483c13e47258012388c06a863f82f6077a0e9c6bf241e4ed40d9807903a6162e2c5827d04ce3e3a2c5c0091c0a509413386471ea109f6004877683a70e8c35f920f1eaa3e4c24380cb0e49025e0e88011001209f404b838f03a20044004858b03a61d9c70d82670c7d1d160048e01242e4b7c70d41d383a61ed22c5c0090cee19ac7118fa50a921d149198334812f07440088009012e09f67078f431f0a099c3248f82812f00441c781d1012e162c13e87671e3109f62c581d30746016c454827d04ce1d9c31fc6491f4109f600492171c361b6c19d863f02e206fc35f89db0106002436386c50cc619dc3608675029e0094075827d1bd213ec1438d67061e04245c848a9891e074c9da81b300f21d9c72180c325791d9e35f85491b75162e0e983a3276a06cc03c80091c463c847d2817b00b64f7c2c58e490086002471180d500e64ae42228f928b17030c39241d3810600243608e051eaa3d3406a817b04ba152436d81d30036010c9d7827c83a700247028f551e061afc339866b00e6099c9608e8a812f00441c7800903a6162c6fe8eff012e384c55e41d380221b1c1c781d10cee19ac05581bf066a074c31f825d05264bc22c5c01103a20e3c454848f058e19dc335858b00fe033c3b383350c7e4e3c04b4767871e123c2c580cf00fe074400882c7017a25f43b38e13012d25f60048e01092a025a2c5c05b00220e3c3da81d1276a06cc03c81d3157a38c4061858b014d22a600486c70d7e1b0471193c718a63e923dac0091c0a3c8c63580968e4b1c94790438f80220e3c762472580b64af21c7c1d11bea3b7c770427b80b608ca0e8c0110d8e1b040e88083057e09ec13f81f905360e3c067823f03a20afc9b2438f8022074415f93650d8e020c15f86c104f609fc0fc829b1bea033411f41d1a81a07420e9c011157a1b1c14b86770cd60cd435f8eff1e6639fc2a48315155d074600893b5036601e400486c703a2383c7868f2d00b607c41ac8ecf12fa074a136c0cb0912029a0e9cf2d1e861b1c36286bf0d820a5c71d80c3157609b455f8769102e1c8405385811efe483c3da41d1802207440e980dd0e4a2af41c780431151384e02180dd115305ec966438f8d7e483c00893b500f200246fe88a9242e016c0f8838f02e2205c3af87951c264cdc3a24e1386b206cc03c83a327fe0c440a780e31bdb06446f2c7490fee1db41364abd86b2004436386c1052e2af2635c3590d7e483c00486c70d8238147a68c538a9209745dac29315751c9606e86bf241e4ed40d980091c023c8c77f8f3300b612342a4817b0e4a2ae602192cc8e4b0024700817b0d7e483c79980dd00f238c406180a70e4a1fdc3ef81e10b4e161c79885030a0a39fc0a88027240d074e00881d103a61b0c36383c11d820d6433b866b0d8230f495f940a84cb1c9405341d3802237d40e98ec106b24bfc02186c30d8e0f0433186bf0cee19cc33586c10e8a0cd40b9920b04ba17ac63a41d38d8e0a5c760835925fe1afc3608aba83a3004436381d103a63bfc1ac8265157225f61d2897c95731b1c36286c1052e1ed623f8ab884cb3afc0e9c01103a2074c04b82650f6a25f606a92f08f6b1b1c1d2c25d0525099636386c1052e09941ac8abc84cb4ed47918e311e5e030c2439382812f0994021807f01aa1b1c362817b04ba01cc1498097088211ea132c6c70d8a0a5c23f826506b21b0455c42658d8e0a5c35f8f330a922b4a0e9c011276a016c0d980791d820d640f88ef71da6121c05380cb1d8907469da81b300f200246fe8e131c02381402d80cb090e0e92008c19b0f6a004400482611c1d00465da8011016e02c4339866b0d8207440e181d304fe00a41328c531be909963608011016e02c40e9827f0052009400d86c503a2070c9b6937504d619dc3358e2f066a2ed403c81af0172198c33986c30cea379423f82650c12179c20e84410d7a13e44be933d18d639e418a8f891c5131ae1c58a9b1ca205e4093497d9a863ea20e9ce2f03a51cb602d93ca83a719dc335833504c2074a0e8c6770cd6))) (q (ReplayFast.packedGroup 6 0x53c0a981cd0f12031c95b85ef227a09b489c9211227644d401a842f00cd1e260e680ab01d6012c0d982a300fe3834801826d1ffe143c093809525621e2271fc2a300f607c41ac82730ed2205c390876b100a1d8438786f50366016c0738fcf018e00c405392b7002a019c24285ef0786109420e4e3180d605c47184e3b818e4cea718c1bf029e006407a80eb06da386c0df8eab1c5138be02d807b0ed61da440288170e1e1d843908067256e029c21285ef090a1072714c0cf00fe024c0ef873306ea0a4a70dc0cf00fe0d6404a809303c2077c374856d06ea1b5434386851cc24e2c59d4e0982c245da399c0cf00fe025404981e103be0a3c3749200852301ac14890ff22d6461403c81b306b20ab40f882730ede1f843a58733209e24ec8938e01837e05bc0a7493b80f2038c075818d03424262399c3a5224d0a460358733052224ec8914ded8086033497881251bd30ddc149493b854606fc0b7814f01d60e948269093006e030c06a825d22a207b449d82cf03a21dd26dac6a10d792a7e0e8876a85230a4454f8db521e5379607180eb18a636ee82081a1210936d60f88173054601ec1ac82730ed620143ad9041018602240d08db5008a4212044c07b06b209cc3b787e10e36314c00180889b6b41040d0908501d6049417e830d222e31ae01c820c953f010c066817300e6099c89f8653088a44e2148c1f100f60a8c06a81bf02de053c07180f501d60db41d282912072030c1378769102e1dcc167893b8746077a148c16f03e201ec151835918a609cc3b49233102e1dcc1d1825d07720d1414882cf12762a7c06181032049314e03d81b306b237940c643a581aa48cc978837507491cce151916721ee0d64399911c91a34c6c3b4473380f606fc0b7814f003e0064075908f0e664124061803703424e9c138473381aa3c2c919922725e202543748375240101ae035873322de466c8c3910522561d7482988d104ba4552468c2a100f207c413787958ed620143ad88d08ebb010c06a817b04ce01cc8dd84450ca646d2399c75d21fe45ac8c290d100f206cc1ac80e900b60ab40f8831504e61d143b58769100a205c39987951152050c9ff839102b20e8c2bf9127234e03544bec1c303bd1d76151873502ea1d7487d90cd209a01e418a87438e861d9612e91508e87030c02d81ed007208c43a187648ebb0a8c03d81f10eba42e4818835904e61dac402875b03e2097486388d1807208423aec31503e201ec02d82a3265505d6151916721ee432c824807b03660d6402c80e9018609c43b4876f102e1f8439087730e9606340d0911d211e03540ba9249059e0e8c0ef81c322f209b422291748e6b0a8c119897d21f6433418a873522460334021815900e61d74065844523191d760ac826711a2464c3ae88150ee2010c066807300fe025416783a30ca6078c25b918c8e6b0c5445487350fee1d8c15188d180b60974468915092fb0a8c4be90b9062a2ed60f88abb80f6016c995497d83e201ec151835904e61dac402876100b60a8c3fd831521820334978804300fe025412e817b04ce0a4c03990e506ea078c32984b721bd22a60d9805b062a4eda119c043019a459c87b90cb00f60d640d98233019645d488e9177115225f40ac92cc91530d64454497d81d201643b5876f100a1f84399874b027a064428185050a8e45e42dc922a8467459c1ac823302b2010c066807300fe0a8c04a87970ed2205c3b982cf0746447413381e322f612dc32991748467432c07480590366459c1ac807b1e16033415187970ed61da43b78805102e1f8439987210e9604f405381910afa45e488e817b038616d44c1836f03bd01ae119916f233644148c38fed00d643523e9d30b0e1501ae895806b0eef057c8db406b8362031c0f880790542016c379826f0bde1dac3b48805102e1c3c390933b27e2018c03580a7213a45540168425090a48dc013841c8e8b01e46f642338e8a08cc8b591671fba43dc865807b06b206cc0748777032206343e9911c91530a8c3cb47d38a8e031c02b807b0546021c3cb876b0ed2201440b870f0e661c8445480a722f2121455f813d0a061334914854b0b721f4c8bb9175103a10d43a68065006206b2454c769102e1c843b588050e662aea3cbc07b04e11dde1ac807b05461dda397cabf0366031c02b835905464edc39788150e16015c03d931f0fc21dbc98482728ecf1d9c9a981430b021cdc39383908ecf15fc2be93d7072108ce3a2805b055a1d9c18a90b921a23f0c866807903660d640f882730ed61da440288170e1e1d843908773046617bc3cb90e32182031c06781c311520e8c0ef815902ee4cec83748a9818e0ab41674797818e09b486f921121b600d4033842f21c11d9e156805b0ece43ec03d934a8ecf0ab402d80790f2e06cc15688a923091d163a2897d0ece45ac8b38fdd21ee4124151807b06b2031c138876f0fc21c6c99f4abb818e015c15180a70afa2afc09e4767862a1d9c85c497d8e8a25f43a2807903662aec8b591671fba432c151835900ae09c43b588050e664edc55fc15f22ed2aee0d9807900b60ab455d8fe7230a4344827835903e203a4060802f04e61dac3b48805102e1bd439987610e4200540a18239014e2af61e185030bde12142114abb855a016c03c8797055a06cc454c8a921991d168b7919b220a) (q (ReplayFast.packedGroup 6 0x3c3478581751c12423c70bc1771c4538268a6804d0766033c0e08f0d1e16039c0188bb502b205c403190cb22ee1c2c0d89311027a024c04a81e50a0a0a3c2b691790b761b525dac3b31577033c40ec1c103bd0e363c2877882eb031c7868f0b053e00cc0f7826f0ed64d6403181591c46382484740a780d6033c03f81c104ce029c8bd406b802201ac0ba838d21fe46148cd81f105521d961ac872f86221cba3a1c1a117690e361c68aba8e6b1f8c2d543a5818600e440e438d802201ac0ba838d21f60e94826874306221d9439a8fe08f734aec71d4735805e030c39a875f2672385c8a887b90115385e017875f0dfa07b4108473585420c4411881ed22a21ee439a802f0186385c70fc70d2672022a70bce3100c51ee60d087358e6a424a3b2c7650ee3030c15081ed04624bdc3b882cf074648ca3a1d187219a0c4403c81b30e863f8406182a10f7137f628184208e870a843a1473581d637f2399c76b26b6383a1d2c175002201ac1888735074a05d4008806b071a43ec7f09123018e0a8470b81710542031c70b81bf1e560c440088e1f03da454402687329c3f3cac0df8e2321260a8411892c90e2638c470f4e23809638a270fc0c71e56018c0168e289c2f461c0d983110f7243326dac16122190e960ba801100d60c4439a83a5157705d4008806b06222aec8914bb581ce1ffa55dc1f105422aea1d2c175002201ac18883a50e6b466c87f918505520d640f8872fa7661dac9ad8230874b00441c69187074a1cd21c6c175054200440358311176908ce3af932f04dd05d6008806b062243dc8b7916722d60d6415482332092030c3cb876d25ca1e6438d8e17074644740ba87f51fb905d69198174846745bc8b3916b002201ac18882331fba447487b872f219605c487b872f219606fc0d98359019e0aa40ef879707461db43cc838c98ef38240314233a2de45ac0088233074a44723b3c1bb0ecd314e14f930c81130aa4044481d80ee4c7240cc07718ed205e02d8e74902b016c778480d8d224dda402c07b1d49200e91f85168fff0aa4629472580b61c923fec4911d5d1fde34092348feb01dc99f46f3854e1bca3f9c6bf2475019e02b806680c7015c031406980ae01a2032c05700c9063603c818c8463016c118408d80ee0232137c07b04dd063e03c818e832301e40c8445980fa116211ac05b046908e602d8238846f016c11b414380b2050a09ec059027904fe02c813e828301640a0413b80b204ea22dc07d08b5022e03b808a88bb01f422e47f18d0236d2331c1710cc51fb640688028fd720343f847cb901a1f2a3d8c80d0f611e1e40687868e7b203439e474f90321d3a37ac8050de91d6e402875a8f67205476b46ed902a1bb23d4c8150f651e9e3d487a68f271ea43c947838f521e0a3aac7a90ea91d063d487408fc71fb43f547d98fda1f623e2c7ed0f891d4e3f687528fc31ff43f9465f903a197a3cec79d0fc51ef63ce87bc8fbf1f843fa47d18fee1f7a3d6c7f70fa11bc640b86f08eb3205c3d646fd902e1d6232fc7ff0cbd005637e80148df31be400a46f58dea0052378c6f100291bb637680149c2f0d640d982a90719383e02d8e669c0b03a402c92fc9bfb0c340288177024937e602792b09be307049b0493b8d3e4aa23fdc08324d11e26028925a8ee703749114465810a11922f3c6830bcd0c3e343830e88cf0214233427f810609fa13cc08304f10d9e36083668d7b1a0435e44fb8d0a13ea2aec6bf0ab9157e35f855e8ac31afc2b0455b8d7e156a04ac07f0129024e03f80928bdb1a0c2f645e98d0617a22f5c6830bd51406342850089fb1a1427e44f98d0a13e227fc68509fd0db6360836c86d31b041b443658d820d923b7c08123e506660408198832f02040cb419d810206722b1c6bf0ac5025e04180968ed305b49b1476187aa48f23aec0091c451c860048e168e2f0024707470f801238121e4c0091bf90e0e0048df884e700246f8426d8012387a053c6490ca645f42bd917480d701ac053916f2256461c0f8910500f2466c1508e3f213a09b482980c3006e06849d4426d9c7e4274882826d1fda466c8c38273052305848db4273818e07c403c82a10f1109b63ae919a814f01ac148826d014e43fc8b59185209e01e40d982ad06b207c4139876f0fc21d2c49d912704e306fc1e440a7814e43cc88e912300f20a8c1ac81f104e61dbc3f0871b1f9e031c03c933f2081029e05390fb209a459c7f08e3f212638c40d080c700f200c499d870d102e1c5c04540a79c7e06fc151807b014e41dc87b8fc90062016c0f880c704de1dac3b48805102e1c3c3b087731c761fec16781590706053c0138e2e814f38fc0df82a303660d6413880a7079305c40a740a7854601ec1ac81f104e61da440b87210ed620143b0870f00b606cc01380e318a6390c06380a7256e12142f78e4900620f22724c5ef090a409401783c89c873eec0d08fae84e301ec824908f01ce06841388749031938fe0df816925ad09b6035826d21fe46148938e1b837e05c40a7801901ea03ac1b68e1a84db01ac136912302e206fc795814f003238a2718c161231d1f4e38788050eea0b3a136c29100d638c4136911d21e638fc0b6908484db447413690f28f131f4c99d426d83e2016c03d82a303660d64139876b0ed2201440b870f0ec21c8471f908501d6) (ReplayFast.packedGroup 6 0x22a088c02f00c61c34395870b26220ecc0e0807900b606c40748e09027a1ecc1888317062605d48c680dd1d6e07d40f68111212605dc0f385b9231e14148c8411183420444089830109920b320bac48b02ea4652053d0f7014e459a38bc06b1c261c5c3ca916b1fce1ee48934ea1892a106a70bc3010ef61e841d34abd80f203a415381f100b6018c385931125ee1ecc376813d157a4ca23dcd0ff230a3d047588e1721a242640ad803100f206c43dc80e90766070415381f100b63a84034870b26224bdc74d86ed027a4ca405d83c31bf93a8675f804f1d413afe067809508ea3a868d2842f23411ee6067807f23460324153805b00c61c2c75087b28f2b384c38b806b0f2a459c7958fe10f72424c70b91229d6f140c24292f700b609ec2f7842324220f0c8c580350dd9385e0e08e168f73448c3dc918d01a600c487d80c700f20a8402d81c107663ac486681b102b6382471d83110e161ecc0ba919509223a1c8c847b98f72448a74fc0ad01560e723dcc0c721f601e4150805b00fe033c74f8eb1219a06c40ad87b89d630ecc06781c108ad3abe14786d4953f034c23b8094876b0ed436a47958f2a033c54f4ea78052101a54fc01521e51e5654f87949d4b10e49f94e95886a4fca54fc1591d4e384c00a8fc9153e43ca3cac06b002a1e548794e1380d63a940358e131be2448a709ce95002a384c8794ea7814e43da74ac06b1d2a3a966f891269d43122475081cf234d3a86242848b017a0b148d44e959d2a3a848c64e9f89123a7a750c2670ca6464a74fce9f039e464274fc485091602f416291949d2b005488582670ca6443a55dc1cf02e908ce1e68422802b029c0f8829f002a031c55d82331d424102119cabb002a029c0358233015a037474a8e9e9d4309bc972871b0fe93a5675081c1018e0a7c1d987691d361c543fa8e949d43070414f83b31d363a84751d02502c2416a750c715018e1fd274fc1c1018e0a7c1d98e9b0e16018c9f9802f20b210d482d4e9b83e24bdc9af8bb584624ecc1888357072d08ce00a80a700d608cc0bb8bb49d2b40c4747c15f20b52ed60f88bb49cc310e482d4233802a029c730815903e20a7c1194e61814e07c400a806b176b07040638e6095772ed40358015157637b48428e8b8ed2430473fc15f227537b60b0913a95772ed400a80a700d62aec063829f0ed243040d880e91bd937f628185ef084537b60f8805b00f61bcc13785ef0ed64cbc9ac931727824fcc09e8485084a37f23a4c18d0e924eca55dcbb5002a029c0f8829f157642125dac015018e029c0f8807b00d607040678bb502b237b273cc1fd0455314e629815b02c24382736d35900cd314e837815f2151167e251859e976b2a7c5da4abb957638ea54fc1f1053e05dc119c23303e20a7c99485ef153e2aee3858ab9a6be09ba54fc0c71c764fcc54f90a9086a48448534a9f818e38ec031803521451e560e092188c631a1c3408354859b197c3bc4015814e07c414f806b002a0b343ca81590c62032c0618faf20b2162c82b81f1053e0974823826f00822a7a318c1f100b60a7c03d8df10de609bc2f7876b265e4b949ad871b0462314c1888e3f1f8606c49e084850c62401449ec2c50c790b3600a82cd1f9e05640668267227e2ae43299138859b005403580cf03824b1200ac06b002a030c55d90411f5e097414a83b302f60b3449e4abb802a032c04d80bf014e2aec7e791391cf207c414f807b04de1dac98b805b157205e40b990852182039c01e813d0dea140c1e19206957701ac0538abb1cfe032c7ff809b017e07c414f826f0ed64c5c706871703820ecc70b8fbb01ce39b40b88fc3200204f428290031d0f16e40f24e6d9cda16f40f34e7f9c1a1c5c0e081f100b61bcc73f8e171f7539fe14f8fd704de1dac98b85ef01963ffc04d807b01ce00f437a83c31cfe05c47e1813d0a063a0e24a84229cff0ecc0e093a0957737c40354015814e07c414f806b157600543cad0411f9e1e5473c401583e2016c14f807b1be23ebc379826f0bde1dac972931726b61c6c118831118a638fc7e181b101d204f43e68503090a108c1e183cd002a00ec7f94c539f5e390c6298fba8f2b1e541374e6180f637b673081de98a700dc0454abb814e01ac55d8c531f9e05e49b3825d05260ddc066804b012a01cc6f6812f1cfb03c493d4c5383e201ec0e080cf18a60e8c731c17703bd2aee0538abb1f9e42147318e7984ba445a731c1f1053e398c1374e618746314a55dc0a700d6398455d4e75879a10fc2044e6d809a033c147809295770ecc0e081f100b60a7c03d86f304de1dac972935b04620c4455d81711f8606c43e6863102ea4012733ce0f25aa3812730c0a703e20a7c1378043019e09740bd826700e6398473191610ca611148ae4e6383e21dac3ad803d042139868558653088a429a72dc35707460e5a053c0a7223939361e684069c930f342044c7784de4b6c03140a780d6029c82480c31c924534726908f034200dc045871926b2097463b8fdc9c9b4124724914d0186070414f83b30ed205dc12e90cb1fba00bc0ef80ad01ba45d47268311157e3822728d2d100c5393612f917b072e0d5c21b879725b6019a724c29f007238be0f78a9f04dd38a63d383a89c470f4c1e8867e9c13018c9688e0482eb0b141cf40a7814e3f74063806b0382))))) (q (q (q (ReplayFast.packedGroup 6 0x133e967827a877707b48c3809904b32ed48664099862a22a496a8230807b022404d80bf127a005401e80090192030404c8eab21e6442c81c825920ee012c9be8a9f051a16f41dd817703c5096603f8259077f0adc0e08e3684b3441412c8bb52171096618a80e51c1e4b5409d4099811200f4060809d017e24f400a8099208209641df8e1f20a50efe0f8835927661dac98b935b11523b248184259a04a096482981c1076e0adc0188e9b0e1601a41318e6120b909660f8835927661dac98b88a9176a1d0a04cc089007a032404c809b013a02fc49e801504b20efc70f91390ed2095c860911701d200cc26743bf84b2022401e80c9001224f40f8809d002a0efc895835927661dac98b875b11524304075816d0de7012c96c8125222e0bf4019820c877f07c49be828d04de1dac98b935b1c1e0c4471f83bf0c7f0ef40bb81e30c6216f21dfd1b51152437a12cc089007a24f400a82590192026404d809d077e421489c803101ce133e15b83b104c644fc31f8069099e1c2c86081cb1d3518fe03f8431226a37e471b44cf83e2016c03486f30e1617bc98886ed1d3604f41e180b90a06108a1dfc0c9013602741db82b703823a6c385807f077e039c01880691c6e109475881c1076e0adc0f88e3121be399c188839706ae4ecc402876b07864c5c9ad813d2652140c2f7841e877f070415b8e37214d0966044803d019224f40f88099013a016c12c912b210a44e41ac80e7006218fa12cc089007a24f412c801487770efc1dd86d484b302fc5da8258862f07c41ac872f1c35096605f809d01920c5c04c84cf01ce00c43968259013a38ba396c1f100b60d6431fd3b30ed64d649ad86f500d24ca41e184250bde173624a841c899f427455c906e862f07c48da835927661dac98b88a9176a437a01ec01502d6022449e8015007a3b12189c4d109f100f601e8261017e0ec47098fce807b02fc01e82611c863f3c31f872c807b09847dd809d013602647e78abd1fae00f40e080e71d623f0c80081f100b6399c3a4831706260d5c9d987450ed64c5c9ad86f5027a4ca42e684cf0a0a1fb43eb854a9d93383c1888e3e8e670c443994ec5927a005404480bf1d8a09847e74ec5976a09847f68fc315730c547334089811224f455c801504ae45440f6803327e23b063868ebf8dfa084255cc089002a09847f04089927a005455c80889cc712842114e31957a45726f2c43f08392ae61538de50e1607c455c4df1839602f26f2d3f127e6095c13191610872457a6ddc05101d60c34635c16d02492ed60df8bb48e8740c43a1906e976b0ef422b471785720b6a12cc25722a9022649e8015011205ac12c87168e930adc733831107620e5a38bc2610e2e1cb67e181cb0762115c7e747178e2e3f3c1d881c10c7e398c721471787623f3c0d882b703821c5c0e0807f056e121405e4717854e07c403d805b25ce1f349ad92e5176918fe0e083b7056e0a9c0f881b101d21d241ab83970622399a044c0150112096606b80db1f9d022600a808902d709847e44089927a07c400a863f0e2e05ac13080891fd905ae04382a703e236ec7e7912b008a0d649d9876b262e1d6c45490c11bca05ac12c8125222e0bf46354717854e07c46f882611fda0d643a1872d27663eec7e1876b0e2e38fa6f8c087054e07c41308fed1c860d649d9876b262e22a41de8fc3037e1ffe0b481de8c7f18fc38fc71b1f9d18fe31f893d03e2005438d8fed0ffe1cb40738fc31f7606fc0b48e2c8e2f4d6c38b463f802a24f415381f100f6016c31f871f1be209847f68faf06b201fc9d9876b265e4c5c9e088a9090a3f0c05e81cd2006124431d90048e3f18fc49e82a703e201ec02d871b1fda3ebc1ac81b300fe4ecc3b5932f262e4f044548485048e3f0a31fc93d002a18fc7e782a703e238c438f90531b760d6402293b30ed64c5c454903102d64b32718c2b9054e07c402d871f1c6241626f8c1b3225518fe00a82b9016e0a9c0f8807b00b60ef40f28df10b7218fc7f6900520060d640d98491258518fe05b863e9be302dc0ef8015057201ec75f8e310e3e3fb46f890049d7f05ec7ff4e3180f6414c82f8df186b206cc24592c2927b005487b871b1fba24f48248df11c6205d6060802f02e93ade060802f00c538c60d0911d211e036c70fc3b71c2707047314df1a1ee459c38d8fdd127a4124060802f00c645bc1ac82a90e164d7c3cb493d927a447263bc56f0da92af61db82b701a20a2c16d493d802a43dc8b3871b127a45bc1db81c1056e3f7496c914d006601fc75890cb157a032471b9174957b3824188839e927b3f7496c914d00660aa41ac87970ed64d64034893d04c645ea49ec43922ed1ee61cf82f124a11e5615b81cf1c6907460e781d08e57134493d471b84c200522bdc1cb0af51c5e1888e0e859b388c20441f5894a24f20e8c2c5246101ae250841a802b01ac38b801522d6449c8c290ff209e37c47f380c1005e074484c876921a206c455e815f234907460e881612349074601780c103e20a9c63b41759c3e018a089c2e106b504460e88718814f15bc27d4015814e0a8438b806b002a43ec81c90f303e2030c13792e50e3637c43fa8fc8802b029c38b806b002a41348918df11fc204443da90cd0ed238c484941119be23f8401780c30542018c3869339022243343b490930342) (q (ReplayFast.packedGroup 6 0x21438385c3013a0794427c16d104f01fc040882721e11c1e34882e702623f8201bc0b1003e055c7e188af01663f3c01b884f0b860e84058801f02ae3f0c44a8ea3029e3ebc03f8707104e076c7d28843a13e068482a4827a106068481f47078102441c7d281db21e1170e457889502623e8446140378162007c0ab8fcf1d4622bc05980811fce0e5c01b88431126062444f837f04e243c201bc01f0162053c0ac8707006e0c7e1bd8fdc806f04c442a81890d220b9c042807f00ea020c04085c306ba41d487c90370f1e1e4401b87870fb23e84878831f117a209c91982a7099614cc7e3854d119e0304032848d0b064aea383c69105ce04c47f2884706f61c1a7f2c01f031209c47f24feda4e220827f3c0b1003e0d340a74fe5810243d2383c31b0d661c1c4094fe183120d74938878e9fbb0e2c4674fd7898611fa7e7c01f016205b40a74fc98aee15327e1c08501023eee26c85609f5f0e2c4834fa9805e01949dc87f4871b0e3418d4fa591c614bc47d4fa18d220b9c1bd92809f3b06848224205840a081c33f4f978faa1f9c2d64de5879a37927c9c0e91e653e3e233846b0ad23c1a7c5c2ad03764b9a7c4c1c706c6065a7c2c6930dbd3e0e06d8f7f838202f27bec0db038602f27bcc4a308413dde24a84be808f011c039481b9036201a7b6d1eb04d13da655e91f09ecb40a40af90129ec34a142a64f5d81ba033c8134f5b886a10ac86e4f5980a204aa7aac60504893d4637286d49e9b0ecc0e0934d073d06360d880e90319394607481b11ca204f27a5c0c9090e3cca7a3c083057a02f27a1c0c700c53d0607280e920293cf615b839e9e730f1479bc6f10e193cce02c93149e63175c797c6a70cfd3cb605780ad0c75234614f82cf11a24eca795c29f03de09ba793c1c501e6055a791c4a108413b9e24d8ee69e43071c1b182bd072d3c7693687a29e330e2c94c4f11899214642754f0d8dce1b52785c56b09f13c1e26c855c825f03b40cb4129825e00640944f0389f23bfe33c92609dfb134c93d4ef7857a0e7a778c4d309f13bb606984c09dd318949304ee787aa1072205c6250d79100e201801d08153b8e35e866d0bcd3b862bb85ac9dbf159c26984fa9db70bac92845538afe154a76bc4d309fd0d7e1bf835e9da70fec27f4ecf87ea3b3626884fc9d930fd42804ec58dd21702758c2df1d570e1418d4ea389a213ea747c3fb0bd53a2e3c7926d033d3a1e28e92a69cff174c9304e678d52052428b4e6187ea4982721c5d5005538c62bb854e9c5b01c42284e1fa51a1f5a1b0c65d06c1386e15e839c9c271f9c3f486ef101613ac32b86b29bdb37b41814df98baa174c0154ded8cb21aca6dac64d0b61314e34186d4957f0dcc36a4abda7360ea254fc10d035525f69a7874c927b01e403b81a8900b202c35947ed899615423dac07f019e02f23b2c6d308f51d6e2b485608e8b013c04a446988d211ac1e781e88e3f1d140d8871e8e8b1d1485b81b922111d160db81b3037642f2399c0dd1d0d1c7e0da81b321b11c6e0de83168b8f171c7f282b11fd51c560e180dd07951bce98887148c7f00d4063843100cd00ee061803a8b8f0a941518ff08b87441484e81a120a516f602180948aaf126431c43bb8b2e13642ad43b7838a03cc0cb43178aae1dba148c5c70d96170a12cc33f02ad05ae0db83150275027626c85650b22156a01ec3cd0a2601aa01dc03b0119005600a803d013a448c06d825904c21ed47f0409d807a00541dd809d02d603240608291208243cc15381f102b20edc73f90c10ed203ac895835927661dac3ad86f2852316f4004829120720c5c6da90768523002415381f105220c5c74790310ed238fc3b29052862f0a9c0f8937d051a09bc399863e8523314c7518009054e3ac418b82908b7b416400485bd21be057c8e945bda2160a9c7588317236905ae38f801502d6005404e803d0e3606fc2de471b813a026c05f83bb007a056400a83bd0e363f0c40e80e912fa0a9c0f88fed20060d6418a93b30e8a1dac3b693170f32050c2bf83908eef14140a145bd817e0564716409d813a43cc04e85bd007a0edc7458015077616f404e82a703e244ac1ac93b30ed64d6489d8263227e095c21c91170066019a3a4c5ff0c0619fa1dbcded210902762de803d02b2005404e83bd100a06fc85c815f2219027600a80db007a05641de881d002a00f41dd85bd077a02741db81bf0e921ddc86a4749854e07c41ac93b30ed64d6c3a493290bde484412b90db218e00d4717474983e20a9c1ac93b30ed64d6c3a443b781b61fb204ec015007a0eec06d8159076e0272454c5db0cfd02760ac83bd01391fb60ac81de813b0a9c0f8805b00f620140d781bf038602748da91b909124b8204ec2a703e2016c1ac809d27661dac9ad87490fd9201606d81de8fdb437c24490e28e930c547074743816e077a148c291213916f62de871e8e5f4ca41ac80890ebd16f61dd803d02b2005406d871b1f920ef42de81de8e5b0adc16d45bd854e07c402d807b035e07040df81c31fda3f0c801835901d20c543b38744876f0edc40e43bb877644721dfc3d907ae19fa1ddc015007a1c6c7ee80db176a2afc865409d80f60aa41ac92c281134cbc9d9403d802a24f404480bf013a00f438d8fe101920304891918d209a43ec1dd825722a10eee03f83bf0775) (ReplayFast.packedGroup 6 0x3a1e2648e868fcb49cc3f252c7820a4bd2786c6811e194b162d884c5898a1ad2961c81110261f8c3d392c18b6219441d652bf90361aca95dc6090c3a106a95cc2d505354ade25b85c09d0f043474352b18c36179a743c68f1d0d436e86d91f0a55f1f1c3c19278a55b0ffc953c2290bd54a66405928e9f0b18bc7c2528d837a02f2942c109021a24ba941c21f0bd54a0610f85eca4eb14b42978d1ca4e3087c2f35269843e0a6a92dc07102f9494e31385ec83ff07fc15d827ea49f043484452418a5a14bc28c8d00a47f148c4dc523d85ae0a6a91dced50b523b6291bd29509d548d6296852f16c148ae297853112c139b60648e6c9e331a5c78c4115807e04527c7c49f1f1d44263499108a45313647334f8b80b63e2a04cc2ad013146d634791b4a44f00e4046513980b644e282ac1b520a93fce3428ff28eef06e43bb4f7781be3dda7c1c2b71f05154e2668552a4470aa497d47fd83761ff22b1c6a10ac505a60df81689eab0b0c7aa4bb5870a4a1a399c1c30e651fd606d8bb48fe703043fa400980121fca756c0790d7e01f492c8eac9f4b0ddc7d2431783920c5a026c04d0455487e25282bf0179486638291f4a42f01e403e84c709a6154447c520d8c2e1af244dc109113504562738114a41703ac00c80270812431c203520785d60dc41b35205893e18e615f8638a3e7073c2d0504983e241228ddc051025946e63068dcea36b1474264850a9087210c8834f9d9f3a43d28d4c56b09f5469e30786131ba1468e68f862f1a3146865ad8cf1021a2952688cd150c1a34428cdd2d5028116f60f682ad0461033606685bca32b134c2ae5193839204ba8c8c0c5091620628c6c67f1c46462e2ec802a95d71a2c57586dca30f0f347505185878a11728bdc5f920b11fee0ff87fa8fff06fc06787fe9e8700c47a1463783ee091231ac635017618da8bcc6fd0ebd45d628f85250a5635b28b7c1e11fce077a8b5c56f09fd13a626584e8a2cf4a0c36e51618ebe09ea380c7010d6945761888f20a2ab1a0c7f35151875a16c48a6c7e30f4944fe1dc86d4a1cb0a84872513d836e434289cc07b03e21bc289ac6a9066944ae93091278cf213fa891c56f09a213fa88ec5d124c1445e2c3910f8f3a1ce2885c1ed0461442631785f2a20b18bc1c28f84a1ff227c26150fb8d1e1aca87cc0c705421ecc799870b0006018a87bc6790bd543ce37486d507721712878c1f1102d43be1539328a1cb06dc9e250e390364a3a86fc69121bb4d0c93c48ab9156067a86dc80921b31dec93c50d58ba2179a868c2ad2789433631786dca1971dec18350c78ade3a8a860c65d0cb2141a769c4d10ade3b4a85ec68b0db9420e0f69082a1730dfc94f4f9383623e4a413c8270d6942de3be819e9c2f0b7c70b50ab86f20cd2853c23925aa050a39ac7351045428e1c29287213b0e9c84cc7a71049423e16f8109211d424e3bd8302a11f0c0c842d26d0fd1420e1508816a0ff19e433e8208a0ef0bc4837c37306cd41a60f682af04f539b62578e6d0f75010e02180cd00e5417e00e8023005247bc27e47af8f5e1eda82ed24108394166251841ca0af0f3c23250558a920642829c1bb05624e72827c1b101d2050a826c0a9079e014c015416982d20542824c2a7047111860db8142877715a423083baa08f100402885eaa0832af435a503fa3fe170281ec0dd0b8940c68188790a07340e481e8931021229b281ec103021a26fa81cc95b141604145bb50318fb215320d4d2750351400e360836f0da93ffe34686ae9fe713447f8c6a90cfd3f9e374924e9d073a0c2284fe58d52145a449c6570cb2224a7f0c1c11e8d3f7634586ae90d317444344fd785de046c1874fcf805647bc27d811903bd0fa61f483f900553f1e1c283a89f5f030401788189f4b01fc04182270531133e26780669187041444d48698c324982432c0b50152021403f8fd68ac702d40588085010219bc2d18562907f12dc2e4482790121dec0cf45c3806e0d3c41388650b86218c1a2885f069a20b41738691107e219c29b8109123d20fe41a886b068a217c1a6882d05ce020441f88c30206062418190690f0604e44098869240a227c436491f860622ae3c188130d65219603f808310ca0b54455821f0529233e16f81030605230e00f8017069a0d14092489f8ad63a8a440c8090ef64e1a18fc083063e22040d0907e910301fc041903c909f14c4420c4cb09d520d604280810ace213a417c841110220bc0868834910304140818880908320a442081091095226e264851f09d5225626585310212224e2758877860621d63c187c690af01fc0418296909f134c2b0484780fe020c14c4037908e00da18dc5710a9900de18d8037003e02c40a780b3072e213c1a988568e0f0ddc383484f82e2213a18dc8af0636211e058801f029e00dc1a8882790ea170e1ba807f0106209a18fc083010243ba18dc31f113e0dfc4494037915e00dc44d838b123d00de01b831b0b861b4c03f8083104e20fa2e1c0b101660e842e1482785aa0a5a2e1c01f0162053c0b6801f04e2209a18dc037115e0c6c2e188928e0f086c14c45c38da601fc0418863052e0a64164820b074e1e843bd9387043621da18dc0370da622bc098807f01060b9c34885c3108e0c6c3c387a3074e0b2414b883e8b8702c40598397115e007c0a781570152))) (q (ReplayFast.packedGroup 6 0x526e07b867e85df0bb4177802aa5d70bcc9754afd959e2bf42968ae4a87f02e420e52eb85ea00aa4cfc99f133614f4677499f8a6e14bc4cf51fb8d1647ea8b3c68b22cd43e602d90f8987f30fc1c58bd29b0f15e46c34d6f9ade4baca1f8d6ca9333f5c18782ed0055525e1f494958d52137417a867ea92713342bf8698a9230dfc1c28bb2982f305c5fd4b5996b2328465c852d19a12d665ac85330a5e326aa43d32b290e1b7aa47c37b130d52362b989d0a91730c41c58bc4a9130e14a43c37f177d5216665857719a1520e07780f10cfd52060e185a2a8ff0b8416f8bb691032204947547b86fe3e1294cd299217951d6a3d94750a6a146c4e8547b9aba271c2948cf6a8eb340c28f89a6a47351ec28e8537139933d667a94750a6a147c680445fa45e11a422f9238927f51fc2998537127d51fe564853f128151f6a3e85330a6e268aa3eccf30a7e270a4dcc5330a7e26e2a3dcd590a56270aa3cd4790a66147467f547999e6149c6ac42ff85fe13baa3bc6a50c1133d66ad89c50a5233d2a3ac9a50a36273aa39c66f09f151c605680ab073d51be1e6841ea8db0e141d3546ba1321b7aa34c3851c524caa954c69f0dca4aa27b0c6950afe13347b086dc8b4b02bc2d25467897212cc05e546593ba14ac6c554638a4614f44e554618a46355aa2fc67928bb13549fd545b8d4a19fc8c5c5d7231550161bc9404a8b30fac27f45098d2a04e45da87c10a114636352918ca8af2d0c3958b40a57f1a2c95f54558a6e14744e45437a86e1de2a29c2650fa2161aa28c2df02120c0aa27c61d0fe151361d48f1d9e3a0c0aa25c77b0e75512631487f0a88f15cc2d65445877e108aa21c5170942168243bc10910ed510616f8894a3f747ec359543f8a7633d2a1ec6230fe150ee07b8152898302e4260543989b619fa402c5770d1614bc40287d710423f2494f817f06f2481aa1bd2730a993bde9288ef706cd4e76084939ca86b1274233543389b24fea427c109109d4ea629b93a88f571bb43d583e4a4c7498c3595135829244d2797c6830ba23cba7e4c4cb1f9150be11185eca8530fb42f54d6f9ade4baaa12c52f0a6614dc4cf52358d221a345fb4d6f8a6214d46864c979ade14f44e34c17982e14b45f14b619c7e484a5accc9719652d565aa8b61172e14b45be4b5596b248d429c8b5496b32d642998b74992f14e464b4bf397e614cc5ed52eb93c2269429689c4a48350a492092eb284950b617c8364a85350bca169428a85f35546b6852719dd50b628e853319f550a6686851b1b1d50966ad852119e9508e2ea82170bd550863098b5ea83f184c5ac541d86ce0da404182f8a83714f4291853913395066a0c852b0a7e33eaa0cc99f0a4e2722a0bd1310b5244b217cc2f705f200aa7a5c07d1e954d569aa8480a827034c2615411856609e22f4c2230bd1503e1e78466a8171a2c48f54098d061b0417b85d50cfd501e32b8550a52b4a542a647358af2148c39a90bc8c371a9c12185d10c361822a02c54d02fe0d9aa01c66f0d79427684e86dea7ff17542e8905ca7fb182c78153fb8c12128c20d53f98af2148c57553f787ea21a29f7c6c100560bdc8c64ef18ace3bc29f3c5790b594f961e7921aa7c7184c68953e1a5360c1a9efc81323e14f7655988cf12914f6e291853919fd4f3636093cca68315dc9a053d9870a4e229ebc10325f94f5635385d90cfd4f462bf85771b1d4f3e9288367057a09e29e6c2f11fe54f2e2bf8d8aa78f4bbc35953c38baa085c2f34d4d8d161a346a653bf8d4a19fa9ddc6a723194ede2b384d3276b015402884fea75f498c7ee4e17870a385a9d6c10909d54eae02a8408a753042498353a7820a258a3dcc1990f720da2865c8090206432a9d2c87709e1390e2f685e707fe390a957d2af1e214d969b291f0a743021c0d6539d90ee226a9ccc7c70e82058a9cac2df06014e4628e852f1b15127e24f80bca71f14bc9c6c10d260d4e1e1648292a70714bc983c893260d4bf61c292fca6f7021c14d5379821a4dde94a84eea6eb370c28c8d96a6174c2c5d3536f87aa126c2334e299c5220929b6c21f05251ee60cc87b8a6d3147453b53678a3a36329b2c2df27214d8e2b7846d092613e426a84d308d52afe3608abea6c302bc235535d833e0c0c16f8bb8a5730dd495c52e5a5ca1aca9abc74f03594a6e94d86b4a6ab11ac2498482a69b4d2c684853f13b94d2e29c853d13414d2605c839ea68b195c37053418af2360a3c7c78f0d162012786c3751e194cfe0768124a67b12ac2d8533b8a72149c6c65337870a3da299ac4ff01fe069a8a6d14d07594cce1bc8318a5eb1a2c97a4f518d023d42998c4db00554cb69dd86b2a5eb042497a532b8d2e0e1436f532987ba11aa992c19f25364a3a94cd29910414c8e3068ffea6430fcc940531f8c261aba98ec3f310d14c6e1ef9260a3f318bc30691f8a62b0714986c0f303314c2e1c28b24a61349945af53078d6648de404877b0dde48da982d3910d694bfe32783a6a5fb1df493c52fb8c4a4a0288ec61722394be63e292f8a4d30b5493450cd8d26433297cc52d09d54bce130829a99bb18bc66e52f18c5e35e2976c10d021224e2975c5230a7233b2972d0cb10114b8601582f909ba19fa96fc10d0212249a966d2cd1b914b6e93c92d99e3a0eb2966c5771b714b2e1d6939b0d61) (q (ReplayFast.packedGroup 6 0x95412f826301ca382c7088dfb1bee380c06595b90df6491c3d6811502d654b409f85431c0e20346f78abd1e4223446ff55b983da0a843b18231062a56e470355b5ab2a198433381710a2d565634186851aae1f3c34095950d0614bc6cb55958d06362a3e7c42502b21a0c34285a72b6a16e4add95950a821f3c3d693110e22355c0388451084a056419f851304c656f47448e8d1bd654160649504ab7b52c40db809b27e638447038e032b732aec3258e20ab2b01c4ada85b92b76169c212815909ce382c7b7803100d21c2c98895950a2656e474455bbab6a16e42d38071084a05646e8843f1c3a3e3401880690e161c4498887ad0a8256542898e972b7352c40518e6cab6b1b3c36485c1087a1b3c36485c11ba256d427395b788863dcaadac6cf0d9217042d38071084a05646e885410f5a1c442218f731c3a00fc03455958d065652ad9c6cf0d9256c60ea95af8b2a1712ad6c6cf0d9207540e785c4a3434c3477b4abd8d222af257ec6810d0a2bf26e8cdd1234156ae0248e48ab531a0c3428e48a343565c8d086132b4d468634186850d0e14cc8d055a78d061a1467855a58d061a043428d74ab47198433381c3037e145a81fc593207d5686341959b0a6e18344f2559f94e6042450855938d0a1a1c4174dd1ab261054acf95a10d021a0c6e855a18d061a1cacd8b9b021a2a32acfc60d2b2d567628985c4ab371a0c342860d1ae156663308667028e145c0e1817cab2f1a0c34086850d0e35d45cf810d1521564e34195932b2b1a1c5c1810d14f1564e34186851aad564629b89caab1f1b3c36484bb03b217229c3c6a7066915561bd91ed074e09ac9c343db87b61554235558da326156aac5c27706d53a9e00d8ea6a7e3031c9f8558981fe3a8aa72c56f07f613e2252c4a529c952f60e494bcab0f0b8c181558580ae031c14f8264ab071f4c9f8550b8d0a1afca8555818aee42f23d7c3c508b21ebc1f2557f89a23a8c27c805318d555f62688e66aaf7227c2b5957980a613e2abbc4a51d75001e00980071d7f3afc3af557581da03c42ae54f181060afca784ce1855a08da5e7cce118760e2c5e75573857e09faab8c495084155be2b78500aadb42647e3503da07a170274ece9d034238aaab5d02d2ad319248174111807204449135371a6e21c3aab3c025024955960118406aac703a409e5561a9060492aafc5470331557624984be84e74f4c139555b887a461a635c0eb18d5503e249940eaab31ba4a80555180325542aabc2e706b955563209166aaa707240cb503580f601e481a48d183de234289cc2a7227155460138406aa9f00a401382fb1c4555360f6827aaa9711b425f5417a82e44baaa4c5d10c2e179a0e2c0f30389551e24d83d508454ac61e79434a2c31744958431d80b2016c18e5139a2724582aa2c0eb02a5550e02a822aaa831b943f8553f8c9e428aa9ec371061d0f7633c855d0ac20f74a1a553b8cfa19c428b55398ade120a776c46f1dd954de37286bca78f333c9e38cb49fdb1a5c7f692868df30f1402086f8a5bb070496e55358a221434102532780ae4c9aa99c5fd1bc954c60dc850529610f2e0e783caaa5f020c15d80bcaa5b06c409e552b89ce0f8a232c0d3092611bc04a801d08c95456a8a87a0a32b159c8ca5529818e019aa93c71100c9549634a8fed2711436686c881eaa4749bc0d35521a4fa067aa8fcbb52a3b4264a53551b90221f8ca8cc6510b61545e06583acaa2b1e34a885513821a49e2a88c2e106b9543e29e94e88a0f1324283550d8ade13e29e3c52f278d542e2b386d4aa130b9c1bd8318a4d30dd493452b78ada4ada913c0c3244d3dde2218f76a98f1594a63416981d605a2a83d25900211d9e02c87669d370a9c74d520d8d3e4832a82c42b006a0192a81c7630e22018c002827a9f2701e47c952d9a5b2067aa80c56b0b9121de44d82e110ed53fe081819ea9fb011403954fb8c3e1af2a7cc2410c1153de93093c307d153d6086819ea9e70ddc36a440580a61012a78c0dd26d553be95194eda4de067a55ecabd0d6153ae17094e98206247aa73c4cb020a49de27592772545539615c8f7c9e3b3c74a5345e985ea0bcc2e8840f07d217a4975481b90363f72a71c577250d538603f80850901537e04080850ac1537677385cd08f5536e0a594d9a956145aa6bc249066953561bf877ca9a71d1c98b904ea9a31a9c12193faa99f174c1f79260a99b093419a54cb86fe259260bc1cf07392f5e5eb8c16a7a3175410c85e69b0f4f446c38da8a95352a467354398d5250e2692c53d1a495326627853f130d531e2c88f06a31b13448c654c587de530e26a84fea983196437054bf8102020c92854b3810a52caa5ec1cf06cd52e635f94b8a9770dfc1ae54b9a5d63fc2a5bc37b165150ce33794329fe313647f8479ba8ee106a2afc79b0abd07160e28150a96b0714079814ea9670f3c015549da93a311c2998c60a93b14bca4e521ba436174c1e785eaa95f52bc84454b181ca04f2a57d0c3295b056c7e9542b857a09fa5f9d42b00212f5e5f9853917ad1df63be83008b4b02ac2d254ab89421072758c6971d6152a6649837b1855529e1bf83a8a94b118c23d4bdba86a15825ebcbd717b614bc5f154a38d4e4bac33f4c3fa91230faa50c2b50c11527e1bf8baca8370f3482e5419a8365062a4ec5391885) (ReplayFast.packedGroup 6 0x31c643f89c6976f05347f24a0d818e057c70449678e624cbc911491781823ea2480c04b025923be029812c91cb0abca1848e1809e56a21b5c36b038e0d9246dc1d50b8922fe4998a6f0212283245ed4cb12cd21fe97693a7142521f62658e1f0a9521b61bf8385176d218e07c819690bf0364a7e484d870a527a425cbfd18d20dec65d484998e2301c1bd8cc2908b45342d6483389a24efa418c43d24c104ae095891284b309640be412b90e6087c8b0812b0c1a245a417c22122c120a6414851d0a5e23ba414c8e10a462392264c4c90a3a13aa383c07f01061c1a34ecf9d2111158e2b783fb29c1157e1fa8312867315ac764431faada2ed2095c91b016a008c00f80170042182c095905d08461fc4365833906a60c7a19cc72b09a213e41fa88da863f182c011812b016a108c3f886c30abe1b3434e834b0682020c03f8563052e095c14c412b86a602d4011812b08361a7c34e80b1003e182c18f883509a21af4a2186cb2afe0ce40a7431f82560d3c34e831f016202a40f280b509860d2c00b801f024e02a4039882f1052421c21b887f10662124329886290533edc3298fbc863f0d3c30580a9016a008c05982db04ae1fdc0f3c07f01061b3414c412b869e0d2c20a869f016a008c00f8017025624ec36586cd1e6e0d4c09284fb0cf24aec126939e82570d4c42f84150d3a02c405481e7063e04ac44582e1115d0c7e43e88bf106222f443b88a08257005c00f812b105e222c18187810ef61d4c3d0831f10522134425887710890c7e18f81a712020ea2435c2490529217e305885f016a008c36687f690bf02cc0588023002e020442f839f28391a7605a80230c16246caa0841b2552108a1c6c69d02720e32433c2e11e39218e081908090bf0bc4a5f482d816602a416d456390c621ac416885f10ce5104436455f816a02c404280810ac654dc35e86cb0abd158e04280810cde158c7b7c5650ac13cde05a80b30c753bee36587f086d3020c040837306d13b6e041808106e23b6a772cee70b9a11fa768c56f07f6449c747475b804e137c3ad95530ab53b2e1b98ecb04ee50b2765c02b032a5072746c401254d034614c80d1012939d62ea82191d1d39b61bb821b0525391e1bf946b294d38ae1bf9515294d37fe9dc87f2807f10ac01f494f929e25ac08689229bdf18345cd4dd187662aea678c0c9018e3d12677d4270c110c06072813e83e707b40f98300846b07b411a4ac98d224d0c9ca446f88de034caae47719e9e3be472287711e35001e00387cf8d061a1434390388a8319843338599029a145a065c6cf0d9240fc05e4007869a001a01fcf7300aa56a2003c0071ba2099c0bd8edc800f032c6e886830d0a1f3c00385411bd633c40ac87cf019600fc00385411bd601a438592f70d061a04342862b04aa097c1318ac90bde3c2477585f919de55326f5c42f086a3dba2a0c0cb0f9e001c0ac8dd10d061a042a0842f1ee618ac2fe85f904be098c2f78f091eea3bac79f9069259e3d0a2a0c0cb0f9e001c6e886830d0a1504678cf731593139c678454182b21f3c065803f00d21c443d6870d0eb21c2c97b8495000e1a0c36886810d0a18ac2fe85f904be098c2f78deb1e12139c2a085a7159137ae677827b002607b4a958eea99df0abc1508f52901b07b4045c2a104f5001e01f86610cce001c04581710ee6145c8c3408b8d0a1a0c201847501fe1b3c0be846d02b21b243338495230e00f4acc85c50ab6130c98680bf1d3a018c3869339011638aa003c6850d06100c01f80ff0d9e1b2434086872b52006c00b804f00aa11fc3b08ee7000e05f42e4803d16aa1d1440684351da12036677810d14a5001e19f81591ba2198433381710a2e001c21a80690e161c3497b9339101a3be42fc82631df6192c772480d9bd609342fe8f55101a3d3a6f5c6650cc237ac13484a50c1137ae2f785f904c6203478090691ea52036913864b1c8d001e2f780571f1a3a347778e3d0bfa17e4072807701823c3c7c8806303da41a40038f368f9f032c3e7880d1c16139c6fb86830d02374470e862b0bde00fc19f825504c637ec701805b054207b413d875f2672569c2138e111bd6489c6f14deb892a1b3c36480d3098612fc2378e0d00fa0f1437880e501ce37ac6f781712b3a3c9a564cac9098612f4047829a901b1f3c6fb80cb0d061a046e88e1d0c5617bc342825504c637ec70182a103da09ec3af9339244e378c0278e748f9f374412f8e1c807f37443418685005a00c401f8e1d1cea382a3a2d23b1da1032e03880cb0e8a188419f80ff02fa109436786c9087e110c2e4880d1db23b2c6f98ed1007e1f3a406c6cf0cce144c2ce8f272a8e15823e7d23b091239b23a2cdd11db9150e23a8744822b10f4adb40cbab6a565419f8071084a05646e884a10a26032c2738115006201a438593110a863dcc74b843d01ca54b437d8f8d1d663d9c0408abb1f063e9c3258f4e8a87109401880690e164c449af843f04be098c7448eeb1e7e0394a9686fb1d523d5c7908f2b1e51045670e843f1c15032e06580312b2a56d42898685082a0cfc2128159019601a438887ad0a8648d43e78dd10d62204c3d3870b262215c440686fb0229203674b844304c63a343288e808df706dca5841158d061a141d493c6819701c4aca95b50a260cfc21281591ba238746f5843f0886)))) (q (q (ReplayFast.packedGroup 6 0xb1415f82c3203e408480e901b0afa0d6402d80f52a9a40ac7c7902520aa123497140f5808e022481782c320360afc80e82c5204203cc80a85ef0e5d022602380f7203e0acc15a901d203602243af80f50bde43ba07ac04701ee407c15a901b00b6091c079901500f20abc044876d278209f481382b720420acc80e835901ea0db405d80270846107492e8443205640b436d85f1191902260799015008e03dc80f82b720420acc80e8359056a406c0f882af011103de07b901b01e6405402382c120420aec80e8359015a026419483a308ae405a194c57d11a2192431d40f78afa091c02380bb01e6405403c8027065240ac24880f71f5642042f785f10eee1072840c57d2106420207bc24701e6405403c82af008e02ec07b80f5004e389c7128333257710949228f41ab3240b2199d431264e3d042f78035205a37948114329804e0ca424590270a264daca7e43298afa011c05d80f701ea009c7138e2506523eac324864b205a409c22792448653091c079901500f20abc02380bb004e144c211841b0bde09e62129430848f011c05d80ad01e6405407b80f5004e007c0da81b3205640840e8902f0132389c712949f0a2640b49218422808f007c04c8279017a405c7ae8329205e091c023432984f218f47128e2701ea03dc3a4427984f209f4a9a427984f240841998329207d0cce24d80f3202a532c80d9025090a01e4157805b0e520ccc95d8549094240aa95dc48508b509e613c84a304f203dc07a8e271c4a1d2495d472f855e07c439752bb8c7a09e27c7cf8f2575553628992ba84f3007c04c8279017e09f405e9535892a409a3b6c0f501e61244247902b204a4974aa34279a05e03cc80a81b306f2532c80d805b01ea0abc0128279203a07c41ac93b300f20abc071876d265e4c0c9e08191091e151c92c902484f309fc8378278a9970cac07b80f5004a389c71282450c0f1804303867e8c7740b41259018855f0abc31d902f054a532a31dc4a3055e0a749f542af853a406c157902f0c76406c15784a3205d4e9e157902f013212649d34f4d82b23d9480b83291e9954b60dd903f065240829b5c4431d414c06245848f204e4c0481242b189160ac4973523585724daa670c31523363382868c4352051382600e80728b7b1934816427d81920e0204cc0990701096e00790168133382404c954d20250266aa9827d20360c5404c9235202d026639b92c904fa406c18a8099205a06bc86885bd018e406412d901e813309f480d9017037e06f40e09013202a408418a9553246a026439b9247000a4b2438895950bde3382976d2d127e53d0615788e49c1355b481046ff9eca3eaa13ed5352aa6532c13e857d818e0e0680b800f1f5509f6129857d20420a8c7d5959d0e261bfcaae902b26b2015cad3827d2622405c1c082ce8afb569c9888e09035e072c0e390131e8254b409e902f25da3d521c0c1af037e06f40e09235202640547a0902107020dec09e8079032215f497355a78e1654d4aced59d205a0944125901f27e24062aced4cb018e4fccaccc439205138261248e08ab2b018c03480c90862409cac1d2112045382680c8e09299548d60df81bd2026381480a4e0984a63eac0198311018e0cac8098e09246a4052ab6c1c1202d55760e19016aaa73d94aa6c1bf202d54d61298faaaa5b093412a901f29fb192481654cb849a407aa4dc24d293552a62829028a93f04ac05e82b72937192480f52ed8c0a140c01492bb8946108a853c1cb02ad091e06d82469d7f0f1422c4777888e40b2023c64b203d003e1298047204e1114007404784ce4bb4816400fa0361ddc007901d03e203540bd804700e6406400e802d20b217bc75f90ee8eef40bc133902d0c924aea007c4a301aa020c7f082bf204202f412382ad038606f4809902b062a3d0400787372592442c840400f8eee40a2006c64b205d002e0db8059062a002c973935326b6003c11c400b80160034853548fa05e02b42458491091e409c8159025082a49642c89220a88b03d4a4d5443a59e019aa16c503288907d60fa902ea84b389c7128487091240948158f372a8d503e1d88abaa793053c8094e5b853e560c72d93b2a78f144c81553c58c96409a103c4a10106006c01482072a6a528c21153b984924062840c25d20311296243848909164094815902f010a551c2529081203d4e9e15082a7203e4dcc80e539f8192019a986c653203d4bb632992bb84c2407a953c49d07b548d60de9016850302bc15e828105b543c603d90f0a2f711b4a07514d8ab24962472c5f1099e2392893c1bb036640ac2ac9014899f000400684cea10317e481691270ee64202893c1c3094210542d185b9210105be04d81b72026144c0e2815902de4fcc7d550818ca6409a835d0131eca4f1281fd01704e205c4079901503663d34810458d8a06144c81584c309221b6c0dd858c9d173a2ca88418da09e4f240c64d6f887e45ea4cfcd6f133e509429f853913793ef64f58a931aee3224a738db29f6f32ec6208ccd29ce293a7d4c5370a7a35a27cecc2119b60dec6444bcf979e2f341c58c38979f0e141bf8bb897772f3c1c2837f17753cde2868511040125ce45e948f132d22f645e89729e3b30fca544bcb97960e2c61b4ec982be0584835436b86e60daa70fc52f169214bc0868a46998732e4526810d16a1) (q (ReplayFast.packedGroup 6 0xd41ea9025205210d4250827d00ce194c140902c82830e040008099203e05040ac85e51ec9050600081412026198c80b41418e164d7c1cb9021262202bc7138e25036e08e4188832d064650b40a04239817e02b411c8245284a0e867ae9016872f02b41249019017e0264193824523d607ac72d901c87034ee401980bf00cd0cbe150857d000202649ac935b27e618ec0ac8f650622053a159d02d0bf240ba157d013036e41aa140c70b0f52121c6f28ebf204509c62179023092a3792125c3d90bd5003e816813b203e405c81480dd0afa1264140800f203a1c2c9af82af0496406a007c00f1f56037424c80010132389c71282b327e6019c0ac8f65005a00d4019827102a2408c80c832f064a11242f190ff05990ace21790230bf23792157c00101324bdc707831104e2404c18a9021058a0ecc74d4281813253c2125c0992a5e092c80e8f2b203109e61e68d6e8277098c81640039f5615f480f82b520360ae481785f10566407487787630fa21e6415b9021202e000c0b8809b800202640a8814f0a06144c188902b0db6414c3fe872506ae151c07b4003a0263d942be901f056a406c15b9021062a0ae481785f10566407487792f70e161d8c923827d204e026c670813b0a06000c03484250862461c811423980ae47ac31b901d203201ec1548033261d04f67c4901481ef47f480a40f5862240fa04fc0df2469011e0008021002e008c095902d0bf2110c82e40018002011c80d86050bfa40bca4d902c808f096c7d580010bde03d418880472026009c7138e25062a027c810809b037206c409a902b202e405425083b301f203ec790901d21de4bdc38592bb27e5027e013801f0032011c80980f5062a408415780010bde027c12d8fab01ee0c4404c813d203e0ec41cb82f91c6e409c13e90f1203a3c8480a80fd00f2137440b943103da109480c8281083504f6023901301ea0c54810813d0766405a09ec001027a17fc30184a3055e15f404f85ef04b63eac878901d008e404c07a8315204203dc18880270032007c01280991c4e38941cb8f2125c2405420d807904f104f6157809f000217bc023901301ea0c5481080f7205e192481680010bf617d481780f50622009c00c801f004a02647138e250c96409c9b592e1074103de15b82bd203e40742be90f0813f0e040238f6501ee027c0518485000217bc0239013055e038c01393f3084a106c281813d248e540c80d85fd1e8103de02e80a3090a03d418880472026038c385931125ee04f428180f7204e121c2458489094a4094817902b07b6406c18a82392042503c07040f7804e121407180a3008e404c3859311027a140c20d80f50132110c814902d0a0a40ac07b901f08ae12ec2d144578e164bdc24280010472406c3029568847300042f780f5008e404c04c831521de04fe8108f47203903de0239013003e026411c4001808e404c071802701ee108c20e8503027e409c2228fab1eca0004051809f027a4b4437f4001804e03dc20e813f204e11147d5843d204600d40238f65084a108c281901301c6000481581b9027a491c3888068800304fc81380f701ea011c809801f0132000480f82398f2a037c8109427062a406a000c02701ee107409f9027088a3eac221902d008e404c00f80990afa00040db901720423d740e8949f205d04fe07b80472026007c09f902b047206dc80b90211f06407c0fac64b03e908e601380f70846011c12d8fab1eca09f420e84250a06404c07192ed027904fe13e8047202606e424483810003009c07b841d084a108c281804720260abc071813f027a3ccc92380012a4d04fe0238f6481ef011c80982af01c61214250849b092a40ac8129027037201f413e80f702d63cca07bc04720261284a54902a81eb011c80982af01c603d424284a1093612548159025204e06e403e827d29524d4a07ac38101ea407c2be802708ae10742f7841b008e0abc8148f65027e491c3889503203617f4752902c81eb03dc813802708ae107420d801f013203d406f8e37246a523a07bc02708ae10742f7841b008e0abc13e902904b63eac230813f1eca10d480f8737248e03dc964871120360194002823888c3009c22b841b2052011c09f92471eca10d4388872e88af011c2128457248e1c4412d8fab08c2406c07b901f1eca1cbe2be93f28dff110c21e8f65205a4fa481143db808e00942458489205e40ac7aa82f5229a0f6c07e40f7813203d415a930101ed118612d8fab08ae491c388873725921094157863b08c2407c04f80f488c31094157846100cd18eea948461800a08c222bc0472026009c04c8e271c4a11848108457014606c480b9015001e03e407d8fab027e108c31d8749204e3d748178443293e40b209fc0472026038c2818f65027d18ee07a901f004e389c71284230e92003222bc0472026038c22b4461808e404c07181b708af04ec0b5c25b0dfd03d6023901300b20abc071802708ae0ae415a82b7056640bc80d9021203a06dc03d80f525ce09f48138461088640b42f890492592111439b8fab1eca05aa230c41b083a140c2f7846125aa412222bc01f013202f4194c0db202d091e126901a81ef4fac81740f5a62e4d6c0a18dfd209103ce16186050113091421183110a06413a02dc3150461011e15780e3004e03cc80a8079008e091c044902f0572) (ReplayFast.packedGroup 6 0xc05f825b1f56015c987802d006a00cc09a90228277000403d8079027a4072050c00b04b63eac7b28003017e018c80f80a107461f4c09f40a180c6407c00680a10276000c0059013202e3d740dc902b001a194c32582b303e904fe00190171eba02fc12d8fab21a24fca09dc063203e002c8098003017e02bc12d8fab00ae1ecc973930f21f21c2c9ad80050a064fcc13d8425280102860059013000602fc12d8fab00f601e4050901d202a457496940638652000a006c00300c6003209ad01903ee000c054800101ef0f3401540638016408400180bf04b63eac03182af203503d680d8003001a018e00182470741011e005816a801f4bdc118400b80060ca4814825b1f56002c21a8047204d002e0058513205640a412d8fab203e003c80d8003017e0cbc3dd8047204e12242d484ae808f000c06e9016801f000404c85e5203e002c00180ad1c4e38940a4850f0a2a08041228f550bfa55aa005c0030742000c005800d8652407a005c25b094e000404c815100060b240b880e08007003400184a1047e40aa001c003001a003c80981b7204206c480a8081037240ac0e8902f00164f12007c0630016409c023800304fa406c150825b1f56000404c815702a20c440ac800f0e164bdc1188237000a17bcaa38233204a08e4811400f80c6002c813825b1f56000c2be800f27e6408c21293f480c7002c813825b1f56000c13e901b0afa026403190211e8e407407a85ef21de4bdc38590291e9a3a5207ac063204200340059027000603d480981b903ea40aa07ac00b204e011c13e901b000615f412d8fab0a2640a481584350b520cbc3dd84ae80c700340db81bb02810036031901d0106002c8138003013203d405e82bf001903d600590270006128c00640638016409c023800304fa406c150825b1f5615f402b807b21e24b9c2f79359001e408c1e6806320b20032031c25b1f56000c13e901b084a0cba007c03508564e7a005c047000609f480d82a104b63eac2be805701321254005800f025602f415f901d00f6018c97390f126b217bc31f958280c7002c24a8099001e04ac05e82c520420afc80e827d20360aec0dd81b301ea10948159015202e383c967816e8017125412d8fab000609f480d857d013204ec09f82bb1e8e407407b85ef2422408c01a800b0f6e4d649ad8063026a383a005c13b092a03dc2f7841d0786002c812804708b103de0059025092a026409d813f05763d1c80e827d203607c4023800305420004877875f265e4fb49d9835708b6151c0c580f6827f002c812807d092a011c001827d20360a842be809904e243c415a813e84e3000c13e901b054215f4005902500fa096c7d58047205e1254199832d205a17bc1389028856b011c001827d20360a8412d8fab0afa015c0008099102e20540028311062a4c3c15a9012865b40bc3248002857740840dd902b0ee6405a09dd02f0006110ca7e400ba05e011c001827d20360a8412d8fab0afa04ec810800b2a8e3b9c2128443205a0abc4728513037640aa005c27d000640bc09d9021092a011c80d82a104b63eac2be85ef001610942678333224e4962005c27d000640bc09d9021008e406c150825b1f5615f43b085030016404c2899029205606ec15d902d0872239215dc13b20421d8402380030afa09f480d82a10a06002c809850f07aa125412d8fab1c4e389492282bb2a061f442c642bb800202640ac8325029d04ee24a825b1f56000c13e901b01323d1ca4f901d205a110c77385ef027643bc81192f7006a1c2ca94842f2051011e001827d20360a8412d8fab0afa026424282bb055e3d948108f47203a0cb48138047070240bc908848f2046409401a8ee700c6110c385902d25ee0e5e2f890ee865b0cb4815800304fa406c150857d04b63eac15d82af2042122c243902f204a02140e843818132011c817848f204a4c64242800304fa406c150857d04b63eac15d82af20423d1c80e85ef291e43bc3b092f70e161bfa023c32d2056000c13e901b054215f412d8fab05760abc810804703a10cb6001827d20360a842be825b1f560aec157902101321224248848d204e40bc81282c526310aee12d8fab000609f480d80010132389c71282bb029e0544188850f0a2640a4815848909221234813902f204a003c02383d5263210e415f901d1c1e4bdc38595290c7e00b481192eb2776484215dc171202d04d618880010132056409a93c881eb06dc07a9012850300cc033870b26be3caa13ec27d058640bc001825529f909f613e90270132125405e8023025640b42fe84430b9909f6001824785920954986902c847f54b40dc90128007000c80f413b8892552a001c003027508e621583c5273e1c2c3d48458846b07b40198ec1273d000e1238003025602642f88239205d026e11a80332885000e11f902f0256096c7d5809904fa406c1409385017a407400182b721de40843b192f70f321f44385809b04b656647d5427d847e09f481742b582b2053a13ec2b50256026413e409ba7e6056404d8f64850304ac04c80bb04fb38dc3239026847f04ac04c8239857208fa0a0d3c7202502261269029086a128402b80991c4e389480f82390846144c79b90131eca1cbc3859359262209f404490150102050405e427d84fa0b0415d82c32042407481781b700f60ac211cc3cd2046))) (q (ReplayFast.packedGroup 6 0x16ac3f386ef27263c42422c387172a149435f8b6b0ad2194455488451e1a2d3a3e5c3871c4e140c2cd8e9516be1f2c5d28507870e2e5429190fb100e1f245b58efd0a0e2dea3e5c7cb069e2d3a3e5ce9516be0e1c71385030b36398441087cb070e2e5474d8b7b0a32141a74dcef107ea2e7274ac3871c4e2e542909265174a0d4474a88230fc616b274acb4f1cc32e9c1c38b9527120d0c9854e27970a2e9c1c38b95173a389c5d28e610c163a545d1861926113a561c38b950c5e2bac2978b7b027e2daa730ce27174a2e9c1c38b95111639845d181570c5e2bac29c852f0a7a2d7c5bd895f1d9e0fd408c811f1bf24982730ce27174a0e1c5ca8e5b882a4c22713c353174e389c3128ba3219a208c3f1895f0d420e1c5ca86bd0d962aa493885d32956157c5bd8e4d8a6216b2713c95f0d421a0c1c38b95174e222c30b85d1082a2d7c29d84170a1a1af436186e72a92447433f8b4f00aa0be49758b3b07322c949858e4723821924851488986a2257a443c56b0e851ca61a9895e8b7f1a541bf93b121321b82196c627065912b61f384f8870f0e1c5b544a987e611663139280870f2f1c5ce8aa90b7e087c1c383898c4e17fa1c3cb9d155202245d1864d0c862e9c3728ba50d161ba45a785a7110e22245af8e4d095212b45bd8533263e47e45758809101e0de41c4930b06fe0e1c37787d50fc22cec9e0872905e24fb43ce906f02fe389c2c384e90fda0f8422c4e27a4be0f7c71345bf973a2f1c5d386e5174a16fc98e84b7174618d40ab862f0c4e47822dfce4d0b7e2dea726caa9173a38fe10f8e379d1e19e4a7245bf978e1b945d28b5f15522e745d3853301122e8c31a862f23ba16fc8a44e278112087c5d185eb0b9644226fec24927f52f1e6fe8b4f03362e743418aa9178e3f9a6fecba71bfa182c6708ba50d7a1a8c34f8b251746383e317946899c333840ab4dfd974e383c5d2868b0d62204c3d394a71bf9389634192009c1f383c34f94fa9c1f2e9c5d1862f0d26391c6fecb3b173a2aa45b586831ba315b455f4dcda842055c6b7d31d1739356e30f87f09aab15ac2e04d11974e2e8c31a862f2165069608284eb108213c42638b8d07be1574241817f010e0692676cba319c32e740448aa8991b0dec7b444998932018a5e3c56d16d52d86abe89b9913e13444cec7a91e15257608292190991066e50786c10d7e066c59d8189171923969cd94a691a30dd416a936c917f1ddc8f58364917b04340d348359b7a062454e48178c5e376a40ac56908c60fb424048018932130a3fec75f2672489a3f2ccbb021a293a3e9c7d30a4e26e23e9c7d30a5614dc67647d3933614744ce47bb867e0cdc09447b789a620d435f8685113e1644a63809d2af603b41e7917b10060a4471f83b705e24eec77347a98b822d842e247998ba24efa3cac13908ad0c1617083048eef0b04122476d83e244e23b1c18906f64a8c4be95568e87134475184f90e6f014c726472f85ce200217fc6ef05fe20020b2c05900ae0592392c53d25251c6e3d394a68dff32e41a1898a8cc70dfc9c4464782060424521463b848e176c935801b024911ae1ff8229012211ac1b9819305324dcc14d46378d064ab4a5c46038dd21b941aa45ff87e617b22fdd29f0bcb207c3c687d5254907260cb819d0392156a2dec48f1d7d16361df841a8afb006c01281268a2b02b43a1450f861a3d62267c8bf097712ec082810d12b912ee4e0810316f111ae241856908d611f2252c0f12661127e93085d326a91216ac68fba88c337e411385ea88b70ddc1139498812b033c025809488af040c0b1944b24f111261df841e87b71a1c1778bf30cfd0e86a488bc6870316b43f2854a86af15dc7cb854c8667361c6e64331a34e3442197c37b15790cb6a7b93c31bf20fa4a174329a72a49f499542bb86ee0bbc18742b587fa45aa159c6cb09050abe08192d884fb1ad40b1873f102109c636686d32b61096e3458dab0d16096c5c8869118221a3c6c4865904fa0cfc4ed82710d6a20243bd830301fe042444f8d6684e31a2c3468db70d1e362429f827084fb1a2c3468db70d1e36243098271882a341a12dc6910d160cdc6084247804e0074092423f820a04245044239847229a40818b72847304140848a06831745d40c585370a7a355211bc0850586127a112d38b12bd062e8ba818b1b1d07d625b81e8831745d42988d5a82df05bc4f089c50a32273a0b7c16f28aa26f20b7c52f247d05ae4d489ad0a5e26d20abc60d1745050616f94e8827f1344a72413d821a4a84278413b8d0e53ca09ac6c127020e7207ac3f12add028e3368e60814349f49434099844a048c1874089843e4582031c2c51efd011e23893e4801703b40cc4003917a25cc1c2838b12e9000607a8001274e409c150901f04c616f2000c00b000602fc12d8fab0002018c80b8f5d0912122c023902b205e406c1578dd12041018e000831100c6406c051800b2026000c05f825b1f563d94969406380060e84023c25b1f561224245902b205e1814044400d85d654f2000c047202e04d400680a12036000419880031eba002c80981b9205606c480a825b1f56389c71280890e36181a000c003026a04fc385935f0016404c0d89015001a028480d8063203e02fc056825b1f56000404c8f89203a4ee40f78e5a826b0034050901b0276) (q (ReplayFast.packedGroup 6 0x1aa426c86d10d8e15644318197164a0efc00c94ab0ba23c1c1668e9f09861d946a24029890a02741db83410b22267c2cb83bb011200a420e4a03945a29045018a651d5e298a1ddc09d07760edc2c8848518c93abe1708eae98cb0ddc1a0899f18c93abe3458eed123e31440868a2c9aa72cbc7768b6e9a5704346be4b6d94c620566958b6d021a3d02014c09d09b20dcc36986d10052009c00e85d31cb652cc40a8b249a832394696cd4114ca4e3c69648158cf60edc2b88373013a136436994df06ee0dd436886c70d9a17ac1058eaf04524bac93088150c16354c40dcb43165e2dbc5b6837f1035354e16e8f4d1aa6316ca6a8cac9e9b0b74982478f8f1e3a92783c6d10d8e181c19a4c65a072351c693930716d10ede04e84d906e61b4c78383b71fc92396472929298c753b445e4c3d821a262a51cc10d124d2866312927088c728f4634938f192502860508a2f02122492050c10d020625ea04ec48506ee0dcc1ba809d014230f423188039472055a231cf7f25fa055a050c09d18ca0dcc1ba86d3090a0ddc50c8ce508c60e2c6518b431482200c08685710142067a231cc6509520eee1b986d318ca02241dd8463083928661b98377090a1b4c04e840b18ca0dec40185712a3e3dfa401c4d91e0e156c0bf83b726a2145c916820b07aa126c92585eb087e179a205c37702ad02761bb815706ea0dcc1bb848518ca02743668803176228549c7840b177d200e1ba837306ee1214632809d0d9a200c5fe8a27271e102c615480386ea2f442428867144604345fc409d813a2fbc5e18be5163228646318bae813b1b4c3668c1508c602742c885c1096e200a632c48506ee0dcc1ba8f4c947328e40868c649eff055c54d8c91185235fc0868f6585be3d761bd944c9eb31e841d44f4d9bae335c5ce8c85151e35cc631c10d10cd28d6631951314693ba66428cd72762375a242cf4d218e0dcc07f848506ee0dd47744f55812204927a6cedf01fe12141b98c571e9a0dd465488671a913d361bb8b689e832db462d8cad10ce354a242c4d90da60dcc2af8ef107de0fec7518485286a200a795c1ed0ffa016a790cb611d45200e26c8f07076e200a190c3210731102e350840a9e23548485c4f0d87be04f2776c37f257d3ba66428cd702ae219c6eb4bcf979e3e72760ca8f02ae37046ea938f1ae53afe0d3897d1d4b0dfca884c7d966e318c63e8a35271e321a74ac67b0ce219dc33e820503fe55cc3044e6196c246a272dc1c90ac103e607c819c9c4f0e2c9434dcd8d221a2c6034d119b0e36f25b0c119023e00aa419c56b16c1126606e849880b70ab402d475b8d0a20ca231c4630eb533e603d958499eb031c9f94b6b8cf22daa04cc377013133b62b7945899c3566cad24cdd856e4b72249c4931dd92e9e0ae9530974b1b9495b4ba380ee40d25cac4d12af52e3625186bf24b23aec008454381a6150a5c2c68523192dee2b5850096d7137ca194b5f82ba52b259dc56929492c9635f8ff08fa71f4c67a483f8ada20fa575c5d327fd2aa617993d4941f0f34a61495f99f2341c2bc8d049117445ca5848898ec2461c23f485f80a24a423e5c1250252014c77847ab8362558a394c17910bd1c9602c81b70f9911c602783cf08e2101a373c4932a951b5e0e38f468b9f15ac37285c08b5715b425b83f308f51316305865519ba185c66b4387879a4ad21a8c1211d45069629e84c50b59066ea53939b0e49055e6768387172a066c5a781a5174a055c5bd852f06a23ffc40887e30b621a34328932c86a306946708ba482af06945d2835102ae50849fb8b9c86a30d445c28b6b027e2e721a8c1a5174a1a3c1c38b950a461abc404874f10221f8c5078387172a06945d285230b5a16c4a23857109562e348ca8b6b16be134c2b3817f07e24cd20d2cb9d155206940448ba30c6a183c5d3862f06a218948f345078af20c7a1a8c7290a0e2e141c38b950a7614c41a88b5e8a0f2dac1c38b950a322dec2908b5f07e249ec33c8ee91739066e1c38b9503362e14283852312bd141e1c38b9503362e145d38579069e2e945b58dcd15d611ae32193ae867b173c3d5427d827209f20cdc19b1d2a2d7c19e835196f61cac5b5433d83360e1c5ca852f0a6222220d2ce6116bd066e5078ba7034a18bc5d186a516d611ac5c684d90ad20cf41a783511e0e156c5d286d70db605fc23187cb0d5e2024554878d0336222c5ce86830ba219fc95682dd05f20d7459d433d8ae20cf2235c387172a15dc1a8433d9c4e141c5d28697067a2c921a8c1a50c5e2e8c1c38b95069e2e943458e5a834b06941a88ba516d61a2c7138387172a222c2d5880723ee560436f8aa9171a0de426c856907763c1c2ad8463173a11ac59d838b24522c92235c46b1d9506960d286e712bf0d3c5d246e78fd2202c6708fdc834b0e1c5ca895f0b5a16c42b88577094e12ac5c68b5f16d615a43958b7b025204143738ba50d1616ac404874f0dde0692373c6e7289e344274dd2ef21f53a561c38b950a7214ec444c889174939865ce862715524c845b54e278ae22e9c34585069adf192c1d64845846611423e5cd6f284116ae98f932316be35bc5d145078a0e389c3e58b5f070e2e54255895f0a4a140c25085a30156070c91091408a0f1f2c1c38e270a06166c2838ba50b563a6c5bd45ab870e2e544af8525108a) (ReplayFast.packedGroup 6 0x33344ed81032112067c094878109a23c2c5ca957f0e7e48242a181252186059c89d904501de030434482af11224d4c188837b116d1ec636986cd027a172401483730b2a4aac0ad80a106ee261c63d810321ea42240c1812909a23c2c5ca92090b16150c092913b1fa6411407780c1005e1a243d848b7873244ba448c29d05460e7489747b1917622dc62e8819053a519a344c6d10d8e123c8a48749242104f601483730b2a4aac2b8815b01420ddc1ba86d30da21b1c36685150b7245bc1ce80bf01aa033c06d813d116e261c63d810306fa060c344889f215a3efc4218001213631a401782a310fa1d9624388188d13028401483730d9a1b1c36886d306ea0ddc0ad859522de033c06d813d18f615c44c3810306fa060c05f8515073a16e42c98129048e13447858b95024a495c07180ef0eca06b43d887810f061cfc409816702c600bc44891f10d12324a448c5930a062f040a186a91fe60cd492386010e22107421280668f630dd41b98595073a49e41838bc104161aa419a81ff05291d9608187510e9a49b493983030cba152c229922f18b90df60d387510e9a49b49399294827b165428a839d0b724aac2c9813d199a265c0f4c1890206218a09ec37d0eca53bc6b3813d07be07a469d437d89a23c2c5ca889f024a03fc92b80ef06fa441c0c48a411b7a1a2635095411a8219fa1bec89f01fe134478582e10b4e0deca778c110d520cd4a9987f11b7a096c48f415b814200a4281837706e60dd436986d10d8e056c2b885950b264aac5a98b911122258c59f888f29ce06245bf90f5172a227c28a85b922de049407f92571efa0e7488880bf01c61d8c95190bb2202441c3a682a306fa49cc9a984870a9d056e050802906ee0dcc1ba86d30d8e1b340de85c5087606fc0e0953b245a2d4c5c88963167e539c0c48b7f220e3fcc40a40a186ee0dcc1ba80a1142627f44ff86d30da21b1c4728a110d4255040ad812909a23c2c5ca957f18c9056e44f95410682056a21dd03d18dd056e4fe89ff06fe0e6484f862520710286014837706e60dd436986d10d8e1b34344815b0ae202841bc839908764afc1a08a3a88771b4c366815b06ea0dcc36386d106ee00a434480a1073215c40c68eed0876227c1a08a6288771b4c366815b0b2a0dd41b986c70da20ddc0508e9f03be17241ce82b701660e643548e1b0252091c2688f0b172a4bac2a1867f052a17841a08a90831b0dd452540a186e600a40ad85952556164c36686c70da21b4c1ba83770d122c9421d80a109a23c2c5ca889f01fe0494075818d033e1e0c3bd88130f424a4ca538a4d0d4255046a09482831b140c514912f21ea063486140a18b2a4aac2818129225e4224050837f0c8d10ee1b9802902b6165495585710d9a1b1c36886d306ea0ddc3448b250a0616e48b780db0f6204a4050843b294e0dfc3cf91bd233a47dc32586e2814328c451780a11a4a132c275813127311ec62c984d11e162e5444f80ff024a495c07784d10ae21b4436386cd0a2219fc6a087f10f6228a451d933722ce18bc50a8f07146d1ec61708867281629320adc6cd0d8e1b44369837506e60ddc0148689164a06f42e0903d0b8a45bc0df81c11946140c0948d2502b610ee5228a430c8e26520adc4a711ca529c1bf886714c61e8c86b81092a821ec40ad860b088610ec5284d2594520284838909f20f206361c2818c8d132a1451e82e11a4a164c62a8a7509a23c2c5ca889f01fe049418180ef0f06204c344867f1a821fc454e91f1123e289c3468a971e5e2a4a6a0c5f51bc91a2634486a10d662a72692c5c1207a17140ef81bf18aa29d4651c4d124263c2a62ac87f13292c96496892512722c94350954118aa55fc26883131d462e54632c517048e10fc09284a101de491262ac92b044a26525b6c34112452c9649388e5126d298e541881b14e6265451d49f393e6324ca738dbc94830ea43d087a30ef6202c6f64a039722539c4b14995a5422102455c9891156332c65c922529ce2652455c9890d1622ac4c6898b12ea2716265810d24ed22ae08188ab260e30c24c4ca45148629344ff92f5124d06f636986d10d8e1b3481e85c5037a45ba431d523033d206e40d959f020a040c5be481b938a24dc0868960902b52dc59f4765820631c2379c10310cd18de93684848b2f080489a4559a98252ea242ccc3033e2d42046c6f301190fa61bd955687770dfc1bd8a26876f28fc2968a46859b529c42583a882d705ac53a94a7148505ae0818c71294e262a04ec01905f500a604e834100520edc2c8857106e612141bb8375059a05ac1dd8b6d082a35342ac83e9194614bc65343e98c161ac440391f707d242e4696455998a214bc62a43e9965e42e45b743bb96da182c40d83e90776328c6a08c5087d3329c2ac8c548777182c40d938f140505ae1668029076e16442b88373013a121426c86d329be0ddc1ba83bb27a20fa419f859702d62db429b8d248b2f280c40a8d4d0d662024408877b0fc6165c617898929fe2d0a1f4c6c710d23cbc17a83e88b2f15642d68c548ab3354c7768d2c87773514166c029076e1644242837709523b020cbca9b1b964e3c6bf4029876e165c2c88373013a121426c86d329be0ddc1ba8029068605240cb8fbb07aa0b3433d84670c6e3b02166cee7068613643638f2f1d81065e2cc85970b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12547f08175053e00a41bb81b10f561cc439c9247265e1e74072818f034233e40bd900c8343123c8f287970932062442a418f8f561cc497481b101d2063c0d0848f23ca126400b801f11c6220c096810d215d06863d5873127da0a7c7c980c320c6150c8c291cc82eb465c867815b836a074a071c02f0da61b3405f85c502b2169c014850306ea038c2328289051e056c0d9817102ea07bc0d0919703a6433a0f7d1632192074e2a4848d222e1eaa0d0c1590a0607bc911876b26b24c5c9f887ab030305ec7e24175a31e457c87081ef12ce1eaa0add1bf236e46240da8549091a161c3ee87d1262e33e43d58fef2466435a071c02f0d9a1b4c05f85c502b2169c014850301c646fc0da817121ae1eac92c8739236e1e74072c549091a161a071c02f0d9a1b4c05f88db0b8a40f407280e281df085410e802a81cb030c15181b3005e1b3436980bf11b6171481e81590b4e00a4281817102f61254077815b01ca49648709001227a45da0add0e9201a43948bf40ef859254bc43540e580f2152424694531f26015c7e240e385460564281906302ee05c40bd800120663ec43d580c7248e3e4c388848d092238ec82d9067046e412a05fc0bf0b7201e4050802f02b200a41bb80e500ae03bc822908908ca0a24147828d1202150c89d9125223644a4071913703de00cc79c93f081df017407f851302f902961dd80a5149d03962dc802f02b2140c07292470f56056a072c02f0b7202fc07280ef02b73f4c0b990c281df039c05f85b900f200bc014805901de4114232828f0a8644ec88d86f9226d03be82280ff026205f4144828f04a6446c0f781ed22d103960ac80290a0603943d5924701de056c0bc8fb105120a3c7f181ef1fb1056e0008289051e42540f7908c81df0394074805900f203bc0bc908881df3ec4232828f0a8640047ec86f91fed02fe05f802e81cb03940b681791f89039683881731f7d02fe2dc8503010e05fc0ac80bf0f56430c0b9816d1fa61a740ba40bf810e05fc0ac8731017e4ce40bc826104ba1a7489481d322350286017837706e60dd4369957f030a1b3441985b9113e2e5405040a58716285a050c6d10d8e029405040bfa48e1c4475b8fd2814b0464268851124220f34052945b027a04ac8a340a58232056419080bf16c2080410280a4817f008404182fb06460296861912f224a2ae489040a1a32643d2017c02906ee0dcc1ba86d30da21b1c36680a1172a227c0928247004a007c07580ef01da029485d802f02b643d2017c059030a2e5426885c10b9244442ca85930a2a3f3c3da839d1efa02fc06a903b220e44047e582a3036e00bc3b2910d20ae1cac8c891150e921072052c0a1113e0ddc5ca812501de03ac0c280290da61b1c36680e502b617042c980a51bca04f62fa875a814b0dd41bb80290142227c07285150d9a1b4c09e8b95024a03ac0ad85c10b2616543da8373073a0094123801f1f9e03547be80ef09a2169c052822508d20682052c0bf0a063cb4052906120ca194c82840a5830202942e382af0fe61c743de84af086e18cc8f342afa37a0a8c8d541a1a34a475c32591d2830308e40d08487030108e60d981b121ad0606873900723ba06c42478180844b1b4436387490c7906860c090071fd2194c807418180f2015c01792e70eca4c5c87391bd2356413c1c292bc82b7483c65140e5913e2e5409280ef01d6007c0c284d10da61b4436386cd0b8a17242ca92090b16150c2889211290617441c39467053a430c89d8fd3208a01640d886891f5d02860728513014103ce11c89bb021a255a050c373005203942ca92ab06ee04a4050837501e63a7c0ef908902b643d40c4823913ad03ce1b9802901ca1654955859306ee04a409e80a10a060dd436986d10d8e1b340d085c922de02fc06a80cf01b6210c112907920e23efc00080f321220c540c0904e844b056c1bf8225020630f2112cb4712a6539c5a240f38da21b1c83c9071213642b47df800103660164151802f0eca42a48c887f321661c6498b8f3707aa03ca0d0c37300524aac1bb8129241e1a74144908921ea44bc892835902b70abc4c140e586ee04a409e80a10052140c1b983750da61b340de85c10b8a10ec28a80b9037e07040ad858900f2039486b884300b203a43d5846505120a3c2a19247236e46248ab91b303de1be2072c37506e604f40de86cd0da617042e28515087602e40df81c106ee00a4050815b0b1254ec094800306221aa419a93eb01ca089485740e58052140c36d90b321da0684072830120ce1cc4232828925d2475c8cc835920a91626a9d9113220e1b6c00191150d524fac19a415b8da61b342e2843b038204a40ad9113220e41e436c86db020604141578e471689056e36986cd0b8a10ec0df81c1035e04a4281815b031208e484f837f07162d1c5e483411155056e157909f20e2056c0748c3503220e14a6942af82060414598415b8f6242ba09ec0a10b4e00a4281837706e60dd436986c70d9a056c09e81bd0b82171421d81af037e0704a9d922d055e040c65181291f6e41e484f9071215e162463d87b18a924964854458986f60624827910f0b110abe4ed89870312441c4b98ff318aa271a0c2c4d11e15060639893390fe504f63d886d30d9a04f42e4837300521654955815b0142140c1bb837521ea01e40c481850302) (ReplayFast.packedGroup 6 0x3512010c6c706ea0dcc02c813d03a60a0c36686d10da60ddc0148021113e03fc0c28b9501c60c0c3bc8783269e204c144829d149a332c465828e853b0c0c3c188130f021d4c9478a4f25463332144cc41251e4892141c2dd05be0b847f98baa81c70dd41b980e3050630e2071c12b06ea0dcc0148059113e03fc36686c70da21b4c1bb8021027a074c0c28b95033e1de49a780e30512332c147cce70312544461f828d9fe60f34975428980b2227c07f837506e600a400a813d03a6038c0cf8779269e0a0c144872b19510a2664e853f1322331c19f8189179e5442141c60b03a649c2071c60b06ea038a11cc25b2539074e0e98059030a0f4c36686d306ea0ddc44f8b95119208dc31d8185113e48440bb85c8846f19b4268855f1bf203aca6c41d386ea174466b413d86ee0dd402c8b43027e2d2a010c185113e03fc5ca84d10d42550413c957f087e0f3428b94ab0b2a185c2fe85f5027a221ca4182dd064204941a1817705f617240108205094e519c16382c903a60c0c5a741d38efe1c0c2628ce4831f1a84aa081752a76063a0bac5c502e206fc21d405986ea32dc02c86d30d9a17142e0837706ea1b443638175087606fc0e0953b245a074c11b81b5896e06d211bc3550d5250e419a82430b99074e3509541031f0efc221861f0b9905d61a9837506e60ddc014801500b205d40e9818f046e48945a88cc325461d4493694f4846f14cc6168b41044b06240868c6283a7016436986cd0b8a4adc0b881d283df110c41841d38d9a1b4c2e0922d036b110c21e92611a8905d636986cd0b8a17045228b4702ea06d4665853319324adc65241b5821a30d43509541068605dc0b8817b07322f2466694f50a2e0e2c3c08443098e3ee43e28c99085e13ba0bac5c1131a14dc29a8ccb1932110caa04059802a00a41bb837306ea1b342b8805902ea263465885370a6a332ca248c9882eb05d46188b451486262c0d0c18902060df20bac6cd02ea249c52785351312512451f41758d9a05d40d089750a6e14d491281b3a89230b20d0c4cb031215343eb87d924da208c0d084850a6e53d44a941a1a9ea254c29a8b41289e43345a64175899621fc6208b53031205d20c7ca4d0a6628fa0c3c189099605d6a1b819e82b70624265818680b315c4014837706e60dd40ad8375067e0054014837700b20d4c0ba4187a062555a0bad225149a2d446658cb917a6062445e897d26fd02965d59513165501661ba868b0ae200a40c38059014a291450b8a4321c64a7c265860b103e1cbc2e580e3a4e2292202cc37506e60ddc2b8805921c6522c1c580e3162901661ba83770ae201640ba418786ee0dcc1ba8a2917562cac61882df0a66043494e8c2d082a183461d417582ea2d1c0c0c1890bf505d694f881f0f1a544407181891961056e5278c4116a633343f2814983120df2071c10d033e4c943bc91f70c8242f205fc21f1a8900be37f8b511996330c4ca4015802a0cfc0174065821a319a00ac02f0da61b3400a85c903b217042c9857106e600a413892ab02b2140c1bb83750da21b1c1cc80bf2a8205dc0b8817b113e038c032814920f23efc84f9071215a01e40d9805701921eac98b924705621c4485995050bf237948524149813a0c7c072cb13142a04345d8409d967e28f40868c6880cb15c428180e502b605241bd9107237a435c7f787ab019200c4923871100ca541421291b30a1a37941e68617248a102400d809c82b70dfca539107237a435c7f787a10f3e01e4073823901921e348fb86e30dc2122c32c8f3305560d6a0a4cb29144e04345fe40e5a0f2427c052837f06f6062460840e3a556038c05080e5142e2c545e489c5178903961c59107237a427c7f7803101920e2c1738e511fd9038e9558c31145222845958c35021a02f483c8fbf20e242b443e829d030e060c7a540bf8d9a09c41cc86d30b9217042b892ab017e03945148bab1656489462082df0d22038c95f40e581ca2f045df868b22ce191499640e5863e2cfc6498a3d05be3da4348891f01fe052205fc0bf01ca0dec7b491072a3e20d2072c0bf01ca30445948a270312441c1be81770293043444f884a81cb3bb41bf8a25181e062488340bf817e2f545e98a17162a1a2c95f82e101c7247c07f810d113e522a05fc177113e02841c58f191986427a050cccd16a632ec3f2899480b30dcc1ba860d179e02245dd4015805e0cfc1b98029005e09c4955801506ea0e6487a8015005e0dcc01482712556028414190fd220e0aa41468ba32076056428183750e6605dc0b8817b222641e485d871f1f961bec02c925901824c5c05f910c814300bc19f802f06e600a413892ab002a44041ba83990142441a05fc48d25cd0286281815921ea05dc0b8817b20f242ec7e58f4325a21bea00ac02f0da61b3405f85c502e2039400a802f0d9a1b4c05f88db207a05fc05081590b4e00a428183770e3e496407182d1092a05642d38503017a005c00f812b025a098c8f190b121d647542a4848d1115039600a802f0d9a1b4c05f85c502b2169c014850306e60dd40a4925919ba038e8d691a502b6434a00ac02f0d9a1b4c05f88db0b8a40f40bf80a10b4e00a41b9837501c60524072849524b23f841ce82c1002905260a4839881cb056428184951fc205d40c790e9036a123407287d119f206020c7c50302b2)) (q (ReplayFast.packedGroup 6 0x160c2c091030f261e342e08543104a1e8481b94870756030c1528818836b06d46c0810d153906d671582371531033e0d0802102ea0dec173818f00520ddc0da80cf06061de49a7955710ce20d2067cba9171e28440c4937f0f221d4c06741b5834200840ba837b05ce00a436686d3031e0ddc3488f65065e06d414794a71c8e05247d087a30ae204c43c385c1245a0c6420a81ef0be22e6a147c37b14262e440c495570f1a1e8497f41b5804206840ba8f6506ee184c3068b5d01122d6a0bac1a106e61b34369802d031e00841bb828f036a1a440ba82a9167e0b7c94e82ab0c26313a155c55f19110aa644f84d1030a1ea42b88385253e438c40f877b0c260aa42af935d166d0aa693c8b2c82eb00840d086cd0da60dcc1bb818f06ea00b414781b500520ac40ba8129055215c40bb85c485530dcc1bb8029004206840c7828f036a0aa43488c7b167e31a416f927909964a743bc87810cbe182c3e285cb19124c6c27742a986ee0dcc010818f06ea00b40d0828f036a00a415890e30c820aa20dacc9325fa2cf20bac1b506ee0dcc14781a10d2205d42b8864121c6437459f417586ea063c1bb802d06e61b34369801507320a3c01081a102ea0d520dac18f06ee0dcc014828f00421b343698375002a00b40d08399055e0ac415583550ae205d62e085c502ea05ec9168abd1f7210e40da8c4a85631a441c28815109631ec16f84cb24f24a743bc87810c16197c3e285cb09de4c6c5e742af99262cf486c932a85570ddc1b98029051e00840d08691055231ec59f8c6905be49e4265929d0ef2197c30585cb24e23222154d53f25310a3e1b98021031e06841bb80ff113e02741c2869700ca0a3c36f839b104a1e9c327946c851f0e1411d4065967a019451d423b8c822af20d0c02106ee00b40148015031e06841b98bbc838320943d392fe834330a41bf81a10ae208ec0e08f11144a303c0c482a91d4907061bf823b01fe227c0e0423b963a27ec0c08b2683830a7411d8a2483430dfc36681a101fe227c147829d144a070434586411c8d0a760868bf1031238aa147c0ff113e1b345938b1b0a662c5c95b8b188343219c5e3418f805a0a3c614828f2a820084014837706ea1b4c36886c70d9a0a741a98625031e15c40d08a9306f6061c7ac41a192c6284c5c88763020a03fc0d0418785ce1dec3c683032aae03fc0c4889f030d0a76147954106e61894644428f86ea1b4c36886c70d9a0a3c2b8818e851f00b4aa086d30d9a0a3c0c289b90b26187c6f2428f80420c7caa0802d004200541b9828f06fe2ec41a9862912ca14d4426428f86e600b4010802906ee0a74147835302510a76072829d163a27ec58d8189099615343ed87d90f26208c2ac429d85c20a7450d8bf1031252ec154c7910f261f6441293450a990a76086810906a6248a147c373005a2ef4010802d06ee0a3c15489fa851f0dcc0168375073200a48508595255641d401083770312219c58e42898b2a2eda0d0c89f03422dfa11bc1891aca04345c741c187524e6c94741879ace04345c8414986fe219c1d487a10f3e1d3c8fb929f019d00b619f802c819f2e3c9518a10805b033c3548021002a00a41bb83750da61b341a08237005a0a240a485c10b8a10ec05c814d03822edca9d922d066a136ca6b82550486179c02c841c829315c40a4893914ea14dc54e41498292276c4e3818712c505260a485371b7a08945d4414996fe05246b3428986ee06f643f8c7114ea040c5bf402d86ee00a400a8021019e0d0411b802d103606f42b8823b86fe0a3a0dec3770d520dd436986cd0b8a10ec0a681c12a7648b419a825524e240e2016c0cf00420dfc1bb8375005200541a0823702521aa418886d30d9a0a242b885c5037a10ec058814d03822edca9d907520da0cd426e84db04a6093411d802b1f72425c0168a0c85130dfc1578289055614dc14e8a0485132e3c1448a10855f0dfc154c19f0ef21dec8fb87a10dc619149d842378d521b4c2688b95113e03fc09280eb0a2e15c411b886706fe0aa44b082ab924206044ab42a986fe0a74508853f21c62804306855f082a2e6a14ec37f05122e3c147d51d253d0a261bf818925461d348fb934f0ab108de5ca889f024a0bd4075823712c62ea429f8b630e562dba11bc89f01fe169c0cf87810ea608dc49c92a313b508de0cf84d10d5208dc54e853f14b61cac53242378ef61e843c188130f021d4c95183a91b7a096c1bc86b11e0e18346db41d9803e04920d0cd67034229d2067c341019d063e0c785c0819f0dcc457833f019d04f6013801d0259038e6fc828c819f0dcc00a813d0da61b3406785c90ae21aa41bb86c701c613445ca889f030a55fc12392eb087a48447978f0706f2321ca6493e321c5038e1b980150da61b3406785c903b2319c4c2853501c631320ecc373002a1b4c36685c903b225ec29f80e3188507661b980150da61b342e485330a6e25dc071c4b70511033e1ba813d0e660054014837706e6038c74f81d9019e08dc22f828881fb052c07e428998a2316c29b8978846f164c35486d30d8e13445ca889f030a55fc123828d26524bac9178f07046e315a071c0e306ea074e19f81de827b038c1ba86d30d9a0cfc21d40e38d521b4c3668595029a17042e28fe52a7648b40e084dd09b60cd407782550486179c2e68059896e) (q (ReplayFast.packedGroup 6 0x157c1f3935d16c2081cabe410b92ee1cac4bc40fb86e6228c39588a481f30de426886d309f23a8c1b986d10d8e03ec07c884d189d03e63698373019f1cac2af8c56804300b400a802906ee0dcc1ba86d30da21b1c0b58021166a2cac59980cf1662134475184f901f214e4596872b165d03e608583a91ed21e9458987e301f255f2085c87906f203ec5898385167d03e62b885ac819f14bc709810a8043005401483770d5a00b40108b87019e2dd407c87bf10822d545b384a9172503e6369837306ee00a400a802d06ea03e40b580211692033c0a48b8716ea132c0c49273269e1fb42a683e908a615c458f817510121d3c0d5808709022d9a0bac1751cce13740c041758d5a2d540ba4181910a0cb45c94149970e2dd4265818902b21ab41ef84ef0f7e1f1c93987550fda15340d584530ae2021c5b3847f029206040ce907916aa14cc48b844b1f65060626e8145242505d6a0f86b4829323bc26e80eb2425033e07c801500520ddc0108b87031222141ba8b4902d61b4c36886c709a23a8c08c84f9023e05240ba87a110120e9c0c0828d163e1a440674181910a37e45c941758f1a1f54aab835d163e197418d8e66829322141bc837b01f62c7a010c16b00520ddc1ba86ad005a00845a38175030215c40a48b9083031344abe8b1d06f63e8455e8f690262182c29c851716ae028c5c4417580520ddc1ba8021168e00540c088e5172100860b580f9002a00a41bb8375005a008207dc11f09a21aa414683cd0cf6165c5b04021a5461d443aa87530f861fbc3d280fb00422d140ba857716a505d62d6853928ad0086a5383a9075a0dec010857102e90086010957d165105d632885ae82d703e4014837706ea00b41b9816b12a2255c4a98189034e1d4c3d294a712c505ae1bb801500520dcc0b58b35166614f40ba87e9021505d61b9801506ee05ac59a853d10161acc0ba868d082a2ce20b5c0f9002a00a41bb8375005a05ac5a48b8725461d4c3d294a7173105ae07c802906ee0dd4016816b168e066c5c8416b8a7a4a8c3a8875510161fbc6da86b4813b027483940fb8a5e210207cc01506ee1b4c50480f90a7214bc5008a050abe282a07cc37706e627f41ba89ff11ca284a04ec19d01f6009c07c402d82b605ac0148377005a02740c680f3140d02761bb801502d6056c01681b5013a0dd45a2895503362dfa0c6c377002a05ac0ad802d036a00a404e86ad06ea48ac0f789531242063450141ef82d60ddc356801502b600b40da922b013a0dd408289ff031a284a0dacb75047e2562016c33f005906065c3852f16e500865bf837f00420602016c16b005a0ddc4fd815b163600a458e8015163e02740c4852f09960d5c59440f98d5203e495593150172071c783841c8343005cab2416b81fe1b4c751837502d600b432381a1178a0cfc4c541a186ea05ac0868a4a82d705ac36980ff1d4606820c3c61921a905ae0b5810d00521b4c07f8ea3013a00b41b9837517e206240c3829d1095068619f938a832f18640d0416b82d603fc3698ea3005a065c297853d14360cfc4954197802a03fc3698ea3005a287c535833f250905ae04e801502d62394545416b805202740cb816b005a063442d8a2725861ad4359860b0d1a2a5c54981a18da21b1c9e888690ba2525a0cbc8e5150905ae04e80ff002a1b4c751816b11ca065a0c7c5d10bd506362bb8eec82d71b4c07f816b1d4600b43568015067e2f5a0c3d515075105ae07f86ad002a1b4c0b58ea3133d05ae0c3816b031a4b0c35a861314a906360c68109030e05ac0c7868d265a1a34a8d86b2831f03fc0c78ed30112297a0c7c08914dd063649a816b813a040c47289eb01fe02740868103031a0dd41bb816b011203fc25d8ed3136105ae47280ff0c22204c3d389b71da605aa0c6c9a113363b4c4cc4187813a0054014818713a624bc0c4878f13c5061e00a928501fe1b4c0818a6b09a213fc54383fb14b9027607f86d31d4602720bac37306ee005459a8b2d0956184c962410b9dc22cfa04ec37706e6200a016c01506ee0dcc016809d021614bc519810d1669042e04e84e50da60dd41b98377005a042c080415d8b9617aa04ec6d306e600b434880ff002a00a47518c6118be0574358802d06ee0dcc0ba8577013905d6369837506e60ddc01681010c9a16bc3f787a70c9e0eb20aec02d06e60dd41bb86d30202204c3d38fc70139042e99b809c820303fc5148b2b021a3a8c618402d8d220054014837706ea0b9c016815d1c3e05d421286b31012201c3778785031a0c74080810d02162d1c43d8b4b1686132c274931d0e5e0f1c19e8b4c82eb0dd41bb8015005a057470f86910d6620443f1818d021a2d2499e8b4082bb00b407f86d306ea3a8c65b415b8da65622016c37b1ed20dec17386910a06056c3c691ed005a555a0adc37b0d221e8440483a7019f193c358402d87523e843d1815d0f561e1c3988319265e0a9c0f8826e80432dd42bb8b72802b00a41bb837306ea0054010802d031e06840ba80cf02b6061c348837b0476391a0c3c0ff113e056c0ab869106f60b9c0c38a8514ea132c2738abd07521df430587a104160bfc2e585e71525061e07f889f02ae0dec0c3810d0f420b320adc0ff113e0dec36686d30732206c13892ab036a2ea45c78a11111a2df434b810b0312056c273937f0ae2) (ReplayFast.packedGroup 6 0x28cc630810d12fe51241a08c4728fe14d40ce8302814b1a8436680a514d6040435e8353125e265429a862914a504061a99284814b0624112886302060d4c4de402f88160194010801500520ddc1b983750da61b4436386cd005e30dc6628a4719a206240678cb329ea043426587790f0249cc3a987c50fda2a7c2778453010e0f7c2408ca6805f00a41ba802f198e00bc01483750d9a1b1c36886d306e60ddc03280211996033c6588c35148a102ca1e8c990a5a028678692fa805f0dd40108ce300ca00bc1ba86cd0d8e1b44369837306ee033c65b402f802a0dd420583730d9a00bc29680a10d421af40d982250c520eda050c4e500420054014837706ea4894526818904764a2431b87d6805f102c010802906ee0dcc1ba802f014248940c48a4c81430dd41b9837708161b4c050835325be2652050c503020221043e386ef0e821f9c0508975288206d2050c343014900be27285030da6028439d87e7030e0c440da8159068600bc91241b5836a1f1c3aa878325be067c1838a29011a25d20dac84f147221020c3c4e5014a0b844ca8895030e330a052ca29020202940cec8751081061e0868353124d028627286ef0faa21047e480a10201033e3f880cf030d056e0c4819c819f0d0c3508313019e553c0ad419783120fa20c3cea30626033c123815b887e52aa067c6a109a206d2032c021002a00a41bb819700ca2e5c5c780cf0aee2ea2067c3770042065c1b98065167a033c0148b8f03120dd45a88709167a2d441bf8ba880cb00540108029032e033c1bb837500ca4894665818902b6330c65c823b25121f5c93687c3060a21041058b59030e336211dd48519cd056e1ba8021032e019466c813f19590196010819706e6019411d815b02eb2efc97e8c9282b700a41b98197004208ec63c8015190222d40ad80650d8e05d44c28c9304de1e043f18ee10a7631343958c5a84df134418182dd1e5e321a11dc065004200a40cb823b047f219c6de423b819e0194a774237a9de36a2101d27904060fa20adc065002a00840148197019e0dcc11b815a840f132c42092890fda13bc296857500821eba0adc15b190231e463389850a62081c3f38ee113e508de0328015004200a40cb80cf06e6056c6408c7918ce081c3d083a908c60cfca44420789961bbc42084ef0a5a0f7c6268869190d056e0cf87810ef61d4c3d081a70312529c6de4065804200a40cb80cf06ee0dcc086815b00ca08dc0f8ce2b1b0107be7518d6c836b55fc28b419d86f61e2c1f440f985c23d745f840cf804200a436680cf1ab62a0a067c02101f20d04067418d8a6214b449441758da61b4436384d1155205d20c0ca2f294e29d2067c6cd06ea0dcc1bb80150042033c0c0818d033a28444fe89fb1242513c1bd8a01075214ec3d287e326790676366837506e600540108181031a1b4c06781971476289449b82e106f65104a26958914e5065e3668d5a831b1a94a7d8a88830300841a980f981122a42067cd5b149900b626884f9029255f2010c0f90042033c0168015030206349928dca831b184c07c4181833e1e0c40985390c261ad207cc021019e00b401486d3030203e40c681970337157c0b54197833e1dec3d083a906fe296a0c6c19f0ef61e843c08753294e4a8c68386d30abe36ca07cc021005a033c0c0819f0f021d4c07c8029032e4a8c0c64197805a008407c938314e106369c1819f0ef61e84a538d66830303e4010802d06ea06049c18c9d196a1cac1ba8ca883030dd407c8021005a1b4c0c084d10abe539464a4181a70632da07cc021019e005401483750da603e40c08c9b198a291c2af82251965060607c80150042033c170802d005206040c681891a0a23ec12d929d1eca30240cb860d1b490636010802d019e067c3c087c501f2005401486d314a629f42af8a6b099613bc1ef84588303008401680cf033e1de49a780151d4a06340c08a8a831b008401680cf033e1de49a782e107d203e400a80290da6341412d8c090abe247c6af8537067e274a0c0c021005a033c0cf8779269e3a943c0875301f200540d580871a1e008401680cf033e1de49a782e11d4a49cc00a80290da6157c69686d307e6127c240860b08a6501c94e40f98042033c016801500520dd46678a871b4606240cf8779269e3a946e240cf86e6005463f818106e6033c0168021002a03e4297949d0d5a0ddc63e84a918a106060678373004200b41ba9383186105261e694aa819f0dcc010802d06ea033c0a4818121b62eaa0c0c373005a008436386d306ea033c0a488a11452140c188818118761a3497286b3123e202440882830e9e1cfc3f1808d12ea3a8c08c811f1bf230e2046c16702c6069c0d685b1019200cc046904e83030dd41b980cf011230e20bac4d11d462d841e684f8829314e4616872b185d033e0148373004200b406781490a7228ac3958a2c82930524518416b8e5635120a4c149123e1a2c51e41498cb21acc40887e31dc228f2067c021005a033c07cc0f902170eb499687a101f7196484940f98c9e546c35a40cf8a7203ec3698ea306e614f429c810b0232134427c8021005a1b1c07c82c925b6033c029816a81f31b4c75183730a7a14e4085811909a213e40298021005a1b4436380f907521e843a7877b035a49e4183808704160a540a4816b975a038c624414989a2)))) (q (q (ReplayFast.packedGroup 6 0x1ab468b82e106020bc418d8379066a2b2c0e0c1c520dd042e1e3833f0216336c4c88cc70a5615fcaaa410b867e0cdc14781c112b62ddc295810a83830f1c19f8337051e090c34786a705ba042c29589eb13aa15fc1db898103820bc419a81c520de251a085c10b081e090c34786a7025643ec40388130f921e9c1d4837907a646a478583f725d631ac19a43d38d4e131c33e83350262142a1e3c2430d4e042c19f8337051e0f1c5bb82dd19690f1e2b286bf0d0a3bf476f87cb01da0f74a4142dd937e40e46bb852b23ea502c18d881105ba0de439f83350262058a147c4e50a3a40e414741c186f2070437043b78afe193c2df43a79ae21cac6a1431ba526204c3d391fb0c920e9a085c31b076e0cec19b8b930c1a36fc667833f13ba042c29584151b15042e54389dd0206193c08543ab8122120a18dc33b2372184c356864d0c9e190419f831b082a0eaa18dc31b19390eae1d5946322a10eee32686410e690ede3098d088757336c39a8cbe873b12949df439b81da049a1c3c38b29c615dc0c485e4870313442b5899d113d0df62b685c886bb257c2bb857f19f50d6e09c952486b3043494e42e78a460b9a0d4c1a90aa10c8e292879486370c8c18d435789a2516a19ed1ef09f50c8e68a934b1a110c6e18d8d090643193c3269150863b55d43e542e186020b8218cc64f26590b866248d15193a33f44d091f50632204c3d383a906f60b8218dcd15193a342496186b48633345452a8cfd13422d6c34794ea860b0b4416b80bc83bf02bc05c81de860334544d0852b19f90bfe11e907e85b315f418742d385b20b4a173c5731d350b8619b8bdc811b03fc006402f811a00ba166d28b0b610b1e03f8901005647bc158c3eb2a190abe04a81251cfa04a2155d44502a109f6295827c8553089c14d429d853a0c3a153c5671dad0a9697b870b2a510a7633e84fe852b0b7c9ce428fa1f61c14264428d89a61dba141c065238909c61fd856f225509be31183f50d7a1b2c781423f820a132211dc6830d82502497042378d0a520c27a885e83ef17540fb85e6845f4f8c6ea422581024a32101c6c90d9e17020f8c203218e07c2103c0150535080e86a840883e3435420341ef86e60d920dac68f1b99062e8f784fe82df062c0b741b396c213f20cdc6bf0cfe138426f802a831b17240e185c0830f13d42714183836e0c548cd805a8303020c90f41758a0a1eaa0adc0ab0172130a087d3cb1b8904062bb85731a0503e63428c76819f52ac91640c3a28616a48a340a589b2145a050c39905f23bda04ec0df0985023628194191a1a14944d24065902e378201cce291f0900bea0c89cf1a0214ec6c740299e161404716802189ae049200ac09d00422a6400a8021005202742058373005e32043698039046e03fc0f74039844a36a2017c02f004202740148db8805f00e40178021013a0dcc0c480650dde1f9c0468c4d0a5a4cf2046c09d00420dcc62d809d00420dcc2548c8680cb027401083730072062401784cb0816043442084ef0a5a0f7c6268459190d00e6205802f021a13940108029013a0dcc45e87510e9a49b43e1927300723f242318207060900e6a7a8c78805f0084014809d06e600e46b28c6703120dcc010809d005e319c0f8840a807300bc0108029013a102c369803900ca02340c48c0f1d460dec07f90b6811b3a8c07f8ebf040630aa032c039005e0084014809d08161b4c19f806513b25624a774065820607a411f403980520dcc04e802118f200bc20585030da601944c280a50cba0b7c17182e5007214ec0508c4c8073040c07c8307007202343d24039820603e418388b111660ea41d682a3019e1f9c3f4874f0e7a069c0d681630306030c01c904f26a61d9c398838108aa1bc2046c73f0ea61f8c04640f98f021f8c067cee11925029608188b1060651343c0877b0e7e1d4c3f187a1034e06b41d6818301860a8c0508c4d0a7616b40b3857500be2062050c55f190d01963698ea301fe0dcc04e8021005e102c0328175033600b204ec02f0816019400a802906ee0dcc1ba86d30da21b1c36680cf0142029407c835303c604a404e8341020207a45d893d718d1040609481e30a62493a04ec6cd06a65124080810f021a056c4bb8969031202720adc4cb0a5a13ac37787e72679043e1a9834112d5041e31289be82030b7c080815b12f50406265810d044a0c0c4bb92f90f0103e605280a10d9a1b1c36886d306e60ddc03280cf005e102ca248353020203e449589251266063434d8995021e041c3df87c70f0a4d3c3c1950923da06049ca410789d20f7c97d893081f30b7c44a8a6f145e1a6c1bd80f9075251343be878d0f46041c8f687872a1206061178e2e820304041a08a1a82032db444a82e10682285207cc7a10301029601780290d9a1b1c36886d306e60ddc03280cf0816029451882e114d20d4c4968109289a0dec1a08a1c814b1b3436386d10da60dcc1bb8065019e00bc2058029014a317c1a9834101e603e2052c40b021a00bc3668373005251240528c4505c251341bd834117b102961bb86cd0d8e1b44369837300ca033c1a98129081604340508375002a078c2969088814300a400a86cd0d8e1b44369837306ee0194067840b014a29f46af8c7328923414050835313a5028629a80a11b45029636686c70da21b4c06780a506a6) (q (ReplayFast.packedGroup 6 0x35ca104c63d0b8e086c0ff800d05d63b6c1bb8fd702460bfc8c5820905620b72156cfc717d907fe1a281ff0c4218f410d837701121a1c2e38707055a098c6f4829b05b209fc04880bb057a117c2a4830f024e12940138bf32489152620b82ee88cf0244232c29b05320b4413f445f80521ab43e98337036a117c35742ad8c7a171c2328337073215bc1bb821b1fae1c1c34382ad013217a4a83835688cb18f419b8089005206d4358845f900e204c8fb87a71dd219145e786df1bad0ab633e83090a9108f622f8467017204bc23241ff868a07fc20a863d047a0cdc04492390d1107fe11e863d0b8e022410d81ff0cbe105c34e83371a260bf42f780290732150c8c091c122ca473c0f682ad008208348bc827a8d3b0ddc34384090122014c14c8e95061d197e19b80890d3a344a11ec3450c7a197c2e381ff0e0e15bc1bb821b0112344c7eb8687047a0a74091830923161b6426886a728b51b66a86866f28b907fe10d81ff049a37a211ec70706ee086c7eb833701120fac1fe82ef0056462c11e869d170a1a9e5c694768d3b1a2434dc53f0a4e2732344c39900522f3c8e0465f868a18f435685c70c821bac2b7813b0cea49ea320c3f10ade12dc785847b09a649622e3c5c70c7b20bc58044058cfe388c27a84048c6f14cc29f89c68c3303fc0bf81a28bd31afc7e184d928b5152667682ed05ba0ad417744bb8dd6542a180d22d0b2a3bda104c23d041100a62a4860b0c1a12ec014810b18390166a319464805300a418086190a9205ac02c86190c9a0d142f440598a920c0430c8058860300a430c83490d2235cc4f38301068a335a30cc60d0a92182c25dc4bb263a43542fdc21f15ad12ee25d8d4a8b5312dc30c44e982723ac202cc56b1a8a12dc1f88efd00b1103e359932d10120b243a793a1053500a601481568557183454641d79a8a075c5804059a4b211ea014c5a90a920aac30580590ad6103c274802907e23512104c27704110bfe17f91ee855717ec3068d790c1a4ea44f680590a92182c716860d0a920aac6e745fb8a9217ec98e86108c6710540e045fb8a9210542fac5f51ae614746ca45f59ae64e3454741db8dd2076c41f45a98b52183402c85490c6617d42fd8d4a8c6717d42a493f70b5117d62a485a91a8a1cac6e0864d0c8217d22d4c1570c1a16a4319461987e638b22d4c6190a924c742d446198c1a18646a546339af22a549c78dc68c333514308c08915ad17ee395931d2a8e499a277c0ff054d01662fd85490c224c7402c84ee8c23016456b45fb80b22c02264ca6d099229e22facdd70e6a36522f4c64f1b82335c6ca852322a106ce34786911801016602c81b30a9212dc2f483f10e56182c2fa927b09aa3a0a2fac07103ad17a62a484a90b9517961fa845889d7135478541b389d6016602c85490b8e06cc0ebc3f10ade49ec07a8efd09aa135c7aa9354836712c409580f524f6046426a80ef0cde04ac5b0823d20fe075c0d945d793d625bc1c2899085ff09dc17f40598112152402c80890b971ab476045c7811235122dfc3f50bd912b627d84ad16c116ae29785231ab108fe11f8d94872b4e441ca45a99ae637049c78a8e8b171a342c544859f5212122cbccaf06f6317216cc2ed05b1162e34786911805152630985490c1a34622c4c1450919161e3068a568b07042c3068bde8b03117c76f457587de0bb416e43578d0a0d5a2b0c4d10ade0ac479045599b6615cc6cc4549a7c602243098acc8a8714fc29989be8a2b077c1484511815e0b6a193c32704d1142e26e84c289d30fd42b593fc89cb116456b44e389ae138a270c3f500e239fc74142ab87e6352a085c2ab0c1a352c272860d021612ee2548b068557138408584bb0c36182c1218b8d025617a419f82aa8977042c30585d109c212eca6844e1821613a410f810b09c213be3068b0689d313a408584e10c1617fc275c60d1a9513a608584e109cb18343098d1889c31a0c2e8861b082e2e34a4a84e089c7088c10b802a89c304ac30591612786088c01544dfa4b216aa155c5d10d4e1a0c304841305550ed62e985d505b90aae353940d1d760aac9c343af875e0ed226dc2dd08b513169b48a6a89871aa4a6d44bb879a4982257c3fb1dfe539224fc3ed24c112762f683ed1c8512362e980ce83cb02bc05c81e4891712640be41c1838256446ab448593ba14bc4df4483840a0a4a234c5650da9043e0878da288cb465424e845e88c74f6c685445f89a6159c72d80ed0ac11156342867f0d8a13ea228c6850d7e134c33f41b38256182c30486790bb2175c21e81b2887f0f1c015443b8d0a47bca51440f87ee114402285008817156c367867e872b51846b4439387260e5405e43e9802a0a6216ec12305b90f762b783d509f613e41f58b6087ab15bc26a91ef16c20ff428043d38bb219e42eb8b6109f50f1eabc84fa876f1a2c2bb9262874f14fc681431b892a163218cc13517e50b860a590aa82170cec30682e1067e279408586ad066233546e9868b074e0c0629b831885c34f8c20a810a85bb046c015410b8c1a042c6c9833b0d1e183466a833f13ca14ac18c428fa3de3982085c33b02150706295851d137d042e353810b14f232fc6cc82430d160cfc4e583371706040c4338c6d15d207041bc83a90c8251aa0e0c2f103820cd2085c6a70216090c19f8613193a) (ReplayFast.packedGroup 6 0x2e496b43d187a217aa277d0e71eb63f12230c46109de10a4215900e89df401c21891da89b741a413d82a1235d0c3e25589ac805f00bca0c830e899315bc240449f8ad63f9a230d1cf238e10dc7fb435d80a61022093c027003a049a0f0c0ad016e078204ec495013904061ae895f0202343a207c4970b890dde25093f486b3365c6d8857f1bb10c3e187853b0a42273a187c9e10a52363a180c3fb09790b9e0f687fd01150aee6fc92eb1fe508a62d28290844f06349d141979b3214ac4f5411d8a7e149c4e541179e62462ca51408d8452065c511811702ae089c04682bb076a2fe49c6853308be2f8208bc197011a305415d822705ce127c5fc852f00521ad440486ef15660ddc08b811c85cf089c15d819714463054046802902ae4e3c5fc813f07f608b4602820b0a460b9c9f084ef18190aee0cb8bec845b158c7688e8f0232047c6fc4227983a065e0468349044e065c348802902ae0b7c1168ac9253a082c07f8ed113f20434571422d832e2b5a114c3490119089e5808197811a0d240cb8691011a00a40ab82df04520f5c11386b1253a201c40991f70f4e08b408682ef1afd08b634880290d62204c3d38fc71535089e046819702ae08a41eb82df0d2200a41138a4a8453055c16f81970d2200a466b929d04522a3c0868d7284531a4401486b1100e1e140ab82df253a03fc564820b0ade03d47518229235255bc1fe822d1a2636546428527191908b633e8373297e08b2114c69100521ac440887e3100e47dc6e0840f0451089e1ac8cb6832f02341a481970d2200a435888090ef6089c0ab419785761a4465580290d6220243bd815724f203fc564820b05be201c3c2878d0ad63b7c8d485011a8a100453088df045a34dc0cb8c5885771a4401486b110121dec0ab82271a8a1a4465580290d6220243bd815724f203fc564820b10221f8c2308d3d19d24b2c29c951884535464965422794c2544c694418b9da20fec73a822903150476113830f057619eca14411781fe047408b830109e10aee1138fa5061e0aec33d92ac898b1cac3db8184893f0484246c3fb2add11861fa90f709f91146073876c85ef0dcca5f82f716c1103e2078d8b0a7233f2207c5271a124f6468b43d78ac639d41ea94e4876b158c1fd94e528460f521b4c37305ed0c061ef830085ef0bdc13b925106d6002a14ec4d317b64652046c08d053a25c4295853f0a6e30145f08bf90e562fb214ec69100520a744c986b110261e9c40391f713e20bbe995864528d90a7604680290a6e0a7465b8abd070a35fa14ec2ef011a14fc348802906d21ac440987a7053a3f1c68f429d8d2200a435888130f4e1cac14e4369993e1cac65542ef811a14ac348802919821ac440987a71f8e367a116d1ef0cfa082413b822d266607ba156c2190bd508fe1f68b3a843717443ad413ba5be191c4c5408d80521ab4046813b17a21ad4404880710261d3c8fb87a7144641041d6837915660b2400a821b043e022414d8c23010e0d54614947b177a003430c92068437307409dc2ad02764cdc587413b855a00a434886af10261e9c40391f710121e340468015047e04ec10d855505de00a434886af100e47dc00a88130f4e003407f8369220a103c54d43699f8e3772177cc91220a322a156cac5132600a434886af10121dec52588cf02ae04ec377821b19ae0ab465b92c7020a332427883df08b217ac2e98cab05b315a4a6e42ad84360bbc655429d855a35420ebc6f70021023604681d717f225c4602895d1445075e0eb80290276162c357880723ee0a746cd8cc1220a367a14ec08d03ae04ec014858b0d5e201c8fb82d906d20a744c9436980521abc40387c9027246d216cccb71af244146bf429d93da44144f841d782ae02340eb8bf9275225c20ebc0290d6a20243bd8157011a4e2c93c4187a1d605540df9146811b02340c381d707ea116455941d7983a02360c3808d0d5a0fd422c836906a90236580808d03ae061a104d1ef04ee41fa0c3c187053a0b642c580290d5e20243bd820902ad0bbe747856305dd0a760c3829d06d308844398ad71d1e0bbe1da8ed0853b2c040c3c18707ae087c16c858b00521abc40787e102ae0a745118c2312e253a4614865b22110a7686d80ff1da226cc0a08a60830f0f5c10f82d90d5a11840c381e31c6e12f414e409986ee3f5c18085eb0cf6026214ed11b2282095413391211fa608d4215946f226d061e10f84611f4a1a142b586ab053a0fbc20085dd06d20bbc22881870cfe099c390429d86ee3f5c1808123053911867d294cf27a217b420084da87af1ab41aa8c1d011b086c046432f883e09f61eb84f8811b00a44f38cd71b2a0cbc642808d04f9117e31385a887a31744246403f884a00fa051c6230145061e1e8818688b7174c24f429989aa33b204bc6c70536025c14c43699f4a116a0a0c691028100fe21b803e86033e9423042ff86d23b2a16cc13b047f1ab41aa4209a7ba27e20ffc4c50a5e148c533413b869204ea047c08f247904ee31e83770436082416c85c703fe00341a2833701121ab411f813b0ada15a46e08d731bae20146d7413b8d4a0bac76d86c106ee1a1c09d86eb05fe0c041cec01d0122014c9aa43018d82049c1ce80ed01d60c0217fc6c109b21644a63867f296a48b211fc00d01fe00a40da86b110121bbc4f384c9047e))) (q (ReplayFast.packedGroup 6 0x1bee37d912e8a2b009c38f44219e461084ab8851486131a1c18447af8842107c0578e088f3b1cbc20f43898ade2b520aec38902b91e5e1fd85ec8f233b440ae478fa6860c1a3c5c2b11a8d1e0e0de862f099d16462cd85908eff0ab43b58f0a8edf13e41f78b6088cf37e42ef84668b230ccc2c842ad8baa0ab23b5c6791d1a47ba3b3c24720bd11ae9fc852308d50a3e2b5828f23de0fbc27c40fd85ea03f23b2c7c121991d8e032863521651d2611683ce89c709bc71b84e329c91cd6549873517411cf61f683ff25d51ce63178dd68e6b04346bb4733a4de06b2398cd2b15311cbe1238a0e8533091c14c472185aa2c0a0eec1dd2ab1164631a85908df303d437c80208e3f029c20384fc8e3b1d8444484808993081406842218ade088426445e98bd23782384c051045503f626e80fc8b5719f41e34409802e008c20494e0804349ec01080f4894b16ac25245598ab2325a256d4b50a2d0f562b783d5095911f625b856d07e235547858b7b0b924a9c9be847c8e0f27e43818ae28c23090c2ed45899726277454388cf18250ec6295814085630f3c6a2429d8ace0a72137c4d50561028e051826e856f1afc92c80110d820adc1d88c168abf001473c42c780960b1a29ec5d10b11138631384e088171afc20542af80960aba18ec567063a3b7a29bc5330e0513964f393a91ae50fe61fc85230a7a2732207d4bd0b450f3e308815c869734c428e8d2883af103c2e4415d879e075c0ae834b0e0d075e0ae83cf03ae001427285371a62149c67444e58ad6157c016415d879e05741fa84e482bb05743848029079e1a0c6a88ad70d5a1bac35a88130f4e1c7438f8567157d1c7e69e8ce9076e34da0aec3cf02ba14de1fa90f71e1505766a8800503ae0f3c016870900521ad440987a7100e1f2440787e11a962b5c6558537294e3164884815d09a60dcc2b5840107de1c7c068836305fd118e99d84628e3b32aca538c588a6f352c69b94931a6100b62b5802d0e390e9e1d3852b0a4e269a1d3c3a713a10f3e29b83cf067e075a29bc005005234a40ab870314c10f3e69485371365038e20080e2847b160476f8ef1079e08f238fcf6f25621572261c4d11d460f1c261471d913e2e5426884c3848e130c09247098676075a1dbc4ab076d1c0e0868893246e1aba0ebc08d15ae4ae4468808905aa03348f582690c4e075c1a6947d000a02341a680290e05075e0468ad72572033416a808911a247ac134862703ae00a4002834d0e061c1e67485391a791c0e35a88090ef61c0a0ebc2d501120dd4341849f08d2486c31a81d68e0b4a6ca89470382ae29845f688cf13651bfe6ff8eb68d4f1b4c14d45598a5e156231bc63719ee14dc4d344698dd211a2344c52527cd130605584c08c43388c2ff439b96062be42978ae086fb519c1cd87b506f917fe0fe88a88b7f47fc2e4457da6ea35d228cc56b298912969b38d6a880b2a24539851914f507860f083c087f3363429589de873f013c232439ba8ce48ba1bdc2c926f50dc62508844815302a4039434b87ea494a1a4cd750a62370a19bcea71c46176a184c30908090c3e01584a501d6145a175c30f13310aa69aa804b2626024c23d80af26510886989847a800b0cdc002412786f621b45e540999b86307c6ec8cd91b6215dc18f406d87e254e2006c08d1a9d00161a2808d06961a9c110806d068a0d2c0468de105fa1a9c1a2800d073208841a5808d1e3a1c1431a806522b2049c002875725ee02641cd8f85103e20943c687a70c42183c8e2826304aa467c7369171059609ac88591ed191d049e046857d0dfe02660468ce280db189c2ff8d4e801b0d14046834b1bc21a9c11080990c4e16fc04c806d0d4e189c3818221001a0bac1b8834906960d1409383f9055101b6353862704420034175837106920d1404493f7073e01b204cc7030d4e088400682eb06e20d14046834906961c1404c8053024e0fec6a7439b811a1a2484c839a8c433f1c5f1439b9f8e3092093c08d07360d9c1bc81271f0a20943d38fc7184d049e0468dda81330d14046834b0d4e088409380991619049e09382a9a42a1a9a093c6a7044200341a4812706e20d141a5870505d6098c32382a900960e6c3104705905e1a9a381c345011a0d2c67146ff8dfe2c22353c34506961a9a37fce0f15691be6029804b03e915f60468b1080db15f49e7839b00da09a4a0886f906c91bee7e6815f217d0e7e12087fb06ca0e7c1b281c724a11be6a38872c8de3184c58146df8a6a35f236dc4fb1d4619bca2f438b8db60e2c1c28c2e8db72ebc1bf8bc28db3023431a8f1d0505084e05d9348841f4bc46bf4005841e0014109437b9906334c1bd8c18874321241d0838b292230ca353c08d1ba903460688292850718ac19882828d3b212ca45837f070a2ec2344c08d00ca377c66f932b1849197e69f8cea8b8f171c6ec4647811a2c32234c6bf08d115d633d85750bd5144605d85108c7b035c14d4621a87e3bda30cc0b701560b6a2f4cdc90af236722e3c60d1ba516a641488e9121a146447a45a5882602f22c8c06523c9156629b89e2821f043c9a085588667361c1998d110ae636822c5c1cf0a2d142e013850a89e313c428b4555879a492a230c55508c210e421684331fe915562308555085e109c80545559ff610d48e54549927e2b9429a894a89e3) (q (ReplayFast.packedGroup 6 0x11ce29c852319fe03d469843f981ea118a1d3c3f9074e48e434d8473093a14ac41c837b12911276479837b15d90e9e6ca852b13cd065e0cb83f5074d11ce4d1852b19fd067e0cf8c7e85570324002849d02060aac54840c988e62792062c515019203147d645159fa20304821450986a6270a280c34502ad0a360028b7883333b7c146851503310086066804b0252008402144e380a211aa1aac00506a9136e08586b0893f00a4358446b81e21402224ce37079d1016266857f0eca11aa0cec19d24f10f96954881486f70fd43bf435b8d0a127a0aed16102b9062e2b1818a8693158c27142838c6a0a0a0c3c159030d0c2e0f684da85c33ea41a442a5861615d211ac4250a9108c61b9837a8447040c0d341f386b6197428440139df63a8a007cbe11a260d040078d1d00262b3404483fb07be042c20288090dde1dec679937914b1004e566821f079e3472007cd1317c208c42e894230682468c31a800f0bda07cc12a8d130ba2004c1338fdb1ffa3f7c3e980410ebe1d641f283c51dce4012009c0c7002645cc8a7804100ce1c343ac83e5078a3b9c8be40138542088c8ad8035002654a2111c033054a1f4a0f9c60b1a261744131826704aa454c7f5916d03e61fe440584051a3907ce11a8654801f174431a91a30ba619b41a0881b05e21b04341821f0446177c007833b04ae09248d8812b021600ac6908ca11bb61a4c84e82e10891003e31a91a304ba0924567810b080a47448089183101200d4a9482a10ef61c2c0f9800e8463344c2f5825f24c1004e385870d25ee1d64118801307c9206e1a08d1f1a3a296440d8c4a8f23082c07f91610f21206e0148881264a082c07f810d22c21e446794819843e07841e7460d82164a3a23ec5371ad50ace4728c7e84530fc439584b71e1611f415984d325664df4114418b8ade062a2c3c6131591160e085849d0b06376c08484728b07042c6ba43b18c1a33fc2c3858307622d723ffd2b90dd51f6656481568cf303c433c9046854f134c2ae82a7276e4cfa3ccc69f0fb10ce61fa856b067201440784797861a46ea323c33f0c8d1a6634c8b268ec71a0c3cc443f84de10fa39ecf7921690416082810316351b56a8b85b08d8f12341fd856f023e09bc1eb85f5a6aa024c9b082208bbb012c99f45d5821a28822cec0050bea2e722c8c9f7000a2a9c570853d021a4c1c743853315d22b2c582868b082a2bfc30690dd067e2ac229ec00509ca055a267c1291cc912766f78b9e8503031c14044798ae2145a15cc18926fd030e061914a815b02b415c8cee86c70d8ca1544778052347201ec03d1de21672239c60d13d103c6094812501e213e2233c04b0ffe0d1492b43d1800a049216cce711cde1b520cdc617033509160028b7683ef087c1e7419b8d461a0435f911d263a17441ff873d0cfe066c0fb8b6a845b1a7c35e41e1843e07842f68089095220643418047043e07842f6822d07fe49c433d879727a212a404486d51c4a023c423847308f21274232824500e60b64285946e85b3001445f82d90252078c267907b210e41f47da908b086e08d216cc12903c64e5c845907b210e41f47da860f0469091610f81e10bda1a0c02386d50ad2211c712822d04fe0d4c122427f867e0232122c21f0f2e022424e927109521d8a116c37505aa1b1a0f0c4a9043e022400280470d06189441181e1045a0dd493486d51c4a03e442380910ad237e42c8853d048908b604488230bba174c25482d90112208c2ee85d3095211dc1e8821f04fe08b40f088230baa18942548089008e389442384670ec714f42c8d2410b210f463418abf0ad2011c1b98e25043e09fc11680890c4a078441185dd0cf612a43b183d124811d8e2c883d187a20cfc0a391a084ff022441185dd0ba612a413f856d29b909fe04488230bba174c254827f08ef1b4ca6e427f83c218942548089000a011c07c82458252206c4cf876283c3208c2ea84a9043e02240238825002a3894423824508ce0784285808c83c3175416a88d1285609fc1a681e0848b087c4128015008e03e471286830daa208c2ee85d50c4a12a40448005105249a4468847704ea099c19d8245069a04a44cf9397212242347df90ad214a10ac11a4829904a005410f8847104612a4044808d04c60a6c048850b1bf1209604484a91046174c20f48238952087c04480470d0617ac13186c710330054a3746c78daa11e414d40478ce61afc3638089043e49c431a85eb0dee004402387af84c60a6a37bc2630ded1cce10f846486f71e9c3aa83ad06f606b22d5c26f0ade0dcc83785ab28391b9e0818733119d11b623692090dce3a9c2019551209a3b7a34cca25021a2fea235c5290d310eee2bc83bb08d513be21287af28de107cab8802702a613ba40ad541174a12dc1b8480f903e4caa402c0051741200e00d95668ffb00140ab47fb8a8e166a3f9ce750ed653923f4c61f29551f9631295408fc3174430b869f1bf91f763bd86ef0fb9198ea8e86628fbb0c0c32e93ac8fb3187ca9b40a9802e02a2202c6b1251e1a3468d41ff83fe10123e9c2a122151f2e36992f2873f01541cf41f980aa0fd40fc45cd82be3f52115c5cd08c107e60fc800504551f063b0957128de11ea3dfc39900211ef62fc8f788f6f058475b47b5a95e3b243da8b5f1f811ed67648fb48f63278c4b68385131d) (ReplayFast.packedGroup 6 0x67c0ab400b8016002409f800c801702642629259001200ac04c84c5113e00dc0548595001600545ca826f00fe02842d58593014e15ac0468f1d050602741e98354813b1a945ca889f09a21a14a4183db060a0272054c099030a11d413784c5113e00ac00484d10522119c28b80a92a761a940ef821305ee1b6201bc009014e026400a856b0d0a11fc2d9808d006d029e36087be806f15ac04c847f098a2e5444f81850056002400a84d119461ea490593150d86029c04180b101661ee401b40a7813209bc015800909a21a1421f801107323c7414186a503fa081204cc009014e0614778809900120232053c0a700563b341e6840700aa1e2a054c5550a2d029e0158736813b002400a84d10d0a1a943ad82fb03f6120a04dc01501f200ac6298742812f37040d289e6805700ac39584591a8900ae39583f51a89004601582f92b15002626886a901c60aec004833f003e004402a80970ce60bd422a4097803e038c15d8009067e004435484d10d0a1054310401186263b343628ff3082a004200fc01f067e002415d80e30d521344342833b012e3fcc1ec85fe812f001401681e304ba37d2010c25d04d9007e004821d0486038c04d8097013a007c05380210d0a1aa4071814b066a15bc1d78185002a03e41a086ea814f038c04d86850d52025c00a80f9013a090c0a583350ade0ebc1a0889f0dd5027604d80970ade038c19f835710ca0f4444f409b8d8a134420b841909f20cfc00a809b025602a442b826304d9026e0028bf30d7e026c8f984d100121b149da867301c61aa422a8215061d026e26880090d8a4ed419f82e9113d002619f80090e56025e15d8d448023001431d400986760024008834122460ac46a740118022025c2f780e30012227c1a0831109a21a1404e86c50ade3cc40f182b103e2013c0248243097a197c062914122863f4488c911f0872026a04ec4d1001213ea008c00905760054268809d0d8a13fc3d78311014e11c40088135281a1bda053c3a305aa0a4c14d93bd008611c41e483830e1e00443e982a107664d1c92a409d802a02741318292813b0054423809701c63fcc2fb84d10d0a2aa415d8341001202741ab82b50f150276354814b01fa0d8c19a409785760d04315809709a2002405340978012134404e84ff0d8a025a04ec00905760d0407181170662027208bc6a90d0a0cdc7f9409d802a1344362826d09fe012410340978576038c354801509a21a147f983bf052d002615d80e30d5200542688685108e0c64004801b003a012c14d8465012e4f342ed860708320cd416b839280130aec07186a909a21a1408b8ff3056e0024100861080130adc08b8319002a081c00482bd01c63fcc15d85db09a21a149218185013a1184689409d813a09a215ec31901c6045c7f982b70bb2033a15bc0e3022e1aa434283be822f0c6400a8207001213441ce4009802a211c15d80e309a23f941e68571094252ac20380210d861afc15b8bf300120a4c15e91f3039e0df2010c4d10d0a008408b43198632014c17a439d8d8a13e2102c20507d10c6615d83411de20c643c5856f07390c660a583d0857717940238341002a134410f82bb08022e5418c8c5309fe012c3ff431986821b2c2b788191a9d0aee00a821f108e038c0238ff30ba613443b1850b05750bd600282e98042049214bc5db0bfe006c26440e38cf6038c94182e905e20bcc17a80e31a8a15bca7082970ac2049489140e386320bcc17a839f00fe00ac1f5867701c635121cfc31905ea0ba41cf889f067e04921cfc2f305ea0e7c6a282f305e20054399439f89a21cac2b78865087d0c6617982f1002a0e7a14bc01509a2024415a805108c9081e021863d00e503863da89ae804300840a586a90822137420a8517067e0bd401380e1000a04a434283f529ae073c19d83190bfd0386010833f000a04a41f883f505620d046a340218042095c19d86a9004e007c00c8025061e008428595a9040e0cfc002812909ba0bd4070924903c64dc42dd87630abe554400a80f8840f052c17a86a929ad038619f802102961aa42858019000a007c01384dd004a0c3c25082f5039e0384021825f06320d043b189e7045e1452070c021067e04a400c801f004e1aa4012830f2aee038400c80270a16186c20340e18d52009c00f8019004a0c3c0e784a107f6550c18c8341002a03e414b825d1e8e03842db86ea80430cfc002812909ee130c8b0852304c200841038b008a470bd400281290d0a130c0a586a909ba009c19d801f0032009418784a104860cd40e78319248645841348305160114568a385cd218913c657193a9129112960e19230893b12740354317862e0f1c99f84fa893b1284731861d0fed053e29d933c82930524aa88ea7029d04164a78105143604244fd414f829e506a0a4c4d11d9a052428b43b9877216d220ec24702521074a5584d109e1053e00c801d287e053a239c41f28de417a231d46f08c10fe62518638874f146c94b434b8baa2c82196c1df0e5e106a08cc32d074e04646ca83b51a6104662938119065a0e9c1a58d1319d20f5c566434b8c82351446f837b15ad0cb61a5851d065a35ca1a5cd95065b51e408c83a708be0d2a08cc4a5000a00a41fc80ff08c604642918473041611246e04119874e0464479832d1b2911ce347878f02ad0fe623983f91a79))))) (q (q (q (ReplayFast.packedGroup 6 0x42140a74217a71e055a10ac15708fa2a1a103c25d04ce179a072ca3501c900de00280371545077629981dc840b00145524201984e367439892ae809b0134384800083fb2bec2978ae283f70ac41058b6926ca2faa0f8c0290562082c5648c1c808f15b402391548383042c0e081190d6907060e0800902164a3c58281c1027e0704004810b251e2b6a0eec5391ad507060e084db0d1a042c35a928f03ba35ec2998d1b014a374a0eec10b0d6a4a3c20a833f0c6d070626d868d02164a3c585810b0d6a4a3c5738533082a2b420d5c00516fd01d603a8724835301d499341a580ea3e2a0cfc0750dd9066e03a8264832f01d43d9418580ea4b9a0a8c0750de9052e188800e826b4fd405c8150822f1dac3b784fa8203358453f80fda71e043411c40f19b4e2a049c78d62819f2abc4fa8ac921be043410580ff15be03d41e740a5843e057204ecdad2552368a04dc0991b7a026c683809d014636ca04ec09b1a0e36cc04e84df1a75027604c8dbd013a0d4c4ed409d813236f46d58d671b6600145c8809d18220b7c0848531274a0f7c97d8af2813b02646de80cf1b6601d40028b91013236f435183110136341c48183430c46028c4ed95371ace36ac084853101521cec3d087e702c60eb41d486d50b6216b40db82a309121f3413287270fa20e4443b858e8133026457b809b1a0e36cc04e8d67014a2a149c784df1b55038e086938f060e096c9a140a583ee36ca04ecdb31a76026c683890707ea0ab43b5927a8137029404e8af7013600145c88a85271a359c0528db3043e1d22052c0051722026c4ed80a51b7a038c6668a8501e21ad4404877b119e0cec60840f1814a184c6de40e3814a36f400289db1722026c54281030282304408586b5104e4f844098c7b041608c457b40cf869e3332052c005172202946c489db019e36ac1a08c1106462a12067c0a50f320d046c489db0136304409c84ee814b276c0528db2815304243ee40a58c4a55046d580051722026c1a08c11095634ec1a48d67211e16c204dcdb30136276c29f853b0a5236f46d587e51b11026e04d809d86a636f204dcdb3120e14cc29c85271ace36ac6c48449172a085c1474099800a2e4203ec6c90da20f04318407985c2032201bd365155900be0e08d968043087c010834d0c8d008612f8020805b0dbc9e7402184ba0c341238dbb004200b409484af24c23bc401785d11d0600ac56b402f8ba2097411580cf005e04042cd847723c500b61868129043e0fec56b4021861a04a419c825d04be00dc03e83fb004201e4016407d861a04a42b584e28043014418681250bc204a4342825d04be01e4a418037004201f4355810b0c1e376a03ec30d02520ce412f83fb006e00844d183b119d500de1868129048e0ce412e825f00f21e2410d8ea1061a04a412f824704ba01e402885d1100600dc21d83550c06077418681290ad61a146aa83b90b9101e6124807880430c340948339004209742b58803006e01448f786851b761e2412380f1095e178404c821b1e5e0d54301807d21e609240eb8515228e15c43cd862d136a4a640cb4099861a04a419c80210ad612bc3ce802d861a04a42b58685005a0d547f38ad680fb0d54301913e80f319ac339826d171a00a430480650eb901de1fd85ed24c2116c15382a880eb01d403c83a3011a247403b860c80f301d403c8077093d01e603a868b0d2201f444e4077922221c43fe88090e9e01e403b8853153e06ac07f88e70316237203ec33b118d01ee09486852ac101d603a807b000a217203dc07b00ea246403c807701c620ac08181a30ea249b4467834110c101ee41e8075814a01e403e807700f6241442c8075015223aa03ac91900ea01ec48786e510b20294482809900f201f403b856b013623dc26681a880f701d40528919013a01e403e885300f6231447c80fd1ad6045c3a8874d0f0e49cc2a9854f0aa2485c47685710cae197435080090a2e225c0988eaa822f01d403d885300f201dc05281ab01fe03f46b589090316236207ec8f900f201f403b80a9899606a203dc9190dca029403d807900fa23fc3f685530a9e239c478857100120e0203dc9110fb61e4c48c86e50132027403c807b118e0d7c45683731c4a237203ac853013a029448c807500f201f403b800501fa2414466888f127a1d443a68753035249b493980a90f4a131c26584cd0a9e0dcc47588f70ae21a840048517113a4c543739279272a0eb441d80ff04160b24766814505360f34027801081fb029403c807d127a1d349398e3111fd0296052891c81c70d4c48c40a5814a214c03c807b01c624f43a6934f06be22b2071c09d118d029646e809d118e24642b4809906e63d4405284d9121623c42bc869501f9029607180a50ae224642b4809906e63d4407e40a5923215a404c83731ea2029407180fd90a6242c49e874d0eaa1d4c8fb87ef0f4a1b746b785ae81c71a4c34b8915123201d444c819b122102962b4891901320dcc7a88853121624f42bc87510e9a1d54478878723ee1fbc35080e311a612ac0a785b1106e14b473380a511ce226409883511d62055a071c415122a44141a08898818b04246b540a980f201ec9a780a9118224141af88a681534d3c939807900fa01ec718855106c222e204ec34f123102669e98eac80ff399472c864b1ce500de00b81d8801b) (q (ReplayFast.packedGroup 6 0x1e601a80d70d061a143438079050640e46f340798192109402d868502be01e4124850f01d63a0473d82a101bd01e6064816102be1b3c34186810d0a199c7258e4f037e039c03c816f038a16e42ae83591cd501e60df80e70d061a04342841500f212dc6a340e78216568420a815481931a0c3408685019218cc4f740df81be1dd49ac8cf50c7e057c74440df818e04ac33086690d020b3c1d1864906aa042c19a89ef02be3a6424c8e76806b035c212820b00b61b3c36886c90d021a143438443022a38747a78f99006a037c16c95290e164c44073850f01d603b474b8eb302be38143ec89ee81cf05dc76e40df81be035c2218f99000e140c07f849501ce3a5c0be85051f3e16e4a4040e782e23b7206fc0d708863e6470e8161022a139c3418685137d035e12f800f01ae037c70e40d781ae003c06dc4310305035e12f800f1c16052c7b8409f80aa024e3418685087a392202dc05b013e024c130800f01b6035c25193f50306382a06dc09301b5035e13080d7012600a41318e1c81af035c02d809f0d9e1f0413240d784c6199433086090126093c056ce1d005202b2049c05b013e1b3c3328661038e1f04049824d0e45024e02d800f01ce10c404f87610d9e071c38e88e108f63a8401386670126035c24a83050cd20a141b581c90516051c342801d0d0e04b41e187c10bde1b4436487bd0c0a3c6c16c8eb308a23cd2073c05b013e1d8436781c70e3a238423d8ea1004e199c04980d7092a0c14334828506d6072414581470d0a0074343812d07861f042f781d31e52397c754860501ce1db4784409380b6027c3b086cf038e1c74470809308f5074e02d86cf013e071c38e88e10d061a040e98251045e3dca0e9c05b0d9e027c0e387c10cca198439141c784c61a0c342805b0806037c0074183885a3852049c05b013e556c007809301bf037c0a5c439085e3dca06fcf7108623e62049c09f00b63a8400e80df0d9e3ddc049871c828f00d40198eea81b7098c1308e1c80b7016c06bc6d10d06095c423886e816f0e542be405b84c61a0c342868700b602dc09490391c9d02de02d824d0d020ef41aa80db0cc219a43fa881d066902b634186811ba9016e04f807100b602b425086cf0d02199c209849b0946156c05b8333019701947d140b7823200a47cc40ad817202bc05d84b50b4a0dc4101405b869a09fc02d958f069a1a0c3648681015a0c140ea883f1a8d02b633286610cd21b44340861905b61cb438b9385015a019419f83651e3a3daa02dc6830d02016c1828b03013e1a14341859c815744f472e405b867e0d340388425013e1b3c333824d04ae016c7c181cf038e157406581cf1db1016e0ac809f0d061a140a3805b072a3d7c05580b70d0619a43688bcf081e0d9c1128ed880b7051c04f86690da21a0402d81c3297a035a02dc6690da21a047b18e191e2e3bd478e803303da0d9c0348f270e163a4c97b805a828f02ac05b809f0d9e1a043338571019615740c98225011a035e78e8ec681971a0c087409f813e0cec0658419013e19a436880d703060b4a06bc09f069a032c20a80d704721a04342899f0511035e13080cb0d021a1420a800f0472056c4cf8f87086e3852059c0071ca5027e13180cb082a02cc065882d0c32051c16d80d7013e003c0a58f8d1c3a10d47cc414b801e1a0c34086f0828f199433080bb0159027e30c882d0cca198406f809f29420b6a059c2d10166032c330866704c6095c1308631082e10540a58419060a56cc0ad81470a2e003c06584190d061a147be846106ba05f20a6c6810d0a32e41c28d80816702cc0a680cb0cc219a433382430b164e1a059c0cb0cca19840e980b30176098c05641d383ae036c0e9428984c63e620ebc0cb067e105436786830d921a1414481d70b8a172406f84bf081238d2144c6810d0a267c76a40cb84c6032a132c6830d02351a11cc6cf0d92568cad742318d061a142424183a97e170a065c6830d020994390826501961a0431a80651f4d032e065868104ca376c11c86830cc219a436886670662171c0c1824d0c62104490e828f060a051c28b94bd0b3247cc61f8f050be23daa0c1c18305a20b5c06582390cc219a43338231017a05342a08bb723e65332118c6830d02104419841838d061a041328b028197099411c86830d02199c0c18331046218c4144828f05ae0b44065428f8d061a0458142318d0209946ed86830306171c349833104720b2433486d12b660cfcac784111e7a4e141828365102e30fc84e8ac68307140c36786d10d9208c41268f1b03da0a3c0ac833f2b663e6479e80071ece0b640c1816d1d2d0a3e28186cf0da21b2414182d9000e3e62141c6850d0e04a2136c33f0a79099601486351f4e1a0c6e786830e7108e634189128463095c77c421d9f1a3874007859f08563dca0a5c6d1108e20b2007c00f02960d3c64f8d1f17c208740a58231159655241058239000a2a8211cc3290c8a385a118c21d0112344a10ec21d1a31045e2b58116843b08741a7814a843b1ff40078acd043a1dec0a58ce91a262f8452c92fb2a260fec679421d903e003c68f8be1220a327a007c311001e1ff210bd51d28f5052e68e8217159a1ff46898ce9008e052c046421b95921e4486f4217959a344c68e800511aa342c6748a59042e1fcc67940d184ee0864068414f919e) (ReplayFast.packedGroup 6 0x1c4c3ef826901061a040148ddb00b61a0c2e38f150c5e3d4a041c4250bde00a430a40798c9e000203ac43d00a70004013800f00ea036c03c847500a501e670584391ee101d60008027092a12fc069805380b61b4414d803b8d061a0401d404d8586155a01dc0291605000601d80010d0612c46a2403b800200ec2218f988077014c0268001084a00ec013805b088610f47a78ef9006a031c033870b26224bdc4068f1b01820b0403a80dd1db901d604183cb1be23f8436b8f9f1d2e14540ba8eb280a701340008425004e016c36786d10d9217bc221843d022a3d3c01a80c700ce1c343ac805308460f0c03a952b05b101d634286870279014e0008425004e10f401a804d0886016c7a780c700ce1c3437e870b26224d7c2f7803b0a061b3c36886c9000e0b6477c805b1e9e0de4193826923d61ddc3b48f3503d63a5c14f93b302be1eac745820c809b387422180018076009c02d86830d02013431585ef0002380c6fb80531c1617e42fe8e211bf62034173875f1bc64fb423780ca80a737dc70a805b1c06003c36786830da21a04342840308ea102414d8de3013e489c25984b9046a1c64ad6935b017a20341608dfa8003009c007849500023bcc2178eeb27ea024c2818053016500063418681009a016c31585ef0bfa17e424a807500f24fd404988e10a06014c00380011cb101e600786830d02013431585ef0bf217f403a842f01be3c2440692f70e16032203ac05b1e923e6c789830b05ce1d7c72093ed08de23847bd85bd1ee1013670e804d1f3101a6212805b0d0e019c03480791d8605640b082af1cb100ee01d80270d061a1424a80950886003c03a8df71de610bc77593f5079a0d7428180b280eb00ec01380950d06110c00785fd0bf212542f7868500ea022c25f840301a6035c06fc05b1c0610bc79f408b801e00ec2f7805b0d061a140458e031ea63c0421790691e7e4bdc23a83cd06ba1c2c71987b71cb1022e01d800f0bde1b3c341868501161c742818417000e00041ae80d781ae10bc6fd82e71bc5000672a82e70001035e78482e71c71022e007846f11c2022c784842f1bf5022e2f781ed01161d7c97b93ed0e1603247058e21019716f470640c98d021a149f8853f0dbd01d602d803b004e025422185f90bfa17bc70a8f491ebe3e6c7898057018e0a8c83482e70ebe4d6c9648e4127da11bc4708f7b1ee20f14247845d034a061403a85471f2a06bc74885132829027e007868503ba2bf204ac05b0d021a1470e8f99009a109408a8415012a16a413482410c0a3b7438a809e812b3be4019805b1e9e031c21280670e221eb438693390d9e1b4436485a7096e025406482d909ce0584158854481933b742dc81691f3e141474b40958d9e1b44364800705b2032404a8edc81933be402d8f4f244e3912026c4950d9e1b44364800f02964fd4049850300a6001c16c403b809a009c01d8e1d1df2016c7a78f992422052c04f83f901830a0479a409f80b638747a78ef91ece3e7c7d380c700660a8c0dd8491035101e602d80c7018238ca026c02700b6484401a803b1ee638747a78ef9018e01343b985b9084a019c38693390eb2489c72284931f020f141f186cf0da21b243438f9909ce0b64031c177055d013676e803b8d061a04221862a806b051c70580411bed009e04f8035005201e419f834d004e1a04342803b029a2fea01dc079004e00ec026833f069a1a04342868719861a641c28a9c809b0cfc1a686810d0a1a1c0868cc30d320e145d44027849200ec03c80350256182c06b804d02e2018c670833f0192009c28180071da9009e7418027214d032606f8f5680c705c43328661082a182419f8ec71e4e1b3c36486810d0a072c162857b0b7e034c76a8e9d03fd013601d8079006a013407f812b0c163c24782806319c2139c78940638cca1984064404d807603fc03c80350256182c332866100c63a14064804d1d09018e01d807902b200d4095860b01ae109402d80631e76381c7ab8cf50e164c4497b80cb19c2037e2738f5e819703fc33286610bde18248778f251ebe05f415f8ba701ba12947b14063807603fc03c80350256182c332866100c60326245860880c700ec03c8035009b338407f812b0d0205f424a80dd00c600a46ed85f11f36139c7ba403b80f2056401a812b01ae109402d8249007603740bb81711bce396472a8e4b092a031c67a913d0e16397497b80631fc239cc1cb8e56807700d401d807901ae013406480cb0a263b1c124815901be37ca065c60b0d0e1a147418027027a032a06fc05b1d86031c73b913d1d79032e92d81cd04b1032603c80350076032436786830cca198433486c90d02199c2e29547081600a431a810f0195032633086670a2e05b4727404d806a00ec03c80d7009a073c064860b0d0a3a0c013879704b1032603c803501ae1034289817d00a2073c19f834d02561b4406480ed01410326095868301de2c02026c0790d0200d4341803b0256035c36786610d921a1433385c5009a103428b814502da03bc1cd8e68809b01e401a833f0c16035c34286871d06009c853813d02f900ee03c803500b6092401d81771d86193c01a403b8bde056402d86830d0e379c72c8e5f1caa18fc150870b0e1a4bdc99c90ef04f6395c0f580c900760132064c2870dfe000203cc0790d0a1a1c3e781291cd1))) (q (ReplayFast.packedGroup 6 0x4ea407e894515a6184c0ed800e807700ec0078613040a077455789f50e0a2b7a01dc029019e081201ac033000a00a4557821b154900ce6058af100520dd40028b8905be026c0808ac921be082c07f82b10ade3a8c6c183bb1b461ba4018d203235100be11480f4804f0c440464007888251ba000c00100621114018800100e21a143438129000200c42238001006201c4013805b0d021a14364803b000e140c03f959302de080c367818d00de1a0c25080bd006a0aac01740078076009c02d800700fd00c601380010d0619943308681006200cc01f83308067000401987290076009c36786650cc21b4436482d9000e140c01f95708067009c00086650cc200c4019803f84a6182201dc03100b63d240138f9b0c923e6201ac0270cca1984a7c4033804e016c3418681066200be7d38f4f0c963e32013c0270002016c01780311e923e6422286531f0d00c61338000805f1a04019803113de009c34186851aea147c01784150c6900c601d802780021b3c36886c9001e00d40bc8267004e39a416c842d0062397a013c0332b4a00fc00780271da900d60198035000100fe019800102f600d612e804300b61b4414d828e8067000402d86cf0da21b243428687006605ec12e8053007e015c02692490086099c14d803505b1015e342800100ba1a0c343810b00ae35dc4f58ba1184204240b3874127bd0136000803302f600fc1338053009a3e6434286cf0d9217042ac404d888a000201fc03f009a019c01f862d23f60004019825d02f61a0c3428687021618c4034807500c640e4734407580b61b4414d83a300b61a0c3438f491c820a8c1d28ab1128e050455340698002097477940678c5a00fc8fd8379000200cc12e817b01aa003c03980430032099c12980671c02184c02d8e451e9e3be478d8f2b1d2d019e000805b0cc219a4188810b0ee20cd201fc053000200cc0bd86cf0da21b2402b80690406019c394800f04ce00fc16c4069800200cc0bd823080cf0004222820280af000436786830d0a042c31884850a863b14222800e80a718b42b8805300524a62029c05b0da20004019825d01aa070c0c082930d062c1201ac94d15ce042455540338d0a18b434380330ae200d402b9299037a00ec029405780a600cc000805b0256042c03781d100e201f2029c00f0c2600d4007803f009b00041338f98807f149c0034035806a003c00086cf0da21b2402b82670c260b6201ac03f00ae39a43418685006a18ccad0403f80ae00fc000403580ae000436786d10d92111c16c4033800200cc2228034807f05cc92d403580ae00cc01f8035009a3b5434284e70e8a35aa026c057000201c41188e68806b1a1402687451ad6014c01a8e5e80af0004342868702f204a2029c44100010136000805b1e923e1c7b8844d0ca63e62019c03f0d0a0004341800f03ba00cc02695ab1ee1013634281dd0d061a1c7c3923b08520852019c033000100fe36786c90b8900ee038800080670364400403180021a0c34295aa804f146c003400180b61a0c33086810d0a199c0008031007600fc02b8cf100a605649f9870b006605c402682cb00d2009c28b80b71f0e3a447ca84890372065a013c001004e00ec01f8053069a00cc0bb817100d20cfc0ac808d00ce003c03a81e5290101d63408503082a001c31a80651f3501a60268053006605c40bb834d067e056401f802700021a0c3428687040615c40338735063e0d2c5fa406780b633c472a807f1c962aec055404d80a600cc0bb834d00021a043428687196e01347328f87006a330a019c03b00b6009c0338053000200fc678815927e61c3437e80311d7200cc10881ed0ca23c3a033c0010062097c32786511f19014e000804d05061f3c732404d8ca200c201fc03100021944708403b8062009c02d86830d02109401d8dfb007e382c02682691bee18ac2f782e711c2378a026c4250d061a1401d803f1c160f349d5403f800200ec70884271c2900ee000803b007e37ac7c3403f807610943418685080600040138f0f00621b3c1e688e127563b9471e8eef0bde0b9a01dc031004e10ac21b803b1e363c2413c864b1e3d00ee01d825f007d00ee0188435084a009c02d86830d0209a43158ef30bde10d42158425101a1d7c99c8f71244e2384720403180621a14343812900b605dc761403180b61a0c34286871cb240e402d8e59006200ecacb4031867e016c72c80011e8a380c67880310e164c4434186850d0e1cd45fa8ec302e20d347a48e81196e2e9c18f403b9e9200d628e80068063016c3428687006a019c9f9803102b2013201ac05b086a3d22013c05b0002009c3418681006a09547c682490da21a14343803b052647ac19f8583099d01360948e58806b0954124805b006a009c34186810d0a1a1c02691eb064e0cfc19580530b06194c02d86850f763962029c05b000233c47a78ef91ece3a5c01982a3036e192c7d39205043a3e0421284870351013612a805b004e1b4412482930076016c7a7864b0c6a3e9a01ac2550159009e01a8027000217f43028f8d0c963e9a01ac02700b617f47a7402780b6009c000864d1e89009e00086490ca618147c8400180b6009c000860b006a380c134804d0c0a1924710404d804e016c000860b006a380c1348649009a388201ac0010c16014c03a8027006a016c03c8f4900d2) (q (ReplayFast.packedGroup 6 0x1a2028cc7f1826389c6e2402f800a00bc025c02d07e215bc27c867901e900be39580630c8200b403389ee805b012c031864107e203d408f802f0442114c016856f09f2131c07f8efd00221cac1a4810f0a961f5c936935c809703d4090802f06922a9a017c56f07e253841ea82ad01ea03fc090864100c61cac6ea81190066436c0ab402d9dfa0fc401680f5005e3c2c13781f506d2135c02882c6805b3bf403183f10ade5384016806d00960d5407a83d506d22c0a025c00500950146091856f29c20b741b485f4809715bc036802d07e201bc07a846b00a2012c95c8b0280df15bc1f894e11dfa03d41ea8369161901b677e872b0b36001403683f108b101b698e856f0e561384313807704e100b6000856f00c600b4801808c805b018c39581b50ade0fc4a708efd00221bac08c80290d5e20243bd87d5005a043c036806901ea0f541b48b0080db00a41a38096805b3bf41da8005091a15bc1f894e110060a649aa804b0bba0be422c802c80d301642c49263094e11ec229854b23d219745c18a792a1e272a033cb9f183e370c6cb83231521018e19f800500c30fc42b78061003211aa030c00501ea15bc1f88125009601b49b1848080bf042407d92e480bb091c28c4053843e0132018c053069200c202bc71d092a504a029c04d0bf600c2026c0310892023401883cf001e013402981dd008e2b8a029c005009a02340ab8bf914e205041a689c2809b00a40078533011a00140ab87031446437c1a6938a807f15a40084031811a00c458040339842304c1dd8c00806314041a2800f006200cc158820b03f614e42c38c12806700c42808345001e0d349a68035252600cc404877b0b1100d66108a93028227aa019c3b700224a4c404874f0d16172c2b784d324ca15c42ae817f151e088c4f340318dd20dd42808345005200cc61082df0d222b2494e820b01fe1cd401882b08067000401486e906ea14041a28a8f03e200ec9018469002200cc94790df10121dec3c682b901fe46a4072403380021404547837503e211a4008856d1fce4f4c374803b00522ee40c4827304ce3ad2013c60f001d009629d800e80230094013835300222bd2013c011007e009c3728db8804f00440138db10022078469c402786a6009601a89d6802336bc0128a810022358c08587fd007e4e3407185330416003c26f82b0804b00cc04640118022009471f80250562086401a803f1356235c08b402595a600d41da894480232bc4013803513aa23f469a83dd05e607044098033198e004463a871b013100461ee8025003609bc17b827700220dac07a8198806b00fc0028159009a003c02980350df20ac41058339004e29fc5c490cb038100d602987fd006a4ea4691403595021ff401a805f007e014c026809b001e4ea402b93d717e20fcc0e081f51012021c9ab4053809a003c01f803300c2014c66384df1581014e029804d00c20174007803f00ce54dc3518aae80a7018c026800f007e0174954809b000a4f5c1c2805280cf188c578406393ea018602e8033007e013400780610dca026c2d3809d198e085c63a803b1a6901863728623043e3b8a02ecdb115ea013469c805b8952003a026c05d009a36c4026805d00b6087c57a405b809a017402d8e371a710176540805d020600fc2d3825b0a7e017c9728a41265a1acc0a094eb29d20a8c404880710220b8c172874f0f921cfc0b2816702c6044403081b7034606443a3874b26064c5c393819b02860e442c290c080bf00cc664405d800a01345c7805b00ba03fc5c48005154a062c0fb405d800a2a040198b47007e169c0268b8f04b614fc35988130f4e20243a781a700ba529c04c405d82fe00145998099006600145a3803f0b4e096c35988130f4e0ea41bc9337163a41dc552405b950201340028159007e169c01980f300b62d1c5c78b7304b614fc4ae86b30136202440888e5266e1d3c39f81a702c606c407494d30321016e0268db90a7e2a0401487031ac5015e9d48d60809b013453f803f0fca015c019842502b2108401f40578f3200fa026c03f009a015c44f84250f3211ca02bc03f009a15ac212800502b21e643ce86a106821072026c057007e00cc02e834100b62f2414a8cbd009a550202dc057020600140ac812900ba14d41a0803f00b6550412a825f04c61894848908d213607b402f82df1815017e18187810ea604440d6405b800a017429a80570206056401981292112077c1a0805f00b62ffa02fc53501521cec081816700be058c0b28425118621dc9ce8133026e1f1c1718755117a06443a381510786106a02ec057006632dc1a08bf100b74f5c04d40578682001402d800500ae2e0458e81390a5200fc37286bd030e1a7c3078b8a80b718945c44057800a0d0458e809b007e55040198005168e0e1430f805380722e2a013c033004e302a01fc00502ae026c01f80530066015c66482df070a3f1c3be879f041647dcaa4838f2655015e01f8053150200cc66393d706a6275201fc03f1819014e019803f011a36e201fc03f068236e2026c625198d00fe6d3800515e6055c04d83bb1b0a0024078403b8002374201ac103021229a2019c33b069e36e40028157006a00cc0fb803b006a00cc02380f0807700d401980291c7e0ac4105800516ca2b245f44035800a00cc01a803b154a2abc4fa8adf05be) (ReplayFast.packedGroup 6 0x136290800e809714b400740478a8e1682008c55d002101060ca8010806f159c008403589b20042019c5a31f761682014c56f087d0086231800e803f3a0c04e40158096055a005c01f006a00840148033008e002c00a84ba806700a403380370d2a00cc026804106fe5474370404d8042007c2b384d3006a00ac014805300d21bac002805900ba0134a728317053901661b980588067140c010801f0ace134c01a802b00a615c4045803306e6013402cc3b5022e0f1c068404d8042007c002831c8067008400f8571232a05fc3fe80370052019c020837f003e00ac01a80211d16013411e401f806e00440108029006a0164005804700a600ac1bd800f00b60234202801f0d8e00ca02dc035011200aa02cc035004200a4033803700b201d418f805b0012011c33180410d820dcc37580f90065008601a8021002200a4033803700ca00cc01586eb0ad2017c034837f00810196019802100221594039805300fa0104178802b00be0de483b81ef032609d4a33823f05fe0ffc1d5405f80be01fc93687c30fd600140ab808326ee0c0c18383df0cb6196410585ed031e182c04680650be501f63fe80370052019c041886680e701cc02f40218056008401480350dd607840194021806a017c010807380b600a40338037070a00ac03f807324da544c3fe402180fa010402f803300561ff40148067006e0134010807f24da1f0c183937704160f7c0c78039011901fe01b88211f0a02240464021809a01cc1b9856d05e2132c2a3837906ce05fc98a807f008e00842a68571010e1d440d34087a4da1f0c183937704160f7c91685ea8043151c3eb87db24da1f0c3aa830726ee2a7c10583df010e00849aa407f806e15fc93f8f610fae01943e1931d00fd01f6039805f006e00a4033837f031201f43fe401f803e27ba046c01f1bb5022e00f85e88107007c3984079803e2b6203bc01f1605019600f806480eb007c9664073803e2a62033c01f19c5017e00f8d7c80b7007c6134059803e3722029c01f1235011e00f8d9c8083007c6474037803e3782014c01f006a00a46e4801f0066011c6ea4029803e00dc64780410b4e00a201bc01f0082004401b8d7d0996016c6f086c1006a00cc03392cd1b9200140ab805906220dd448d9279033a08043bc927500a619f4338867b1baa1034956823a806f007c36080350066019c6e48a9900b20c440028dd507ae00da02dc01f1a9e007c0028157006a01346ea4059803e0cec6134053a4e647dca029286809b007c07f818b0e61010600f83451532007c01a837500ee37246a78dd506760d3401bc01f184e055c4f7814f00b500d600f8b0c8067007c6a7402b803e3752014c01f1b9200446f08a99070e309c002815703d20cfc4f7402187da092a00fc02900420d2400f8ad680432c0400fc01f017e0ac200fc02b043e00a4016800f0136007c020811d0216097c8a38029013600b400f80410ade0084002832c805700a42b7809b005a007c38e833f000a00a401a856f08d600dc01980690056026c016802100f211c42c08082806f00a4137809b005a007c75040358052026c016801f0ade024438e40338052026c01a824303ce00cc1fe83eb25d61b3404586c30056042c016801f001e008400280370082047402684f518d64e1c1bc881d00a6008416482630e0214544c84053848601d4134404d8052026c016801f03ce00cc1fe83eb25d600d41218041006e1b34045802b038220243c6856f0042001438f833d09ae082483f826b026a4e1c1bc881d0f6a055c0898982808300a419f809a806f00a404d803307fa1b34045802d067e01ca01ac0290ade00b404d801f0f8100ce014809b005a007c2b7876108f609bc750403189a60042015c349005100860148021067600c2010c021005200b40528ad6804300dc01086c100520d6c01b8029067600c4015834d00b200cc01a8804806700a404d82b10416001401981b500b21acc40488110ef61f8c2c489af0d12026201bc33b0099008619d80290062014c01b802902ba1ab40108ece806f014c0208029006204640ae820b013600da029c041009b00a404d8ad480830cec014805301360014158820b012d00a604f80ab014a00a4020800f015a14fc002808d0252022431a820f216501060468005272d00a604f80ab014a003c056853f043e013440486ef0ef600a43fe81090a6e017c18195870cba0b94276804107c208443ab8851033d02b604689c3013e02ac0528029001e02343fe8537126902ae3fe84e5011b027c055834d04da0232055c33f00a5027e3fe80ab03fa027a055cae30b221ff456b84f108be003c299809f0ff9014e05280528107070440887e30156002402c810f0b5a020a055c011090a3ef47708082813f00a4383409d8456003a04dc02d006102669ca8b82812f00a45b48d491102321204ac55b0021024e8ca8010811f0c441c585968117023c1584083999e0acc6e2407f874e003a03ec10d1d15019e2b68066809b07040264079844e1722000c001063501de000846880eb0004921407180021632037c00127dd01b60008aa880d3000455f406780023f9a031c0011c450186000867e805b0014016404b9d1631fa016c02d06a60182017c6291d0500b6002804b00c61cac320802f03663bf40168059000a00441f8856f021e1acc404877b0faa)))) (q (q (ReplayFast.packedGroup 6 0x8e36580ad0045004e00486cb015a004a077c05901dd0376057800901464354a6780dc81eb002402c8943001202244e540f3809e01247b640c180b20194062801709f619bc02480c0818b0f9c00480f102ee108c9088e63018a4932078c01b00b2027c05880ef815a0192075c03b156102de1b980b681d302a43d080e78fce4b02071cbf702122c8a065c1bd020a0e1406581568103038c04040e5815a1712066cdcb011a0e14609406f80de03345f740e38ae615fc6e540e1813e02c2038c01709f2128433e850d00e1037e250808f802e0024211823304f901be037808e8017127400540dd8fc2002a06dc06f0f61036603785d681af01bc56240d580de32a2069c06f042503460378126819f01bc1d040cd80de0e2a065c06f0275032603781e48147028c00540c7a892002a062c5cf0015000e0378002818354dc00540bfaa82002a05ed2a9001502eea01800a816f01bc77b40b5a5f6002a059c93b001502c635e800a815f1aec00540ad8dca002a055c6b90015029e35b800a814b1a8c00540a18d42002a04fc69f001502760378cd6813701bc5e8409980de330204bc06f196d02560378ca6812301bc1cc408d80de333a045c06f1321021e0378bcc810b01bc561408380de2f52040cd990aee362a03ec06f0a2101e60f089b2804f009c5364077804e286a036c0271255019603781e280c701bc66a406180de264a02fc05b004a35aa017c0b9015e02ec24b802e806f00241bb803680ab005c004946f065d009e02a804f004e017c0378d6b196e141c5fc405f80160d4c0278bfd004e35ac02a89c7064606aa013c06f0016013c02a86e5004e2ff40028b7f00c218a41a99537138e19b402f869d15ce286401d8d4880c3002c0028b7f17fa0d4c28189c728ea1e5202fc2df071a233a013c00b06a600140ab800b00de009c31495370cda4aa465b805f27ae0184027820717e90186005804f07ca2f9202fc0611381009e002815700161b94013805f00c208b44e0406180de002c3728cb7042e260c4a0803b1351017e083800a804f002c037804f00aa140c65b93d70206009c30f8420804f0014094850300ba2fdc31780270e79017600586e50459015e37186430b5d0156005805506822fe202ac05500ad01661a9800a80af1424005405580de32dc02a8d7727ae091202ac06f196e01540028b7127ae357202ac06f001632dc6bf838527ae00e414686172a8235ac20a802500a30164166404f8682002a024c6290015011e312800a808303140ab402fa63200ca014c02900ce017c7fc4029a01201748e4401f803e52344f1401f8afe00a200cc0172a8a50ec27d401780161b2c2b7856b002e1af4337801f005e006456a402f80161b2c00b86bd0cde007c2b78009005e011c0518ad4805f002c36580170d7a19bc2b7866d040e007c56a40298aee272200bc00b0c52002c31280168037187c00540178712005c00d84d50012007200bc56f09e60684aa88ea7002e03da00fc0170036002c27b856b0ade00241a7835303c6007c314862504ce0104070401f8ade002c36586bd0cda28646a2401b8016002427c950d0d9600141a987670036007435e869f003e03343e5401d801618a430f841e8037002c12e825f0d7a1a7c00f40198016028c25e40178016002400e83c70d96005c49d83f709fa0114017401780160f1c365801d0012005c27e80451d42107c30f8046802f0f1c2b5801b002e006401484bd078e015402786a700921b2c0048263008f002c35e869f00410106005856f0d8a101caa88153000a1a8c1928062807b31fc0ab8a770de6364201bc761006700c401b40238ec211ec009c05709790026005835300123a8c36580132892187c02340098046018400480330e6d00261a98061000a1a840048313083a1b2c6ad403389a215bc1e3950d0d420d4c0028061004600cc28b920b024900ce13780612956187c35086bd0d9a09bc03b856f00120d4c250803300c252ac01e857109a20f1ca86800501fe008c1a7806d062e180402081cf014101060f186cd283a01440208003004a430c8908315183901060f1912f22660104032912c80a300343bc91f700a101de00486a100c21b94a9b87e9070100ce040808500650186011816a808f431c76680230d4200240a4402380ee01e40118ea300263b343698de508020fbc2f180b52931008e03c8077027e028c350834f00121344091811b008e2bac03082ed054a008c82e407980ee0d4c05186a100121074312801280ef0d4c09f80a30d42483430b85d1082e1b0c009904724c2179c18481d9046d00261a08008806702c40194009801204fc03b4009801201e2031c0630ecd01de1a0800900ed01ee076955e80df0d3c005406d80261fc4361807a808f4dbc053402b8c164844015869f2a6e01f4020c43d00da125c041860b0056484434f953702561af40ad84bd08da1b2c2d1804707d600cc2688013008204ba036c0830c1600ac908869f2a6e04ac1e6955b09a2004c3f8830f2426056c361806d02da4b5a020c04100dd020e305802b24221a7ca9b83f707fa12f2015c02b07f648440448078806f00dc04a407f8a4a15e41c281f280fb0fd4180407581fe01ce018803709f5003e215800e80cf10dc00740658866003a02fc429001d0176218800e80b714d400740598956003a029c439001d) (q (ReplayFast.packedGroup 5 0x3400380ad0015003693c877923ee1e043f187c510820b7c9d293ad098e0f7c3c281590622028405f80b10d96003400785711c9a371405a8afa801f02842568010801b02847588bb5026211e2005c2ef001334cc6cc81e115dd001e96082ef1b21000e03680018026000c070800d0002002400f800b2ab63c2a000c001002e002c27c8009000d000602a800f0016000c004801709f6005442280b900f6000c00980b1014a034c05c86710016005c27c8001016e0db403e81f901e5005600a8013000602c433880a5005a028c00084c1016e2c0200ac00b002e13ec016800f01da1304aaf400f8012003caa38032801f000c004808f005e0084001800906e10036078800b0012005c27c80c128dd002e00180130175000e024801b00a900060278059001600042d380648003000400180130166037a001c00100160244004800302b200640079417001a1bea007c001005a01ba001c001001602440018029282d003600b8013089e112ca3980b08003004c01180010016169c0068091001200dc3fd8015282d0036000803700160024067804d0ae6169c3fd9144800302ac00b800b0b4e024400484f90cea19f401882670ff60034067804d0ae640348e6800f00024762006c001282d002e00680d10ad60074005801e803b0034068856b00260074015400380b2000a006c025001a00ae0788054801b00ac006856b001500ae00f800d8012003404c800518fe00ac01e80f48057364404c8d9b1c5251ea012c009001a00b4012802b003e34ba015c0170026007600480c109f219bc26a801d016100960488049002e004c058866f09f613e4062802b2265003600680250053110c00b8013016219bc21e84f8804b003400a8013004702c404f8054802b00240558017002a13e433a867d00010056004955a8017039400980092ab613ac005400d801a0054078856b0026037c2e04015801a03c4064808e801b1ff400f809105fa003400a8dcb0afe44c200ac01f012601cc0bf80ff0029007e0099500801b00243fd857105fa372c34a86e1103e1dec03a800c8027004c01680a31a890056a0b801480270164009804304a6002400286cb015e015438e80dd0db6011439b846a8027016402a80dd0026008c004804f00321b0c05680a70ec20094175801f06ee01c200fc0af015a0024019801f23be47640299008804b03bc36586c3015e02b405380090f6a145439b84f900e200c404080288047004c027805501ba002402c801901de001436686cb015e02b4137802307fa4fd401b806b0e3a034c06189e70f6a1bec2ee941d01a2033c0128573201a019c8ec40c38a2a030c00f80db2385) (ReplayFast.packedGroup 4 0x440ac8157000e042404b801300820ea43cf87a5007247dc3f1938900ae15c42bb80090016366c0448adc80270004008815902ae001c0848097017a005c71487832655004600081590196001e00387fc8017000404b8bf500fe355a003c00b000e013c04d400b800e0044009800b000e013c559400b815a005400580070032007401d804f17cd007602788671765006600c8007009e02b443b8bed0ada07840348bb88033001c0278017800201da00ac0bf0022001c009c04f182900460038001009e004429880768023000402780110f4202a403b40118002013c03b800d8152039a005c001000e003405f800b009e2ff460c853101d100360008007001a013c5fe400d8016001c0068011009e2fbc0568877156e00ec5e04011800e0042006c00d0023013c603400d8a3e02a43f387a12582372a005c007009e020a004c035018e1b2c007400780020024003809705be4e941ef80d7016a0272004c001000e025c28f805b0a62026405f808d012a12a40424007a4f21dec3d08fc7000e002c28f85311b9602b405f8008801749e43bd87a11f8e00046bf4007a4f21dec3d0877923ee0bbc0008007001649e43bd87a10f021f8c6ae80bf258235aa005c00124f21de43c281391d62115c53a4007a4f21e043e2877b0f421f8c3bc91f71136))) (q (ReplayFast.packedGroup 3 0x25c084804f00b21de43c091f70f8a433444d93ad108215c404c84c7001d00460038dd680130124004805b0022001c02c89ea80230124004805b0017001c02780590116036401c40098002001c6bb8001012e001c0278e0f17e9001e023800380b2001c4a480030012001c05680788013001c4a480030012001c00280011386277c4d9812900ca4e5c84583210952012a004c00700c1000e00380050012013c0018157021a27ac04592fd12dd00264988007800a013c000800702b206f4000800702ae042404b80110012002c05f803907521e8c3c3805d0002042404b80e309d2366a005c0010082017c02840098002) (q (ReplayFast.packedGroup 2 0x4f5c00840098002018c00d80028003000c000800b0021000600680090002001c6934009800e0034008862f0012055c06a8007009e02a44078bea801b0004003802702ae00443178009000e02bc007804f01521e8440f800d28f63e149958bb901d60332007c001000e013c04b8087021251440ce803f0002) (ReplayFast.packedGroup 0 0x140038003003600240008157151a013c02c8c1b13ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39000 : (runProg 6 (evenMask 217) (s39000,get4 s39000 0) p39000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s39000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z6870 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z4940 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,(R Z5475 u50 50),Z1758,Z1758⟩,⟨(R u99 Z2655 99),Z5984,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4276,(R Z7071 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5032 u53 53) u78 78) u117 117),Z1103,Z1103⟩,⟨(R Z1975 u118 118),Z5570,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6190,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z447,(R (R Z4636 u53 53) u117 117),(R Z7349 u108 108),Z447⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z5678,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3333,Z6406,Z3333,Z3333⟩⟩,⟨⟨Z602,(R Z4820 u50 50),(R Z7628 u108 108),Z602⟩,⟨Z1558,Z5382,Z1558,Z1558⟩,⟨Z2415,(R Z5788 u127 127),Z2415,Z2415⟩,⟨Z3569,Z6666,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,Z6892,(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R (R Z4960 u50 50) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5498 u50 50) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u84 Z2702 84),Z6026,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z308 7),Z4372,Z7142,(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5196 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5596,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3047 121),Z6244,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z482,(R Z4735 u78 78),(R (R Z7419 u16 16) u108 108),Z482⟩,⟨(R u92 Z1368 92),(R Z5321 u50 50),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2247,(R Z5707 u127 127),Z2247,Z2247⟩,⟨Z3384,Z6448,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4843 u50 50),Z7706,Z657⟩,⟨(R Z1605 u127 127),(R (R Z5407 u50 50) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2451 u127 127),(R Z5816 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3615,Z6704,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4060 u78 78),(R Z6940 u16 16),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z4980 u38 38) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1848 99),(R Z5520 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6086 u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4439,(R Z7196 u16 16),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5236 u22 22) u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2080 u120 120),(R (R Z5621 u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6304 u16 16),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z518,(R Z4774 u22 22),(R (R Z7479 u16 16) u108 108),Z518⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5340,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2264,(R (R Z5737 u38 38) u127 127),Z2264,Z2264⟩,⟨Z3439,Z6510,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),Z4863,(R Z7792 u108 108),(R u71 Z739 71)⟩,⟨Z1656,(R Z5430 u127 127),Z1656,Z1656⟩,⟨(R Z2501 u108 108),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3708,(R Z6749 u16 16),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,(R Z4195 u22 22),(R Z7027 u108 108),Z159⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1899,Z5544,Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z6146,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z386,Z4556,(R Z7279 u108 108),Z386⟩,⟨(R u57 Z1242 57),(R (R Z5271 u22 22) u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5646 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6348 u16 16),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4797,Z7555,Z561⟩,⟨(R (R Z1472 u30 30) u61 61),Z5361,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R Z5762 u50 50),Z2346,Z2346⟩,⟨Z3501,(R Z6588 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z806 u78 78),Z4887,Z7848,(R Z806 u78 78)⟩,⟨Z1714,(R (R Z5450 u53 53) u117 117),Z1714,Z1714⟩,⟨Z2596,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2596,Z2596⟩,⟨Z3756,Z6823,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,Z6875,(R u1 Z10 1)⟩,⟨Z859,(R Z4945 u78 78),Z859,Z859⟩,⟨Z1762,Z5481,Z1762,Z1762⟩,⟨Z2661,Z5996,Z2661,Z2661⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4299 u53 53) u117 117),(R (R Z7078 u16 16) u108 108),(R Z268 u22 22)⟩,⟨Z1110,(R Z5040 u78 78),Z1110,Z1110⟩,⟨(R u7 Z1986 7),(R (R Z5576 u50 50) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6202,Z3018,Z3018⟩⟩,⟨⟨Z456,(R Z4651 u50 50),Z7367,Z456⟩,⟨(R u92 Z1317 92),(R Z5305 u22 22),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2212,(R Z5687 u50 50),Z2212,Z2212⟩,⟨Z3341,Z6418,Z3341,Z3341⟩⟩,⟨⟨Z609,(R Z4827 u38 38),(R Z7656 u108 108),Z609⟩,⟨Z1563,(R Z5391 u50 50),Z1563,Z1563⟩,⟨Z2424,(R Z5795 u127 127),Z2424,Z2424⟩,⟨Z3579,(R Z6676 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u78 78),(R Z6897 u108 108),(R u65 Z33 65)⟩,⟨Z909,(R Z4966 u78 78),Z909,Z909⟩,⟨Z1830,(R (R (R Z5505 u53 53) u117 117) u127 127),Z1830,Z1830⟩,⟨(R u84 Z2712 84),Z6036,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4392,(R Z7159 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2036 56),(R (R Z5602 u38 38) u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3060 121),Z6262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4739 u78 78),(R (R Z7440 u16 16) u108 108),(R Z489 u78 78)⟩,⟨(R u92 Z1373 92),(R Z5326 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2251,(R (R (R Z5713 u38 38) u53 53) u117 117),Z2251,Z2251⟩,⟨Z3390,Z6462,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4849 u38 38),Z7722,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5417 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,Z5821,Z2459,Z2459⟩,⟨Z3620,Z6712,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4076 u78 78),Z6965,(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4985 u50 50) u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1856,(R Z5526 u50 50),Z1856,Z1856⟩,⟨(R u56 Z2885 56),Z6100,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4456 u53 53) u117 117),(R Z7211 u108 108),(R u7 Z341 7)⟩,⟨Z1182,(R Z5248 u22 22),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R (R Z5628 u53 53) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),(R Z6316 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z529,(R (R (R Z4780 u22 22) u53 53) u117 117),(R (R Z7485 u16 16) u108 108),Z529⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5345,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2310,(R (R (R Z5742 u38 38) u50 50) u127 127),Z2310,Z2310⟩,⟨Z3446,(R Z6518 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4869,Z7809,(R u71 Z746 71)⟩,⟨(R u1 Z1677 1),Z5435,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2506 u108 108),(R (R Z5848 u53 53) u117 117),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3716,Z6773,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4220 u22 22),Z7037,(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),(R Z5013 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1921 u117 117),(R Z5550 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6154 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R Z7287 u108 108),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5279 u22 22) u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5659 u38 38) u53 53) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6368,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z573,Z4801,(R Z7574 u108 108),Z573⟩,⟨Z1497,(R (R Z5367 u38 38) u50 50),Z1497,Z1497⟩,⟨(R u126 Z2382 126),(R Z5768 u50 50),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z6596,Z3519,Z3519⟩⟩,⟨⟨(R Z810 u78 78),(R Z4892 u50 50),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1741,(R Z5456 u38 38),Z1741,Z1741⟩,⟨Z2610,Z5960,Z2610,Z2610⟩,⟨Z3760,(R Z6835 u108 108),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z6883,(R u1 Z16 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4950 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1796 99),(R Z5487 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2674,Z6010,Z2674,Z2674⟩⟩,⟨⟨Z292,(R Z4312 u127 127),(R Z7103 u108 108),Z292⟩,⟨Z1123,(R (R Z5045 u50 50) u78 78),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R (R (R Z5583 u53 53) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z6218 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z461,(R (R (R Z4679 u50 50) u53 53) u117 117),(R Z7388 u108 108),Z461⟩,⟨Z1341,(R (R Z5312 u22 22) u127 127),Z1341,Z1341⟩,⟨(R u99 Z2232 99),(R Z5693 u50 50),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3355,Z6432,Z3355,Z3355⟩⟩,⟨⟨Z625,(R Z4832 u50 50),Z7675,Z625⟩,⟨Z1579,(R Z5396 u127 127),Z1579,Z1579⟩,⟨Z2428,(R Z5801 u127 127),Z2428,Z2428⟩,⟨Z3595,Z6686,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,Z6911,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4971 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,Z5511,Z1834,Z1834⟩,⟨(R u56 Z2831 56),Z6056,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4413,(R Z7168 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5216 u22 22) u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,Z5609,Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6284,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4745 u50 50) u78 78),(R Z7458 u16 16),Z493⟩,⟨Z1378,Z5330,Z1378,Z1378⟩,⟨Z2255,(R (R (R Z5721 u38 38) u53 53) u117 117),Z2255,Z2255⟩,⟨Z3424,(R Z6480 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),(R Z4854 u38 38),Z7732,(R u7 Z716 7)⟩,⟨(R u92 Z1637 92),Z5421,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5826 u50 50),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3654,(R Z6727 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4105 u53 53) u78 78) u117 117),(R Z6988 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),(R Z4992 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1870 u108 108),(R Z5532 u38 38),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z6112 u16 16),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4472 u38 38),Z7242,(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R (R Z5257 u22 22) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2112 121),Z5636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3206 126),(R Z6330 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z541 u67 67),Z4785,Z7506,(R Z541 u67 67)⟩,⟨(R u92 Z1439 92),Z5350,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z6528,Z3454,Z3454⟩⟩,⟨⟨Z754,(R Z4875 u127 127),Z7817,Z754⟩,⟨(R u65 Z1694 65),(R (R Z5439 u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z5855 u50 50),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,(R Z6788 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4239 u22 22) u53 53) u117 117),(R Z7049 u108 108),(R u84 Z187 84)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5017 u53 53) u78 78) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1957,(R Z5558 u127 127),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6164,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4607 u53 53) u117 117),(R Z7298 u16 16),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5286 u22 22) u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5666 u50 50),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,Z6384,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4809 u53 53) u117 117),Z7604,(R u92 Z578 92)⟩,⟨(R u126 Z1533 126),Z5373,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,(R Z5774 u50 50),Z2401,Z2401⟩,⟨Z3545,(R Z6614 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5465,Z1749,Z1749⟩,⟨Z2620,Z5968,Z2620,Z2620⟩,⟨Z3787,Z6855,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z6887,(R u65 Z21 65)⟩,⟨Z897,(R (R Z4955 u38 38) u78 78),Z897,Z897⟩,⟨(R u99 Z1808 99),(R Z5493 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2695,Z6018,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4355 u53 53) u117 117),Z7122,(R u7 Z302 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5052 u53 53) u78 78) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2013 71),Z5590,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z6230,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z470,(R (R Z4715 u53 53) u117 117),(R Z7406 u16 16),Z470⟩,⟨(R Z1363 u28 28),(R Z5316 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R (R Z5698 u53 53) u117 117),Z2243,Z2243⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩,⟨⟨(R Z647 u78 78),(R Z4838 u38 38),(R Z7684 u108 108),(R Z647 u78 78)⟩,⟨(R Z1601 u127 127),(R Z5402 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2440,(R (R Z5806 u50 50) u127 127),Z2440,Z2440⟩,⟨Z3610,(R Z6694 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4036 u53 53) u117 117),Z6926,(R u1 Z41 1)⟩,⟨Z943,(R (R (R Z4975 u53 53) u78 78) u117 117),Z943,Z943⟩,⟨Z1838,(R Z5515 u50 50),Z1838,Z1838⟩,⟨(R (R Z2874 u117 117) u120 120),Z6070,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4419 u127 127),Z7182,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5224 u22 22) u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5615,Z2071,Z2071⟩,⟨(R u92 Z3106 92),(R Z6294 u16 16),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z503,(R (R Z4750 u78 78) u127 127),(R Z7474 u16 16),Z503⟩,⟨(R u92 Z1424 92),Z5335,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2259,(R Z5730 u38 38),Z2259,Z2259⟩,⟨Z3430,Z6492,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4859,Z7784,(R u7 Z723 7)⟩,⟨(R u92 Z1644 92),(R Z5425 u50 50),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2489,(R (R Z5833 u53 53) u117 117),Z2489,Z2489⟩,⟨Z3670,Z6739,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4119 u78 78) u127 127),Z7022,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z4998 u53 53) u78 78) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5538 u38 38) u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2941 57),Z6126,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4527 u38 38),Z7262,(R u71 Z367 71)⟩,⟨(R u84 Z1225 84),(R (R Z5266 u22 22) u38 38),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2121 121),(R Z5641 u50 50),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3230,(R Z6338 u16 16),Z3230,Z3230⟩⟩,⟨⟨Z546,Z4792,Z7538,Z546⟩,⟨Z1461,Z5356,Z1461,Z1461⟩,⟨Z2336,(R (R Z5757 u53 53) u117 117),Z2336,Z2336⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩,⟨⟨Z802,Z4881,(R Z7843 u108 108),Z802⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5446,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2548 121),(R (R Z5862 u50 50) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,(R Z6802 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4260,(R Z7064 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5023 u50 50) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,Z5564,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z6176 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4623,Z7334,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5292 u22 22) u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),Z5672,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3323,Z6394,Z3323,Z3323⟩⟩,⟨⟨(R u92 Z586 92),(R Z4815 u38 38),Z7620,(R u92 Z586 92)⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨Z2407,(R (R Z5779 u53 53) u117 117),Z2407,Z2407⟩,⟨Z3563,Z6656,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R (R Z5469 u53 53) u117 117),Z1754,Z1754⟩,⟨(R u99 Z2645 99),Z5976,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3828,Z6860,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z6871,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4941 u38 38) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5476,Z1759,Z1759⟩,⟨(R u99 Z2656 99),Z5986,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4284,(R Z7073 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5034 u78 78),Z1104,Z1104⟩,⟨(R Z1976 u118 118),(R Z5571 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6192,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,(R Z4645 u127 127),Z7362,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5301 u22 22) u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5679 u127 127),Z2189,Z2189⟩,⟨Z3335,Z6408,Z3335,Z3335⟩⟩,⟨⟨Z603,(R (R Z4822 u53 53) u117 117),Z7632,Z603⟩,⟨Z1559,(R Z5384 u50 50),Z1559,Z1559⟩,⟨Z2417,(R Z5790 u50 50),Z2417,Z2417⟩,⟨Z3570,Z6668,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z6893,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4962 u53 53) u78 78) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5499 u53 53) u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2706,Z6028,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z315 7),Z4376,Z7146,(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5197 u22 22) u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5598 u38 38),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3048 121),Z6248,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z486,(R Z4736 u78 78),(R Z7428 u16 16),Z486⟩,⟨(R u92 Z1369 92),Z5322,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2248,(R Z5709 u38 38),Z2248,Z2248⟩,⟨Z3385,Z6452,Z3385,Z3385⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4845 u53 53) u117 117),Z7718,(R (R Z673 u16 16) u30 30)⟩,⟨Z1606,(R (R Z5408 u53 53) u117 117),Z1606,Z1606⟩,⟨(R Z2452 u127 127),(R Z5817 u50 50),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,Z6706,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4064 u78 78),(R Z6941 u16 16),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z4981 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1850 99),Z5522,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6092,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4440,(R (R Z7198 u16 16) u108 108),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5240 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),(R Z5624 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6306 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z519,(R Z4775 u22 22),(R Z7481 u16 16),Z519⟩,⟨(R u92 Z1430 92),(R Z5341 u38 38),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2266,(R (R Z5738 u38 38) u50 50),Z2266,Z2266⟩,⟨Z3441,Z6512,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4864 u53 53) u117 117),Z7794,(R u71 Z740 71)⟩,⟨Z1659,(R Z5432 u38 38),Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z5841 u50 50),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3710,Z6758,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4196 u22 22),(R Z7031 u108 108),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5010 u38 38) u78 78),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1902,(R Z5545 u50 50),Z1902,Z1902⟩,⟨(R u121 Z2950 121),Z6148,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z387,Z4560,Z7280,Z387⟩,⟨(R u57 Z1244 57),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2131,(R (R Z5648 u53 53) u117 117),Z2131,Z2131⟩,⟨(R (R Z3235 u61 61) u64 64),Z6356,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4798 u127 127),(R Z7561 u108 108),(R (R Z569 u16 16) u28 28)⟩,⟨Z1487,(R Z5362 u127 127),Z1487,Z1487⟩,⟨Z2347,(R (R Z5764 u53 53) u117 117),Z2347,Z2347⟩,⟨Z3503,Z6590,Z3503,Z3503⟩⟩,⟨⟨(R Z807 u78 78),(R Z4888 u127 127),(R Z7849 u108 108),(R Z807 u78 78)⟩,⟨(R Z1734 u38 38),Z5452,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2602,Z5954,Z2602,Z2602⟩,⟨Z3757,(R Z6825 u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,Z6876,(R u1 Z12 1)⟩,⟨Z864,(R (R Z4946 u50 50) u78 78),Z864,Z864⟩,⟨Z1764,(R Z5482 u50 50),Z1764,Z1764⟩,⟨Z2666,Z5998,Z2666,Z2666⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4300 u53 53) u117 117),(R Z7080 u16 16),(R Z269 u38 38)⟩,⟨Z1114,(R (R Z5041 u78 78) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R (R Z5577 u53 53) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6212,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z458,(R (R Z4659 u53 53) u117 117),Z7383,Z458⟩,⟨Z1322,(R (R Z5306 u22 22) u127 127),Z1322,Z1322⟩,⟨(R Z2213 u35 35),(R (R Z5689 u53 53) u117 117),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3351,Z6426,Z3351,Z3351⟩⟩,⟨⟨Z615,Z4828,Z7661,Z615⟩,⟨Z1566,Z5392,Z1566,Z1566⟩,⟨Z2425,(R Z5796 u50 50),Z2425,Z2425⟩,⟨Z3589,Z6680,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z3983 u22 22),Z6898,(R (R u65 Z34 65) u67 67)⟩,⟨Z915,(R Z4967 u78 78),Z915,Z915⟩,⟨Z1831,(R Z5508 u127 127),Z1831,Z1831⟩,⟨(R Z2713 u120 120),(R Z6042 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4400 u50 50),Z7161,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5207 u22 22) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3069 u127 127),Z6270,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z490,(R Z4741 u78 78),(R Z7455 u16 16),Z490⟩,⟨(R u92 Z1375 92),Z5327,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2252,(R Z5715 u38 38),Z2252,Z2252⟩,⟨Z3413,Z6470,Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4851 u38 38),(R Z7723 u108 108),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5418,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5822 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3632,Z6713,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4084 u78 78),(R Z6967 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z4987 u53 53) u78 78) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1857,(R (R Z5528 u53 53) u117 117),Z1857,Z1857⟩,⟨(R u56 Z2888 56),Z6102,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4464,Z7221,(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),(R (R Z5252 u22 22) u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2089 57),Z5630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z6318 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z535,(R Z4782 u22 22),(R Z7486 u16 16),Z535⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5346 u50 50),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,(R Z6520 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R Z4870 u50 50),Z7810,(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),Z5436,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2507,Z2507⟩,⟨Z3719,(R Z6775 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4224 u22 22),(R Z7038 u16 16),(R Z166 u20 20)⟩,⟨Z1023,(R Z5014 u78 78),Z1023,Z1023⟩,⟨(R Z1923 u117 117),Z5551,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),Z6158,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4587 u127 127),(R Z7288 u108 108),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z5280 u22 22),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5661 u38 38),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6370,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z574,Z4803,Z7582,Z574⟩,⟨Z1498,(R (R (R Z5369 u38 38) u53 53) u117 117),Z1498,Z1498⟩,⟨(R u126 Z2386 126),(R (R Z5770 u53 53) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6598,Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R Z4893 u50 50) u127 127),Z811,Z811⟩,⟨Z1743,(R (R Z5458 u38 38) u50 50),Z1743,Z1743⟩,⟨(R Z2611 u118 118),Z5962,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3762,Z6838,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,Z6884,(R u1 Z17 1)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z4951 u78 78) u127 127),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1797 99),(R Z5488 u50 50),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 Z2683 56),Z6012,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4320,Z7112,(R Z294 u78 78)⟩,⟨(R Z1124 u118 118),(R (R (R Z5046 u50 50) u78 78) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5586 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z6222,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z462,(R (R (R Z4680 u50 50) u53 53) u117 117),(R Z7392 u108 108),Z462⟩,⟨Z1355,Z5313,Z1355,Z1355⟩,⟨(R u99 Z2233 99),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3357,(R Z6434 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z641,(R (R Z4834 u53 53) u117 117),Z7676,Z641⟩,⟨Z1590,(R Z5397 u50 50),Z1590,Z1590⟩,⟨Z2432,(R Z5802 u50 50),Z2432,Z2432⟩,⟨Z3596,Z6688,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4004,(R Z6913 u108 108),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4972 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1835,Z5512,Z1835,Z1835⟩,⟨(R u56 Z2834 56),Z6058,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4415,(R Z7169 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z5610,Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6286,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z497,(R Z4746 u78 78),(R Z7459 u16 16),Z497⟩,⟨Z1384,Z5332,Z1384,Z1384⟩,⟨Z2256,(R (R Z5724 u38 38) u127 127),Z2256,Z2256⟩,⟨Z3425,Z6484,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4855 u38 38) u53 53) u117 117),(R Z7772 u108 108),(R u7 Z719 7)⟩,⟨(R u92 Z1638 92),Z5422,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2482,(R (R Z5827 u50 50) u127 127),Z2482,Z2482⟩,⟨Z3661,Z6732,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4107 u53 53) u78 78) u117 117),Z7003,(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4995 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1871,(R Z5534 u38 38),Z1871,Z1871⟩,⟨(R u56 Z2897 56),Z6114,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4499 u53 53) u117 117),(R Z7244 u108 108),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R (R Z5260 u22 22) u38 38),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2115 121),(R Z5637 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z6332 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z543 u67 67),Z4786,Z7521,(R Z543 u67 67)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5351 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2321 u61 61),(R (R Z5752 u38 38) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,Z6530,Z3456,Z3456⟩⟩,⟨⟨Z790,Z4876,(R Z7833 u108 108),Z790⟩,⟨(R u65 Z1695 65),Z5441,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R (R Z5856 u50 50) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R (R Z6789 u16 16) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7053 u16 16),(R Z189 u67 67)⟩,⟨(R Z1049 u53 53),(R Z5019 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1961,Z5559,Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6166,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4608 u53 53) u117 117),(R Z7301 u16 16),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2167,(R (R Z5668 u53 53) u117 117),Z2167,Z2167⟩,⟨Z3320,(R Z6386 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u92 Z580 92),(R Z4812 u127 127),Z7611,(R u92 Z580 92)⟩,⟨(R u126 Z1535 126),Z5374,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R (R (R Z5775 u50 50) u53 53) u117 117),Z2402,Z2402⟩,⟨Z3546,Z6622,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),(R Z4903 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,Z5466,Z1750,Z1750⟩,⟨(R Z2634 u35 35),(R Z5970 u16 16),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3789,Z6857,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z6888,(R u65 Z22 65)⟩,⟨(R u84 Z901 84),(R Z4956 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5494 u50 50),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u84 Z2696 84),Z6020,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4356 u53 53) u117 117),(R Z7124 u108 108),(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5591,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3033 57),Z6232,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,(R (R Z4716 u53 53) u117 117),(R (R Z7407 u16 16) u108 108),Z476⟩,⟨(R Z1364 u28 28),Z5317,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R Z5701 u127 127),Z2244,Z2244⟩,⟨Z3378,Z6442,Z3378,Z3378⟩⟩,⟨⟨(R Z649 u78 78),Z4839,Z7699,(R Z649 u78 78)⟩,⟨(R Z1602 u127 127),(R Z5403 u50 50),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2448 u127 127),(R (R Z5807 u53 53) u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3611,(R Z6698 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u127 127),(R Z6928 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R Z4977 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1843 u35 35),Z5516,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6080,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4420 u127 127),(R Z7184 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5227 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z5616 u127 127),Z2074,Z2074⟩,⟨(R u92 Z3115 92),(R Z6296 u16 16),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z514,(R Z4770 u22 22),(R (R Z7475 u16 16) u108 108),Z514⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5336 u53 53) u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2260,(R (R Z5731 u38 38) u127 127),Z2260,Z2260⟩,⟨Z3433,Z6498,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z725 7),Z4860,Z7785,(R u7 Z725 7)⟩,⟨Z1646,Z5426,Z1646,Z1646⟩,⟨Z2490,(R (R (R Z5834 u53 53) u117 117) u127 127),Z2490,Z2490⟩,⟨Z3691,Z6742,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4120 u78 78) u127 127),(R Z7023 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5001 u78 78) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5540 u38 38),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z2946 57),Z6128,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4532 u38 38) u50 50),Z7266,(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5267 u22 22) u38 38) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2123 121),(R (R Z5642 u50 50) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z6340 u16 16),Z3231,Z3231⟩⟩,⟨⟨Z548,(R Z4793 u50 50),Z7545,Z548⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5357 u50 50),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨Z3491,Z6580,Z3491,Z3491⟩⟩,⟨⟨Z803,(R Z4882 u127 127),(R Z7844 u108 108),Z803⟩,⟨(R u65 Z1703 65),Z5447,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R (R Z5864 u53 53) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,Z6805,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4263,(R Z7068 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5027 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1971 u118 118),(R Z5565 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z6182,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4624,Z7337,(R u65 Z431 65)⟩,⟨Z1282,(R (R (R Z5294 u22 22) u53 53) u117 117),Z1282,Z1282⟩,⟨(R Z2185 u108 108),Z5673,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3324,Z6398,Z3324,Z3324⟩⟩,⟨⟨(R u92 Z589 92),Z4816,Z7621,(R u92 Z589 92)⟩,⟨Z1554,(R (R Z5378 u53 53) u117 117),Z1554,Z1554⟩,⟨Z2409,(R Z5782 u127 127),Z2409,Z2409⟩,⟨Z3564,(R Z6658 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4937 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u99 Z2647 99),Z5978,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3829,Z6861,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,Z6873,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4942 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R (R Z5477 u53 53) u117 117),Z1760,Z1760⟩,⟨(R u99 Z2658 99),Z5988,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4288,(R Z7076 u16 16),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5035 u78 78) u127 127),Z1105,Z1105⟩,⟨Z1977,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6198,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,(R Z4647 u127 127),Z7364,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5302 u22 22) u50 50) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z5680,Z2196,Z2196⟩,⟨Z3337,Z6414,Z3337,Z3337⟩⟩,⟨⟨Z605,Z4824,Z7637,Z605⟩,⟨Z1560,(R (R Z5386 u53 53) u117 117),Z1560,Z1560⟩,⟨Z2418,(R (R Z5792 u53 53) u117 117),Z2418,Z2418⟩,⟨Z3572,Z6672,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z6895,(R u65 Z31 65)⟩,⟨Z907,(R Z4964 u78 78),Z907,Z907⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u84 Z2707 84),Z6030,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4380 u38 38),(R Z7148 u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5200 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R Z5600 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z6252,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4737 u78 78),(R (R Z7430 u16 16) u108 108),(R Z487 u78 78)⟩,⟨(R u92 Z1370 92),(R (R Z5323 u53 53) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2249,(R Z5710 u38 38),Z2249,Z2249⟩,⟨Z3386,Z6458,Z3386,Z3386⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4847,(R Z7719 u108 108),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5413 u53 53) u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2453 u127 127),Z5818,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3618,Z6708,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4068 u78 78),(R (R Z6942 u16 16) u108 108),(R u65 Z63 65)⟩,⟨(R Z969 u67 67),(R Z4983 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1851 99),Z5524,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6094,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4443,(R Z7200 u16 16),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2082 u120 120),Z5625,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6308 u16 16),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z523,(R Z4776 u22 22),(R (R Z7483 u16 16) u108 108),Z523⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5342,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2268,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z2268,Z2268⟩,⟨Z3443,Z6514,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4866,Z7796,(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u108 108),(R (R Z5842 u50 50) u127 127),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3713,(R Z6760 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R Z4200 u22 22),(R Z7032 u108 108),Z163⟩,⟨(R u84 Z1015 84),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1919,(R (R Z5547 u53 53) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2951 121),Z6150,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4564,Z7281,(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5275 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R (R (R Z5649 u53 53) u117 117) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z6358,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4799,(R Z7562 u108 108),(R (R Z571 u16 16) u28 28)⟩,⟨Z1495,(R Z5365 u38 38),Z1495,Z1495⟩,⟨(R u126 Z2377 126),Z5766,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩,⟨⟨(R Z808 u78 78),(R Z4889 u50 50),(R Z7850 u108 108),(R Z808 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5454 u38 38),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2607 u118 118),Z5956,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3758,Z6830,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z6878 u108 108),(R u1 Z13 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4947 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u99 Z1793 99),(R (R Z5484 u53 53) u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u56 Z2671 56),Z6006,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4305,(R Z7091 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1116,(R (R Z5042 u50 50) u78 78),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z5580 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6214,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,Z4668,(R Z7384 u108 108),Z459⟩,⟨(R u92 Z1328 92),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u99 Z2226 99),Z5691,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3352,Z6428,Z3352,Z3352⟩⟩,⟨⟨Z620,Z4830,Z7673,Z620⟩,⟨Z1574,(R (R Z5393 u53 53) u117 117),Z1574,Z1574⟩,⟨Z2426,(R (R Z5798 u53 53) u117 117),Z2426,Z2426⟩,⟨Z3591,Z6682,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,(R Z3984 u22 22),Z6899,Z35⟩,⟨Z917,(R (R Z4968 u38 38) u78 78),Z917,Z917⟩,⟨Z1832,Z5509,Z1832,Z1832⟩,⟨Z2825,(R Z6044 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4407 u53 53) u117 117),(R Z7163 u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5211 u22 22) u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2049 56),(R Z5606 u38 38),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3071,Z6272,Z3071,Z3071⟩⟩,⟨⟨(R Z491 u78 78),(R Z4743 u78 78),(R Z7456 u16 16),(R Z491 u78 78)⟩,⟨(R u92 Z1376 92),Z5328,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2253,(R (R Z5716 u38 38) u127 127),Z2253,Z2253⟩,⟨Z3417,Z6472,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4852 u38 38),(R Z7727 u108 108),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5419,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5823 u50 50),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3633,(R Z6716 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u78 78),Z6976,(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4989 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1860,Z5530,Z1860,Z1860⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6108,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4467 u127 127),Z7232,(R u71 Z361 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2095 57),(R Z5631 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R Z6320 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z538,(R (R Z4783 u22 22) u127 127),Z7495,Z538⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5347,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5746 u38 38) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,Z6524,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4872 u53 53) u117 117),(R Z7812 u108 108),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5437 u50 50),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2521 57),(R Z5852 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3722,(R Z6784 u16 16),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4228 u22 22),Z7044,(R u84 Z183 84)⟩,⟨(R Z1044 u22 22),(R (R Z5015 u50 50) u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1951,(R Z5553 u50 50),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z6160,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4595,(R Z7289 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z5663,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3317,Z6380,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z575 92),Z4806,Z7587,(R u92 Z575 92)⟩,⟨Z1499,(R Z5371 u38 38),Z1499,Z1499⟩,⟨(R u126 Z2388 126),Z5772,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6600,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4894 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1744,Z1744⟩,⟨(R Z2612 u118 118),Z5964,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3763,Z6850,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z6885,(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z4952 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1799 99),(R (R Z5490 u53 53) u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2690 u20 20) u50 50),(R Z6014 u108 108),(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R Z295 u78 78),Z4340,(R Z7114 u108 108),(R Z295 u78 78)⟩,⟨(R Z1125 u118 118),(R (R (R Z5047 u53 53) u78 78) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5587 u38 38),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3030 57),Z6224,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z464,(R (R Z4695 u53 53) u117 117),(R Z7394 u108 108),Z464⟩,⟨Z1358,Z5314,Z1358,Z1358⟩,⟨(R u99 Z2235 99),(R Z5696 u50 50),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3372,(R Z6436 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z644,Z4836,Z7677,Z644⟩,⟨Z1591,(R (R Z5399 u53 53) u117 117),Z1591,Z1591⟩,⟨Z2434,(R (R (R Z5803 u50 50) u53 53) u117 117),Z2434,Z2434⟩,⟨Z3608,(R Z6690 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,Z6920,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z4973 u50 50) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1836,Z5513,Z1836,Z1836⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6060,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4416,Z7172,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5220 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z5611 u50 50),Z2061,Z2061⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6288,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z499,(R (R (R Z4747 u53 53) u78 78) u117 117),(R Z7462 u16 16),Z499⟩,⟨Z1393,Z5333,Z1393,Z1393⟩,⟨Z2257,(R (R Z5726 u38 38) u50 50),Z2257,Z2257⟩,⟨Z3427,Z6486,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4857 u38 38),Z7782,(R u7 Z720 7)⟩,⟨(R u92 Z1639 92),Z5423,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2484,(R (R Z5828 u53 53) u117 117),Z2484,Z2484⟩,⟨Z3663,(R Z6733 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4108 u53 53) u78 78) u117 117),(R Z7005 u108 108),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4996 u50 50) u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1882,(R Z5535 u38 38),Z1882,Z1882⟩,⟨(R (R u56 Z2903 56) u64 64),Z6118,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4500 u53 53) u117 117),Z7259,(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2117 121),(R Z5638 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6334 u16 16) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z544 u67 67),Z4789,Z7533,(R Z544 u67 67)⟩,⟨(R u92 Z1443 92),Z5353,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2332,Z5754,Z2332,Z2332⟩,⟨Z3458,Z6532,Z3458,Z3458⟩⟩,⟨⟨Z791,(R Z4877 u50 50),(R Z7838 u108 108),Z791⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5442 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2542 121),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R Z6791 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,(R Z4248 u22 22),Z7059,Z194⟩,⟨Z1051,(R (R Z5020 u78 78) u127 127),Z1051,Z1051⟩,⟨Z1963,(R Z5560 u50 50),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6172,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4616,(R (R Z7303 u16 16) u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5290 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨Z3321,Z6390,Z3321,Z3321⟩⟩,⟨⟨Z583,Z4813,Z7618,Z583⟩,⟨(R u126 Z1541 126),Z5375,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,(R Z5777 u50 50),Z2403,Z2403⟩,⟨Z3547,Z6626,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4929 u22 22) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,(R Z5467 u50 50),Z1752,Z1752⟩,⟨(R u99 Z2642 99),(R Z5972 u16 16),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3799,Z6858,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z6889,(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z4958 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2700,Z6022,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z305 7),(R Z4367 u127 127),Z7139,(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5056 u78 78) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5592 u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R Z6234 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z480,(R (R (R Z4719 u53 53) u117 117) u127 127),(R Z7417 u16 16),Z480⟩,⟨(R Z1365 u28 28),Z5319,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,(R (R Z5703 u53 53) u117 117),Z2245,Z2245⟩,⟨Z3380,Z6444,Z3380,Z3380⟩⟩,⟨⟨(R Z650 u78 78),Z4840,(R Z7701 u108 108),(R Z650 u78 78)⟩,⟨(R Z1603 u127 127),(R (R (R Z5404 u50 50) u53 53) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2449,(R (R Z5812 u53 53) u117 117),Z2449,Z2449⟩,⟨Z3613,(R Z6700 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4055 u22 22) u78 78),(R Z6934 u16 16),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R (R Z4978 u78 78) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1845 99),(R (R Z5517 u53 53) u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6082,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4432,Z7185,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z5617,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6298 u16 16),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z515,(R Z4771 u22 22),(R Z7476 u16 16),Z515⟩,⟨(R u92 Z1427 92),Z5338,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2261,(R (R (R Z5734 u38 38) u53 53) u117 117),Z2261,Z2261⟩,⟨Z3434,Z6500,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),Z4861,(R Z7787 u108 108),(R u71 Z733 71)⟩,⟨(R u92 Z1649 92),(R (R Z5427 u53 53) u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2495,(R Z5837 u127 127),Z2495,Z2495⟩,⟨Z3696,Z6743,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4191 u22 22),Z7025,Z141⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5005 u38 38) u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1897 u53 53),(R (R Z5541 u38 38) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z6134,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z7268 u108 108),(R u71 Z369 71)⟩,⟨Z1235,(R Z5268 u22 22),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R (R Z5643 u53 53) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6342 u16 16),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4794,Z7552,Z550⟩,⟨(R (R Z1470 u30 30) u61 61),Z5358,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,(R Z5760 u127 127),Z2344,Z2344⟩,⟨Z3498,Z6584,Z3498,Z3498⟩⟩,⟨⟨Z804,(R Z4883 u50 50),(R Z7845 u108 108),Z804⟩,⟨(R u65 Z1704 65),(R Z5448 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R (R (R Z5865 u53 53) u117 117) u127 127),Z2589,Z2589⟩,⟨Z3753,Z6812,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4264,(R Z7069 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5029 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1973 u118 118),(R Z5566 u50 50),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z6184,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4628 u50 50),(R Z7339 u108 108),Z436⟩,⟨Z1288,(R Z5296 u22 22),Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z5674 u50 50),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3325,Z6400,Z3325,Z3325⟩⟩,⟨⟨(R Z594 u108 108),Z4818,Z7622,(R Z594 u108 108)⟩,⟨Z1556,Z5380,Z1556,Z1556⟩,⟨Z2412,(R (R Z5784 u53 53) u117 117),Z2412,Z2412⟩,⟨Z3566,(R Z6660 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z4938 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5472 u127 127),Z1756,Z1756⟩,⟨(R u99 Z2649 99),Z5980,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3830,Z6862,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z6874 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4944 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R Z5480 u127 127),Z1761,Z1761⟩,⟨(R u99 Z2659 99),Z5994,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z247,(R (R Z4297 u53 53) u117 117),(R Z7077 u16 16),Z247⟩,⟨Z1108,(R (R Z5036 u50 50) u78 78),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z5575 u50 50),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6200,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z454,(R Z4648 u127 127),(R Z7366 u108 108),Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5303 u22 22) u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u35 35),(R Z5686 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3339,Z6416,Z3339,Z3339⟩⟩,⟨⟨Z606,(R Z4825 u127 127),Z7654,Z606⟩,⟨Z1562,Z5390,Z1562,Z1562⟩,⟨Z2423,Z5794,Z2423,Z2423⟩,⟨Z3575,(R Z6674 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3922,Z6896,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4965 u78 78) u127 127),Z908,Z908⟩,⟨Z1829,(R (R Z5504 u53 53) u117 117),Z1829,Z1829⟩,⟨(R u84 Z2708 84),Z6032,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4391,Z7158,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5202 u22 22) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5601 u38 38),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6260,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4738 u78 78),(R Z7438 u16 16),(R Z488 u78 78)⟩,⟨(R u92 Z1372 92),Z5325,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2250,(R (R Z5711 u38 38) u50 50),Z2250,Z2250⟩,⟨Z3388,Z6460,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4848 u127 127),Z7720,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5414 u53 53) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z5819 u53 53) u117 117),Z2454,Z2454⟩,⟨Z3619,Z6710,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4072 u78 78),Z6953,(R u65 Z64 65)⟩,⟨(R u84 Z997 84),(R Z4984 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1854 99),Z5525,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u56 Z2884 56),Z6098,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4455 u53 53) u117 117),Z7209,(R u7 Z340 7)⟩,⟨Z1177,(R Z5245 u22 22),Z1177,Z1177⟩,⟨Z2083,(R Z5626 u50 50),Z2083,Z2083⟩,⟨(R u126 Z3199 126),(R Z6314 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z526,(R (R Z4778 u22 22) u50 50),(R (R Z7484 u16 16) u108 108),Z526⟩,⟨(R u92 Z1432 92),Z5344,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2295,(R (R Z5741 u38 38) u50 50),Z2295,Z2295⟩,⟨Z3445,Z6516,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R Z4867 u127 127),(R Z7808 u108 108),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),Z5434,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2505 u108 108),(R (R Z5843 u53 53) u117 117),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3715,Z6770,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4216 u22 22),(R Z7033 u108 108),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5012 u78 78),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R Z1920 u117 117),Z5549,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6152,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4575 u53 53) u117 117),(R Z7283 u108 108),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5276 u22 22) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5652 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3303 126),Z6360,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4800,Z7572,(R (R Z572 u16 16) u28 28)⟩,⟨Z1496,(R Z5366 u38 38),Z1496,Z1496⟩,⟨(R u126 Z2380 126),(R Z5767 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z6594,Z3517,Z3517⟩⟩,⟨⟨Z809,(R (R (R Z4890 u50 50) u53 53) u117 117),(R Z7851 u108 108),Z809⟩,⟨Z1740,(R Z5455 u38 38),Z1740,Z1740⟩,⟨(R Z2608 u118 118),Z5958,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3759,Z6833,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z6879 u108 108),(R u1 Z15 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z4948 u53 53) u78 78) u117 117),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1794 99),Z5486,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u56 Z2672 56),Z6008,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z289,(R Z4311 u127 127),Z7101,Z289⟩,⟨Z1119,(R (R (R (R Z5043 u50 50) u53 53) u78 78) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R (R Z5582 u53 53) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R Z4671 u127 127),Z7386,Z460⟩,⟨Z1339,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z1339,Z1339⟩,⟨(R u99 Z2230 99),(R Z5692 u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3353,Z6430,Z3353,Z3353⟩⟩,⟨⟨Z621,Z4831,(R Z7674 u108 108),Z621⟩,⟨Z1578,Z5395,Z1578,Z1578⟩,⟨Z2427,Z5800,Z2427,Z2427⟩,⟨Z3593,Z6684,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3988,Z6900,(R u1 Z36 1)⟩,⟨Z935,(R Z4969 u78 78),Z935,Z935⟩,⟨Z1833,(R Z5510 u38 38),Z1833,Z1833⟩,⟨(R u56 Z2830 56),Z6052,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4408 u53 53) u117 117),(R Z7167 u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5214 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u38 38),(R (R Z5607 u38 38) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6276,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4744 u78 78),(R (R Z7457 u16 16) u108 108),(R Z492 u78 78)⟩,⟨(R u92 Z1377 92),(R Z5329 u38 38),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2254,(R Z5718 u38 38),Z2254,Z2254⟩,⟨Z3422,Z6476,Z3422,Z3422⟩⟩,⟨⟨Z705,(R (R Z4853 u38 38) u50 50),(R Z7729 u108 108),Z705⟩,⟨(R u92 Z1633 92),(R Z5420 u38 38),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z5824 u50 50) u53 53) u117 117),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3635,Z6725,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u78 78),Z6986,(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R (R Z4990 u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1863,(R Z5531 u127 127),Z1863,Z1863⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z6110 u16 16),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4468 u127 127),(R Z7234 u108 108),(R u71 Z362 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5256 u22 22),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u57 Z2100 57),(R Z5632 u50 50),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3205 126),(R Z6328 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z540 u67 67),Z4784,Z7500,(R Z540 u67 67)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5348 u53 53) u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,Z6526,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),Z4874,(R Z7813 u108 108),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5438,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3725,(R Z6787 u16 16),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4232 u22 22) u50 50),Z7047,(R u84 Z186 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5016 u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1954,(R (R Z5555 u53 53) u117 117),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6162,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4596,(R Z7295 u16 16),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z5284 u22 22) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5665,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨Z577,(R Z4807 u50 50),Z7599,Z577⟩,⟨(R u126 Z1530 126),(R (R Z5372 u38 38) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2391 126),(R Z5773 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6610,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4899 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R (R Z5463 u38 38) u127 127),Z1746,Z1746⟩,⟨Z2613,Z5966,Z2613,Z2613⟩,⟨Z3764,(R Z6852 u108 108),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z6886 u16 16),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R Z4953 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1805 99),Z5492,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2694,(R Z6016 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z296,Z4343,Z7119,Z296⟩,⟨(R Z1126 u118 118),(R (R Z5050 u78 78) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2012 71),Z5588,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z6226,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z469,(R (R Z4696 u53 53) u117 117),(R Z7405 u16 16),Z469⟩,⟨Z1361,Z5315,Z1361,Z1361⟩,⟨(R Z2238 u108 108),(R (R Z5697 u50 50) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,Z6438,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u78 78),(R Z4837 u127 127),(R Z7682 u108 108),(R Z646 u78 78)⟩,⟨Z1600,Z5401,Z1600,Z1600⟩,⟨Z2438,(R Z5805 u50 50),Z2438,Z2438⟩,⟨Z3609,(R Z6692 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4035 u53 53) u117 117),Z6923,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z4974 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5514,Z1837,Z1837⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6068,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4417 u127 127),Z7179,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5221 u22 22) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R (R Z5613 u53 53) u117 117),Z2067,Z2067⟩,⟨(R u92 Z3104 92),Z6292,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z500,(R Z4749 u78 78),(R (R Z7464 u16 16) u108 108),Z500⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5334 u50 50),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2258,(R (R (R Z5728 u38 38) u53 53) u117 117),Z2258,Z2258⟩,⟨Z3428,Z6488,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4858 u38 38) u127 127),(R Z7783 u108 108),(R u7 Z722 7)⟩,⟨Z1640,Z5424,Z1640,Z1640⟩,⟨Z2488,(R Z5831 u127 127),Z2488,Z2488⟩,⟨Z3665,Z6737,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4116 u78 78),Z7010,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4997 u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1893 u38 38),(R (R Z5536 u38 38) u50 50),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2940 57),Z6122,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4524 u38 38),(R Z7261 u108 108),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2119 121),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3228,(R (R Z6336 u16 16) u108 108),Z3228,Z3228⟩⟩,⟨⟨(R Z545 u67 67),Z4791,(R Z7535 u108 108),(R Z545 u67 67)⟩,⟨Z1447,Z5355,Z1447,Z1447⟩,⟨Z2334,(R Z5755 u50 50),Z2334,Z2334⟩,⟨Z3488,Z6570,Z3488,Z3488⟩⟩,⟨⟨Z794,(R (R Z4879 u53 53) u117 117),(R Z7839 u108 108),Z794⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5444,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2547 121),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,Z6800,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4256,Z7062,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5022 u78 78),Z1054,Z1054⟩,⟨Z1965,(R (R Z5562 u53 53) u117 117),Z1965,Z1965⟩,⟨(R u121 Z2960 121),(R Z6174 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4619 u127 127),Z7326,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5291 u22 22) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5671 u127 127),Z2180,Z2180⟩,⟨Z3322,Z6392,Z3322,Z3322⟩⟩,⟨⟨(R u92 Z584 92),Z4814,(R Z7619 u108 108),(R u92 Z584 92)⟩,⟨(R u126 Z1544 126),(R Z5376 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,(R (R Z5778 u50 50) u127 127),Z2404,Z2404⟩,⟨Z3550,Z6628,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨Z2643,Z5974,Z2643,Z2643⟩,⟨Z3823,(R Z6859 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,Z6890,(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R Z4959 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5497 u50 50),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u84 Z2701 84),Z6024,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4368 u127 127),(R Z7141 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5194 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R (R Z5594 u53 53) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z6236 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,(R (R (R Z4720 u53 53) u117 117) u127 127),(R Z7418 u16 16),Z481⟩,⟨Z1367,Z5320,Z1367,Z1367⟩,⟨Z2246,(R (R (R Z5704 u53 53) u117 117) u127 127),Z2246,Z2246⟩,⟨Z3382,Z6446,Z3382,Z3382⟩⟩,⟨⟨Z651,Z4842,Z7704,Z651⟩,⟨(R Z1604 u127 127),(R Z5406 u50 50),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2450 u127 127),(R (R (R Z5813 u53 53) u117 117) u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3614,Z6702,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4056 u22 22) u78 78),(R Z6937 u16 16),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R Z4979 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1847 99),Z5519,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6084,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4436,(R Z7193 u16 16),Z334⟩,⟨(R u71 Z1171 71),(R (R Z5234 u22 22) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z5619 u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6300 u16 16),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z517,(R Z4772 u22 22),(R Z7477 u16 16),Z517⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5339 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2262,(R Z5736 u38 38),Z2262,Z2262⟩,⟨Z3437,Z6502,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),(R Z4862 u50 50),(R Z7791 u108 108),(R u71 Z736 71)⟩,⟨Z1652,Z5429,Z1652,Z1652⟩,⟨Z2500,(R Z5838 u50 50),Z2500,Z2500⟩,⟨Z3707,(R Z6744 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z156,(R Z4192 u22 22),Z7026,Z156⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5007 u38 38) u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1898,Z5543,Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6138,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4540 u38 38) u53 53) u117 117),Z7278,(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5269 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5645,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6344 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4795 u53 53) u117 117),(R Z7553 u108 108),Z555⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5359 u53 53) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,Z5761,Z2345,Z2345⟩,⟨Z3500,(R Z6586 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4885 u53 53) u117 117),Z7846,(R Z805 u78 78)⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨Z2590,(R Z5868 u127 127),Z2590,Z2590⟩,⟨Z3754,Z6817,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4268,(R Z7070 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5030 u50 50) u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u118 118),(R (R Z5568 u53 53) u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,(R (R Z4635 u53 53) u117 117),Z7347,Z440⟩,⟨Z1296,(R (R Z5298 u22 22) u50 50),Z1296,Z1296⟩,⟨Z2187,(R (R Z5676 u53 53) u117 117),Z2187,Z2187⟩,⟨Z3326,Z6404,Z3326,Z3326⟩⟩,⟨⟨Z599,Z4819,(R Z7627 u108 108),Z599⟩,⟨Z1557,(R Z5381 u127 127),Z1557,Z1557⟩,⟨Z2413,(R (R (R Z5785 u53 53) u117 117) u127 127),Z2413,Z2413⟩,⟨Z3568,Z6664,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R Z4939 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5473,Z1757,Z1757⟩,⟨(R u99 Z2651 99),Z5982,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3833,Z6869,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39000 ok39000)
