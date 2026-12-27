import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s21950 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646433427520) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 882809985133166600) (lf 846771849111306380) (lf 846771849111306380)) (lf 52232909938767) (lf 3391829)) (node (node (lf 10537279629) (lf 134701180551176) (lf 10537279629) (lf 10537279629)) (node (lf 1564735) (lf 8191291194421656813580) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 11543830572)) (node (node (lf 1269787) (lf 1103503965503078436) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 891803990382395414) (lf 57729796874249) (lf 57729796874249)) (lf 206716307161192) (lf 85769960554524)) (node (node (lf 11476983971) (lf 91262015406088) (lf 11476983971) (lf 11476983971)) (node (lf 14027448521) (lf 7305658340891777351716) (lf 14027448521) (lf 14027448521)) (lf 3195163) (lf 15033172020))) (node (node (node (lf 1204359) (lf 981901275053113428) (lf 1204359) (lf 1204359)) (node (lf 11745452199) (lf 1044949469739221000) (lf 11745452199) (lf 11745452199)) (lf 193520556818512) (lf 3440993)) (node (node (lf 1302673) (lf 1103478675124649996) (lf 1302673) (lf 1302673)) (node (lf 1144019321196232862) (lf 114354578259988) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15973564586) (lf 1008908580172857402)) (node (node (lf 8043618172539944263818) (lf 1103503965905731626) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1486237360290619402) (lf 1044943972181000214) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 141304358756543) (lf 94562295398444)) (node (node (lf 30239724199971) (lf 107756703105032) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698569923) (lf 7674755353052736733222) (lf 14698569923) (lf 14698569923)) (lf 3309863) (lf 14227767350))) (node (node (node (lf 2483134469) (lf 819286) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 999876089398591500) (lf 3959873587) (lf 3959873587)) (lf 7047258211) (lf 3391859)) (node (node (lf 3288473613) (lf 16441933846) (lf 3288473613) (lf 3288473613)) (node (lf 55531042054213) (lf 936853181466918932) (lf 55531042054213) (lf 55531042054213)) (lf 974947) (lf 1035951068658057312)) (node (node (lf 1302559) (lf 1103503967650562116) (lf 1302559) (lf 1302559)) (node (lf 120960239354052) (lf 8560226083593100328986) (lf 120960239354052) (lf 120960239354052)) (lf 3293443) (lf 954857687056285740)) (node (node (lf 1450149) (lf 107756703186952) (lf 1450149) (lf 1450149)) (node (lf 15101239497) (lf 7305793463174249873470) (lf 15101239497) (lf 15101239497)) (lf 3359031) (lf 102262634971194))) (node (node (node (lf 9740205138888510980100) (lf 1144037459110953056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1531963) (lf 936825693675978764) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 3383707)) (node (node (lf 1812127763) (lf 134701314785312) (lf 1812127763) (lf 1812127763)) (node (lf 127007486173379) (lf 84664543035414) (lf 127007486173379) (lf 127007486173379)) (lf 1728691) (lf 774704905868115996)) (node (node (lf 53330676293663) (lf 76967290437640) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027448519) (lf 891809487940616224) (lf 14027448519) (lf 14027448519)) (lf 3162383) (lf 442420)) (node (node (lf 26941055131661) (lf 936839987327189000) (lf 26941055131661) (lf 26941055131661)) (lf 990912328639266970) (lf 3162439) (lf 1144016568390189114)))) (node (node (node (node (lf 155659) (lf 981894676641169480) (lf 155659) (lf 155659)) (node (lf 3288719399) (lf 1044939574134423560) (lf 3288719399) (lf 3288719399)) (lf 123710025195679) (lf 3359063)) (node (node (lf 11610988677) (lf 134702925594632) (lf 11610988677) (lf 11610988677)) (node (lf 35738356211743) (lf 2147663892) (lf 35738356211743) (lf 35738356211743)) (lf 66527500755017) (lf 119855827861556)) (node (node (lf 85231410240267290920763402) (lf 1103486373450989606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13490512069) (lf 891809487940616214) (lf 13490512069) (lf 13490512069)) (lf 2105565) (lf 85768618557468)) (node (node (lf 1351717) (lf 107756703088648) (lf 1351717) (lf 1351717)) (node (lf 15101206673) (lf 8191246171619522560036) (lf 15101206673) (lf 15101206673)) (lf 3391773) (lf 15435874356))) (node (node (node (lf 1335435) (lf 116556286427220) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 76967290503180) (lf 16040452263) (lf 16040452263)) (lf 15101321425) (lf 3178857)) (node (node (lf 1433739) (lf 1103503963892465676) (lf 1433739) (lf 1433739)) (node (lf 1441187619047604256) (lf 792723697592205332) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1957999) (lf 6711410695)) (node (node (lf 18143888236565) (lf 1103490772168654896) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663171) (lf 738675003700281370) (lf 1663171) (lf 1663171)) (lf 1153061708850118878) (lf 94566053494828)) (node (node (lf 10847144907794593103878) (lf 122052099096584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 186922681647172) (lf 7453376411968333201450) (lf 186922681647172) (lf 186922681647172)) (lf 3244331) (lf 8053768246))) (node (node (node (lf 11074117765) (lf 983126) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 747674506507763724) (lf 29140480991253) (lf 29140480991253)) (lf 7047258181) (lf 3252619)) (node (node (lf 5435957257) (lf 134703328296982) (lf 5435957257) (lf 5435957257)) (node (lf 14295801989) (lf 999906875724562452) (lf 14295801989) (lf 14295801989)) (lf 811059) (lf 819207)) (node (node (lf 6375612447) (lf 1103503967784779846) (lf 6375612447) (lf 6375612447)) (node (lf 1695823) (lf 855774093314916384) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 119858310889516)) (node (node (lf 127555161342116) (lf 122052099178504) (lf 127555161342116) (lf 127555161342116)) (node (lf 15034122440) (lf 8560226103384309628990) (lf 15034122440) (lf 15034122440)) (lf 3359035) (lf 954865383637680186))) (node (node (node (lf 221195) (lf 15435874404) (lf 221195) (lf 221195)) (node (lf 1414162721943142426) (lf 7231871351402665394188) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407277777063) (lf 3539327)) (node (node (lf 115460667555987) (lf 134703462531104) (lf 115460667555987) (lf 115460667555987)) (node (lf 1035941177416278150) (lf 999883785980035094) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8523817079) (lf 837755296490635292)) (node (node (lf 10625612834976808796176) (lf 765688905285599240) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14966972619) (lf 891817184522125344) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 119852807749684)) (node (node (lf 26941055082509) (lf 882798990016725000) (lf 26941055082509) (lf 26941055082509)) (lf 14832853149) (lf 3293511) (lf 704576)))) (node (node (node (node (lf 548883) (lf 13422592072) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 999906875724562440) (lf 4228243499) (lf 4228243499)) (lf 1144037465621479630) (lf 3391835)) (node (node (lf 385041) (lf 134704133701640) (lf 385041) (lf 385041)) (node (lf 96114251527134608856825886) (lf 107756703105044) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1621361843598295112) (lf 1105972)) (node (node (lf 120407194837147) (lf 1103496269055787046) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638012103) (lf 999903577189629974) (lf 15638012103) (lf 15638012103)) (lf 1810621) (lf 85769960849436)) (node (node (lf 55528894341157) (lf 122052099080200) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 7305766428382346068006) (lf 6107603027) (lf 6107603027)) (lf 3244321) (lf 102261292744758))) (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (node (lf 1369121227842879504) (lf 747674506507747340) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 17248821457) (lf 3178861)) (node (node (lf 1695879) (lf 134701314785300) (lf 1695879) (lf 1695879)) (node (lf 4765294659) (lf 891803990382395412) (lf 4765294659) (lf 4765294659)) (lf 1648386740299874350) (lf 13422362635)) (node (node (lf 1279039888305635340) (lf 1103509463866605616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14832771275) (lf 7305658335394219212826) (lf 14832771275) (lf 14832771275)) (lf 17249067233) (lf 102266124582956)) (node (node (lf 15503581351) (lf 882790193923571720) (lf 15503581351) (lf 15503581351)) (node (lf 14832804037) (lf 7305766433879904206896) (lf 14832804037) (lf 14832804037)) (lf 3211569) (lf 819254))) (node (node (node (lf 73735) (lf 123159932829786) (lf 73735) (lf 73735)) (node (lf 30239992635415) (lf 909804095509020684) (lf 30239992635415) (lf 30239992635415)) (lf 13134550210374361710628) (lf 3449251)) (node (node (lf 11879456909) (lf 1103473178505953306) (lf 11879456909) (lf 11879456909)) (node (lf 56629748359235) (lf 1044943972181000212) (lf 56629748359235) (lf 56629748359235)) (lf 2007267) (lf 15436144742)) (node (node (lf 4228112407) (lf 1103503968053215306) (lf 4228112407) (lf 4228112407)) (node (lf 7449747535) (lf 792724797103849504) (lf 7449747535) (lf 7449747535)) (lf 3211529) (lf 1144008871808630828)) (node (node (lf 10994520702000933650442) (lf 909817289648668680) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1558297154224275530) (lf 8560226106682844512324) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162431) (lf 119859250413626))) (node (node (node (lf 1269899) (lf 15436021862) (lf 1269899) (lf 1269899)) (node (lf 855787295844221098) (lf 7305703363693911605260) (lf 855787295844221098) (lf 855787295844221098)) (lf 135805726941351) (lf 85770967089180)) (node (node (lf 10182836931262867980292) (lf 1103473179177041956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57729259987013) (lf 107756703186966) (lf 57729259987013) (lf 57729259987013)) (lf 8523800663) (lf 1144000075715231772)) (node (node (lf 1335331) (lf 909804095508938760) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 999906875724562464) (lf 16040845519) (lf 16040845519)) (lf 3227925) (lf 13422362676)) (node (node (lf 95119232770189) (lf 1044928579017981960) (lf 95119232770189) (lf 95119232770189)) (lf 1810645) (lf 3195211) (lf 15033172032)))) (node (node (node (node (lf 1138821) (lf 139651399532616) (lf 1138821) (lf 1138821)) (node (lf 11879702699) (lf 1044943972181000200) (lf 11879702699) (lf 11879702699)) (lf 1144037465621381278) (lf 3318163)) (node (node (lf 647215) (lf 134699569807372) (lf 647215) (lf 647215)) (node (lf 139650796044462) (lf 891797393312530452) (lf 139650796044462) (lf 139650796044462)) (lf 16040681643) (lf 123154362794038)) (node (node (lf 120409073901723) (lf 1103478677137915946) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638077641) (lf 1044942872669356054) (lf 15638077641) (lf 15638077641)) (lf 1720444884563640382) (lf 1144000075715772444)) (node (node (lf 11611185315) (lf 90162369576968) (lf 11611185315) (lf 11611185315)) (node (lf 5839151123) (lf 7453376409769309945894) (lf 5839151123) (lf 5839151123)) (lf 3162407) (lf 524342))) (node (node (node (lf 1409359877) (lf 119854821228630) (lf 1409359877) (lf 1409359877)) (node (lf 97318457409680) (lf 882782497342128140) (lf 97318457409680) (lf 97318457409680)) (lf 6913024067) (lf 3309935)) (node (node (lf 7600842271574581133446) (lf 134703462531092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624713411) (lf 909823886718533652) (lf 13624713411) (lf 13624713411)) (lf 16040911023) (lf 1106006)) (node (node (lf 120958896808090) (lf 1103509464806129726) (lf 120958896808090) (lf 120958896808090)) (node (lf 14832722061) (lf 7453376403172240179226) (lf 14832722061) (lf 14832722061)) (lf 3195139) (lf 94566053576748)) (node (node (lf 15637733541) (lf 90162369658888) (lf 15637733541) (lf 15637733541)) (node (lf 65427317907527) (lf 8191246178216592326704) (lf 65427317907527) (lf 65427317907527)) (lf 3391797) (lf 17046683702))) (node (node (node (lf 1368199) (lf 139652607492186) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578662) (lf 7305604284502109274124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029942616103) (lf 3187075)) (node (node (lf 1204243) (lf 1103490770692259866) (lf 1204243) (lf 1204243)) (node (lf 98530627489893313900199942) (lf 999913472794427412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023635) (lf 983051)) (node (node (lf 14966579355) (lf 1103512764549021776) (lf 14966579355) (lf 14966579355)) (node (lf 6375989319) (lf 1044926379994693664) (lf 6375989319) (lf 6375989319)) (lf 3326217) (lf 1144008871808794668)) (node (node (lf 12550758563) (lf 855775192826560520) (lf 12550758563) (lf 12550758563)) (node (lf 122610245001371) (lf 8560226107782356140102) (lf 122610245001371) (lf 122610245001371)) (lf 3408193) (lf 1144016568390025274))) (node (node (node (lf 80999653353768227677749252) (lf 16441835528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685107373) (lf 8560145011103226118156) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 10470088732)) (node (node (lf 10256632915856606773254) (lf 1103489671851704356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729259986953) (lf 127550328406038) (lf 57729259986953) (lf 57729259986953)) (lf 7986667575) (lf 837755300651417628)) (node (node (lf 3422871587) (lf 1476558856) (lf 3422871587) (lf 3422871587)) (node (lf 12396644407632502259728) (lf 999907975236206624) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927) (lf 6711590964)) (node (node (lf 103915460010125) (lf 909823886718533640) (lf 103915460010125) (lf 103915460010125)) (lf 53332690034775) (lf 3178833) (lf 139646433263680))))) (node (node (node (node (node (lf 155653) (lf 954873078876897352) (lf 155653) (lf 155653)) (node (lf 846773498580074636) (lf 891817184522125320) (lf 846773498580074636) (lf 846773498580074636)) (lf 69825364451415) (lf 3424597)) (node (node (lf 11611021453) (lf 134701314785288) (lf 11611021453) (lf 11611021453)) (node (lf 35738356244535) (lf 8560226075896518934540) (lf 35738356244535) (lf 35738356244535)) (lf 1908841) (lf 11543085067)) (node (node (lf 32437673631771) (lf 1103509463061299236) (lf 32437673631771) (lf 32437673631771)) (node (lf 12101532530700077023240) (lf 936839987327189014) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 25233924214) (lf 1144000075715313692)) (node (node (lf 12013887651) (lf 93461307097096) (lf 12013887651) (lf 12013887651)) (node (lf 15101206735) (lf 7674638258362913259556) (lf 15101206735) (lf 15101206735)) (lf 3244315) (lf 819252))) (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (node (lf 12819226795) (lf 1071971067906097160) (lf 12819226795) (lf 12819226795)) (lf 193520556818464) (lf 3490145)) (node (node (lf 1433745) (lf 1103486371706159116) (lf 1433745) (lf 1433745)) (node (lf 35738356162593) (lf 122052099178516) (lf 35738356162593) (lf 35738356162593)) (lf 15168258218) (lf 102261292744711)) (node (node (lf 8043618171440365453450) (lf 1103509463463952426) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 936859778536783894) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140204310388959) (lf 94563771793452)) (node (node (lf 56628540137507) (lf 108856348950536) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 8191291208715307974694) (lf 14698569875) (lf 14698569875)) (lf 3326247) (lf 116556286296118))) (node (node (node (lf 2483200005) (lf 8053882966) (lf 2483200005) (lf 2483200005)) (node (lf 3691405347) (lf 1044912086343385100) (lf 3691405347) (lf 3691405347)) (lf 57731139264549) (lf 3424627)) (node (node (lf 5435957261) (lf 134701180551190) (lf 5435957261) (lf 5435957261)) (node (lf 14295802051) (lf 1044939574134423572) (lf 14295802051) (lf 14295802051)) (lf 974931) (lf 15033491552)) (node (node (lf 2214846491) (lf 1103509465208782916) (lf 2214846491) (lf 2214846491)) (node (lf 120960239353996) (lf 747687700647411744) (lf 120960239353996) (lf 120960239353996)) (lf 3318163) (lf 94564711579692)) (node (node (lf 15637815461) (lf 108856349032456) (lf 15637815461) (lf 15637815461)) (node (lf 1843413) (lf 8560172060188781084734) (lf 1843413) (lf 1843413)) (lf 3408183) (lf 109963645616186))) (node (node (node (lf 1188989884648439812) (lf 15033368672) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 34638576050203) (lf 999876089398689804) (lf 34638576050203) (lf 34638576050203)) (lf 128108608643271) (lf 3408255)) (node (node (lf 5570224147) (lf 134701985955872) (lf 5570224147) (lf 5570224147)) (node (lf 927851487757353094) (lf 882790193923571734) (lf 927851487757353094) (lf 927851487757353094)) (lf 1108019663920054450) (lf 85766202359836)) (node (node (lf 35736342732817) (lf 693631310173929480) (lf 35736342732817) (lf 35736342732817)) (node (lf 14966989007) (lf 936845484885409824) (lf 14966989007) (lf 14966989007)) (lf 3211535) (lf 139646432886836)) (node (node (lf 3288703019) (lf 999890383049900040) (lf 3288703019) (lf 3288703019)) (lf 15101305051) (lf 3211591) (lf 13422362688)))) (node (node (node (node (lf 286731) (lf 119860189937736) (lf 286731) (lf 286731)) (node (lf 4228259887) (lf 891820483057057800) (lf 4228259887) (lf 4228259887)) (lf 140202833862815) (lf 3424599)) (node (node (lf 11611119757) (lf 134703328296968) (lf 11611119757) (lf 11611119757)) (node (lf 69823350956087) (lf 90162369576980) (lf 69823350956087) (lf 69823350956087)) (lf 66527500738633) (lf 123154362794036)) (node (node (lf 85232590831888008332066826) (lf 1103489671985922086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128106595147973) (lf 936845484885409814) (lf 128106595147973) (lf 128106595147973)) (lf 2105533) (lf 85769960734748)) (node (node (lf 29140078338083) (lf 108856348934152) (lf 29140078338083) (lf 29140078338083)) (node (lf 1008921229322158224) (lf 8560181053094384680996) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3522845) (lf 983092))) (node (node (node (lf 1597579) (lf 1144030862041186388) (lf 1597579) (lf 1597579)) (node (lf 16040583343) (lf 693631310173995020) (lf 16040583343) (lf 16040583343)) (lf 17248821471) (lf 3228009)) (node (node (lf 1695883) (lf 1103509461450686476) (lf 1695883) (lf 1695883)) (node (lf 1441187619047604256) (lf 891802890870751252) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 69826438291535) (lf 1105984)) (node (node (lf 18143888236557) (lf 1103492971191943216) (lf 18143888236557) (lf 18143888236557)) (node (lf 1794251) (lf 891797393312579610) (lf 1794251) (lf 1794251)) (lf 1153061708850118846) (lf 1144008871808253996)) (node (node (lf 10847144912193109417990) (lf 127550328324104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 186922681647124) (lf 7674737340853250474026) (lf 186922681647124) (lf 186922681647124)) (lf 3260715) (lf 14630469686))) (node (node (node (lf 13221601413) (lf 17046683734) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 792710503452557324) (lf 169328347856932) (lf 169328347856932)) (lf 7047258149) (lf 3375481)) (node (node (lf 3288604689) (lf 134703462531094) (lf 3288604689) (lf 3288604689)) (node (lf 954873085387358340) (lf 909835981346619412) (lf 954873085387358340) (lf 954873085387358340)) (lf 679987) (lf 1106020)) (node (node (lf 2080595991) (lf 1103509465343000646) (lf 2080595991) (lf 2080595991)) (node (lf 5436465227) (lf 891802890870751264) (lf 5436465227) (lf 5436465227)) (lf 3547567) (lf 123156845821996)) (node (node (lf 1400875) (lf 127550328406024) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 7674737355146901635140) (lf 1794139) (lf 1794139)) (lf 3391803) (lf 102261292974138))) (node (node (node (lf 352267) (lf 983140) (lf 352267) (lf 352267)) (node (lf 105016045559963) (lf 7305658327697637818380) (lf 105016045559963) (lf 105016045559963)) (lf 135805324288199) (lf 9060220939)) (node (node (lf 46732801122323) (lf 134704133701664) (lf 46732801122323) (lf 46732801122323)) (node (lf 1035941177349128326) (lf 91262015504406) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 85766202376220)) (node (node (lf 10625756950164884652048) (lf 792710503452475400) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16040714443) (lf 1044939574134423584) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 6711410740)) (node (node (lf 3288703013) (lf 891806189405683720) (lf 3288703013) (lf 3288703013)) (lf 15101305045) (lf 3342663) (lf 8053768256)))) (node (node (node (node (lf 548899) (lf 109959216660552) (lf 548899) (lf 548899)) (node (lf 7449468971) (lf 1044942872669356040) (lf 7449468971) (lf 7449468971)) (lf 1008928926708908190) (lf 3440987)) (node (node (lf 647185) (lf 134705073340424) (lf 647185) (lf 647185)) (node (lf 140200551866543) (lf 108856348950548) (lf 140200551866543) (lf 140200551866543)) (lf 15638257865) (lf 425995)) (node (node (lf 102814874558611) (lf 1103503965637296166) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027399365) (lf 891820483057057814) (lf 14027399365) (lf 14027399365)) (lf 140753864720572) (lf 126454307012636)) (node (node (lf 55528894275589) (lf 127550328307720) (lf 55528894275589) (lf 55528894275589)) (node (lf 5704933443) (lf 7305793449980110340134) (lf 5704933443) (lf 5704933443)) (lf 3277089) (lf 12482723894))) (node (node (node (lf 7158066364012550996100) (lf 1144030862041350228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369129474381430800) (lf 765688905285664780) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1153045214564942032) (lf 3162479)) (node (node (lf 1433759) (lf 134701985955860) (lf 1433759) (lf 1433759)) (node (lf 5033730115) (lf 936839987327189012) (lf 5033730115) (lf 5033730115)) (lf 13503584176538181550126) (lf 116554944118791)) (node (node (lf 103914386186381) (lf 1103512762401538096) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027415693) (lf 7305676349792728727578) (lf 14027415693) (lf 14027415693)) (lf 17249059040) (lf 837764096744439852)) (node (node (lf 1035923583015338118) (lf 891797393312530440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1098999269653364932) (lf 7674728336952530599984) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244337) (lf 139646433263670))) (node (node (node (lf 188423) (lf 14630551642) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 936825693675896844) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 3473785)) (node (node (lf 14026940557) (lf 1103478676064174106) (lf 14026940557) (lf 14026940557)) (node (lf 47834058006599) (lf 1071965570347876372) (lf 47834058006599) (lf 47834058006599)) (lf 2007251) (lf 15435874315)) (node (node (lf 6375596055) (lf 1103509465611436106) (lf 6375596055) (lf 6375596055)) (node (lf 5302214727) (lf 882796790993436704) (lf 5302214727) (lf 5302214727)) (lf 3227913) (lf 126455380754476)) (node (node (lf 11745468587) (lf 936838887815544840) (lf 11745468587) (lf 11745468587)) (node (lf 1558297154224275482) (lf 8560289157077627813956) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309887) (lf 123157785346106))) (node (node (node (lf 1400971) (lf 139653412798566) (lf 1400971) (lf 1400971)) (node (lf 855787295844221082) (lf 8191147079233580695564) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407143297191) (lf 954848891969896476)) (node (node (lf 10182981046450943836164) (lf 1103475378200330276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 40136939708425) (lf 108856349032470) (lf 40136939708425) (lf 40136939708425)) (lf 8523800631) (lf 837755296893321244)) (node (node (lf 2617548835) (lf 936825693675814920) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 1044942872669356064) (lf 1712209) (lf 1712209)) (lf 3277077) (lf 116554944118836)) (node (node (lf 103915460059277) (lf 855780690384781320) (lf 103915460059277) (lf 103915460059277)) (lf 14832803997) (lf 3244363) (lf 123153356161088)))) (node (node (node (node (lf 1335429) (lf 116554944135252) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1071965570347876360) (lf 11879702695) (lf 11879702695)) (lf 1144036915530023070) (lf 3342687)) (node (node (lf 81605370723245044590002182) (lf 1103472078054785036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 139650796044446) (lf 999883785980035092) (lf 139650796044446) (lf 139650796044446)) (lf 15235375275) (lf 126452897726518)) (node (node (lf 120409073868947) (lf 1103489672254357546) (lf 120409073868947) (lf 120409073868947)) (node (lf 1044949476249747652) (lf 909835981346619414) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1720444884563509310) (lf 11543150636)) (node (node (lf 11611185285) (lf 91262015422472) (lf 11611185285) (lf 11611185285)) (node (lf 14698586323) (lf 7674737338654227218470) (lf 14698586323) (lf 14698586323)) (lf 3211559) (lf 8053588022))) (node (node (node (lf 2483101701) (lf 123152013983830) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 891789696731086860) (lf 1466419) (lf 1466419)) (lf 1892579) (lf 3342703)) (node (node (lf 1187857) (lf 134705073340436) (lf 1187857) (lf 1187857)) (node (lf 13624729795) (lf 936845484885409812) (lf 13624729795) (lf 13624729795)) (lf 17114718415) (lf 9060679766)) (node (node (lf 990895282651873420) (lf 1103490773510832196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14027366541) (lf 7674737332057157451802) (lf 14027366541) (lf 14027366541)) (lf 3227907) (lf 1144008871808335916)) (node (node (lf 1450151) (lf 91262015504392) (lf 1450151) (lf 1450151)) (node (lf 52232641372183) (lf 7674755358550294872112) (lf 52232641372183) (lf 52232641372183)) (lf 3424565) (lf 139646433427510))) (node (node (node (lf 1630343) (lf 1035951066443448416) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 747674506507845644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273252903) (lf 3219847)) (node (node (lf 1543675923) (lf 1103503964831989786) (lf 1543675923) (lf 1543675923)) (node (lf 98531217785703672605851654) (lf 1044949469739221012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023603) (lf 1138808)) (node (node (lf 14966841503) (lf 1103509466953613406) (lf 14966841503) (lf 14966841503)) (node (lf 7449731143) (lf 891806189405683744) (lf 7449731143) (lf 7449731143)) (lf 3178765) (lf 102258474139700)) (node (node (lf 6862972516324592599178) (lf 882796790993436680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999920078253867210) (lf 8560289158177139441734) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440961) (lf 126456320278586))) (node (node (node (lf 9887580933094851559428) (lf 16441851912) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685107357) (lf 7674737324360576057356) (lf 12685107357) (lf 12685107357)) (lf 8781695141208057757862) (lf 85770967646236)) (node (node (lf 10256777031044682629126) (lf 1103490771363348516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 57729796874309) (lf 891802890870751254) (lf 57729796874309) (lf 57729796874309)) (lf 17114783975) (lf 9371783744745506291740)) (node (node (lf 6644097059) (lf 84664140333064) (lf 6644097059) (lf 6644097059)) (node (lf 1513254010252492816) (lf 1044943972181000224) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3277079) (lf 8053768244)) (node (node (lf 846773498580123812) (lf 936845484885409800) (lf 846773498580123812) (lf 846773498580123812)) (lf 69825498701915) (lf 3244369) (lf 15435874368))))) (node (node (node (node (node (lf 286725) (lf 116561655005256) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 909831583300042760) (lf 1433647) (lf 1433647)) (lf 105785658223678075989245982) (lf 3490133)) (node (node (lf 95118293049477) (lf 134701583253512) (lf 95118293049477) (lf 95118293049477)) (node (lf 69823350956091) (lf 8781587004781436207116) (lf 69823350956091) (lf 69823350956091)) (lf 66527500755045) (lf 11543863340)) (node (node (lf 50031738724379) (lf 1103512761596231716) (lf 50031738724379) (lf 50031738724379)) (node (lf 12101532530700077006856) (lf 891806189405683734) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 25233924200) (lf 109961632350236)) (node (node (lf 15235113123) (lf 96760244633608) (lf 15235113123) (lf 15235113123)) (node (lf 15101206729) (lf 7674728330355460833316) (lf 15101206729) (lf 15101206729)) (lf 3277083) (lf 8053882932))) (node (node (node (lf 1597575) (lf 1035944469373681748) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 1044957166320730120) (lf 16040452267) (lf 16040452267)) (lf 15101321437) (lf 3514795)) (node (node (lf 1695889) (lf 1103490769752735756) (lf 1695889) (lf 1695889)) (node (lf 175926223028272) (lf 127550328406036) (lf 175926223028272) (lf 175926223028272)) (lf 827437) (lf 12482723851)) (node (node (lf 8043618172539877081226) (lf 1103486374122078256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14698537163) (lf 999913472794427414) (lf 14698537163) (lf 14698537163)) (lf 140204310388927) (lf 94564711317548)) (node (node (lf 56628540203047) (lf 111055640641544) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 8560226090190170095654) (lf 1744981) (lf 1744981)) (lf 3162411) (lf 6711590966))) (node (node (node (lf 4630683653) (lf 139646433263702) (lf 4630683653) (lf 4630683653)) (node (lf 12550824099) (lf 1071933684510261260) (lf 12550824099) (lf 12550824099)) (lf 6778806341) (lf 3506547)) (node (node (lf 2214731785) (lf 134701314785302) (lf 2214731785) (lf 2214731785)) (node (lf 14295834821) (lf 891820483057057812) (lf 14295834821) (lf 14295834821)) (lf 974899) (lf 123154362990688)) (node (node (lf 2214846487) (lf 1103492972668338246) (lf 2214846487) (lf 2214846487)) (node (lf 120959836651660) (lf 765702099425329184) (lf 120959836651660) (lf 120959836651660)) (lf 3350935) (lf 11543429164)) (node (node (lf 1908901) (lf 111055640723464) (lf 1908901) (lf 1908901)) (node (lf 1745097) (lf 7453376422963449479230) (lf 1745097) (lf 1745097)) (lf 3424567) (lf 954865382295502906))) (node (node (node (lf 1188989885118226438) (lf 139653010145376) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1414164371814629418) (lf 1044912086343483404) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 135805726957799) (lf 3441023)) (node (node (lf 12013756563) (lf 134702925594656) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 891797393312530454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007253) (lf 85768618278940)) (node (node (lf 53330676293661) (lf 76967961526280) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040730831) (lf 999895880608120864) (lf 16040730831) (lf 16040730831)) (lf 3244303) (lf 102258876825652)) (node (node (lf 24741897609229) (lf 1044926379994693640) (lf 24741897609229) (lf 24741897609229)) (lf 14832853205) (lf 3227975) (lf 14227767360)))) (node (node (node (node (lf 548875) (lf 123158724870216) (lf 548875) (lf 548875)) (node (lf 7449485359) (lf 909834881834975240) (lf 7449485359) (lf 7449485359)) (lf 140202699612367) (lf 3490135)) (node (node (lf 6346382602072256233604) (lf 134703462531080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 69823216705591) (lf 91262015422484) (lf 69823216705591) (lf 69823216705591)) (lf 1621353597059760200) (lf 6711312391)) (node (node (lf 85232590957989897410068490) (lf 1103490771497566246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027399367) (lf 891817184522125334) (lf 14027399367) (lf 14027399367)) (lf 2007261) (lf 1008892086491807772)) (node (node (lf 55528894275619) (lf 111055640625160) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728595) (lf 8560226089090658467876) (lf 1728595) (lf 1728595)) (lf 3178785) (lf 17046683700))) (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 76967961591820) (lf 1450033) (lf 1450033)) (lf 141302345490641) (lf 3309929)) (node (node (lf 1302663) (lf 1103512759985618956) (lf 1302663) (lf 1302663)) (node (lf 175926222913568) (lf 936838887815544852) (lf 175926222913568) (lf 175926222913568)) (lf 69826438291503) (lf 13422362631)) (node (node (lf 15944730714125) (lf 1103496269726875696) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698504387) (lf 1044919782924877850) (lf 14698504387) (lf 14698504387)) (lf 1153061708849987774) (lf 837764092986343468)) (node (node (lf 88859811120685952352403462) (lf 84664543035400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531270608053633044) (lf 8560181056392919564330) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867) (lf 15033172022))) (node (node (node (lf 13221798021) (lf 139646433427542) (lf 13221798021) (lf 13221798021)) (node (lf 169328347856916) (lf 882782497342144524) (lf 169328347856916) (lf 169328347856916)) (lf 57731139018789) (lf 3408249)) (node (node (lf 5436088337) (lf 134705073340438) (lf 5436088337) (lf 5436088337)) (node (lf 1630279) (lf 936857579513495572) (lf 1630279) (lf 1630279)) (lf 1666396739890462770) (lf 819211)) (node (node (lf 4228112411) (lf 1103512763877933126) (lf 4228112411) (lf 4228112411)) (node (lf 5436465223) (lf 936838887815544864) (lf 5436465223) (lf 5436465223)) (lf 3383707) (lf 1008900882584829996)) (node (node (lf 90067113590792198824411146) (lf 792723697592205320) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232909905947) (lf 8191246189211708604484) (lf 52232909905947) (lf 52232909905947)) (lf 3440955) (lf 12482953274))) (node (node (node (lf 614411) (lf 17046683748) (lf 614411) (lf 614411)) (node (lf 103916399583387) (lf 7674593209172499939340) (lf 103916399583387) (lf 103916399583387)) (lf 128108608413863) (lf 123154362793995)) (node (node (lf 46732801187861) (lf 134705073340448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646665) (lf 96760244731926) (lf 1646665) (lf 1646665)) (lf 8121147479) (lf 85768618295324)) (node (node (lf 87046201075363972919820304) (lf 882782497342062600) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14966972615) (lf 891820483057057824) (lf 14966972615) (lf 14966972615)) (lf 3178773) (lf 524340)) (node (node (lf 97318390292645) (lf 909820588183601160) (lf 97318390292645) (lf 97318390292645)) (lf 1843421) (lf 3457353) (lf 119853479051328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126457259802696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 936857579513495560) (lf 4228243495) (lf 4228243495)) (lf 1144037465621479582) (lf 3490139)) (node (node (lf 385055) (lf 134705744510984) (lf 385055) (lf 385055)) (node (lf 140200551866527) (lf 114354578178068) (lf 140200551866527) (lf 140200551866527)) (lf 15638249672) (lf 1138740)) (node (node (lf 120407060603027) (lf 1103509463195516966) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107132035269) (lf 936856480001851414) (lf 128107132035269) (lf 128107132035269)) (lf 2089087) (lf 10469965852)) (node (node (lf 10773348923200854310916) (lf 84664140349448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6107619411) (lf 7674728331454972461094) (lf 6107619411) (lf 6107619411)) (lf 3195173) (lf 102262634922038))) (node (node (node (lf 1089541) (lf 119853479051350) (lf 1089541) (lf 1089541)) (node (lf 11879702701) (lf 792710503452540940) (lf 11879702701) (lf 11879702701)) (lf 1859683) (lf 3244399)) (node (node (lf 1695903) (lf 134702925594644) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 1044926379994693652) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 14228185172)) (node (node (lf 103364630364300) (lf 1103489673596534846) (lf 103364630364300) (lf 103364630364300)) (node (lf 14832722117) (lf 7305703371390492999706) (lf 14832722117) (lf 14832722117)) (lf 3162371) (lf 9371783753541599313964)) (node (node (lf 11879637157) (lf 909811792090447880) (lf 11879637157) (lf 11879637157)) (node (lf 52232641470535) (lf 8191237171017337569328) (lf 52232641470535) (lf 52232641470535)) (lf 3309873) (lf 15435874358))) (node (node (node (lf 319495) (lf 1144034160576069722) (lf 319495) (lf 319495)) (node (lf 65424633159703) (lf 999876089398607884) (lf 65424633159703) (lf 65424633159703)) (lf 57731273482279) (lf 3506553)) (node (node (lf 14027202705) (lf 1103486372645683226) (lf 14027202705) (lf 14027202705)) (node (lf 56630151028807) (lf 936859778536783892) (lf 56630151028807) (lf 56630151028807)) (lf 2007219) (lf 15436177510)) (node (node (lf 6375858207) (lf 1103512764146368586) (lf 6375858207) (lf 6375858207)) (node (lf 6375989323) (lf 891803990382395424) (lf 6375989323) (lf 6375989323)) (lf 3260681) (lf 11543707692)) (node (node (lf 12550774955) (lf 765703198936973320) (lf 12550774955) (lf 12550774955)) (node (lf 1558295504352788506) (lf 8191264204709729747014) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935) (lf 12483067962))) (node (node (node (lf 1663115) (lf 17046683768) (lf 1663115) (lf 1663115)) (node (lf 855787295844155546) (lf 7305766414088694906892) (lf 855787295844155546) (lf 855787295844155546)) (lf 135805189808295) (lf 85770967367708)) (node (node (lf 10182981059645083369476) (lf 1103478676735262756) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874311) (lf 114354578259990) (lf 57729796874311) (lf 57729796874311)) (lf 7986798679) (lf 837755299309240348)) (node (node (lf 2885984291) (lf 999876089398525960) (lf 2885984291) (lf 2885984291)) (node (lf 53331750412361) (lf 909835981346619424) (lf 53331750412361) (lf 53331750412361)) (lf 3162391) (lf 14227767348)) (node (node (lf 97318390243469) (lf 882802288551657480) (lf 97318390243469) (lf 97318390243469)) (lf 1810589) (lf 3260747) (lf 819264)))) (node (node (node (node (lf 1597573) (lf 116556286312532) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 936859778536783880) (lf 12819243183) (lf 12819243183)) (lf 1843297) (lf 3375457)) (node (node (lf 1187979) (lf 1103473177566429196) (lf 1187979) (lf 1187979)) (node (lf 1144019321196232862) (lf 1044919782924828692) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15973761226) (lf 1105974)) (node (node (lf 6862900449933387776138) (lf 1103490771766001706) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1663051) (lf 936857579513495574) (lf 1663051) (lf 1663051)) (lf 141304358887647) (lf 94566053478444)) (node (node (lf 94569074278532) (lf 93461307113480) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 8191246172719034187814) (lf 14295916739) (lf 14295916739)) (lf 3227943) (lf 13422362678))) (node (node (node (lf 4630585349) (lf 15033172054) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 909804095509004300) (lf 3691421747) (lf 3691421747)) (lf 1859779) (lf 3482023)) (node (node (lf 1140957193) (lf 134705744510996) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 1044931877552914452) (lf 1613893) (lf 1613893)) (lf 17114718383) (lf 1008926172358901850)) (node (node (lf 990895282651873420) (lf 1103492972534120516) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14832771213) (lf 8191246166121964421146) (lf 14832771213) (lf 14832771213)) (lf 3252619) (lf 109962706092076)) (node (node (lf 15637815463) (lf 96760244731912) (lf 15637815463) (lf 15637815463)) (node (lf 65426780905495) (lf 8191291214212866113584) (lf 65426780905495) (lf 65426780905495)) (lf 3506485) (lf 102261292793914))) (node (node (node (lf 1188959098322862084) (lf 15033204832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11437512780695877238806) (lf 792710503452639244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 61029808365607) (lf 3416479)) (node (node (lf 1812111379) (lf 1103509462390210586) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821735768226848774) (lf 1071971067906097172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1859795) (lf 774704901438930972)) (node (node (lf 122058542669978) (lf 1103512766159634536) (lf 122058542669978) (lf 122058542669978)) (node (lf 7449862223) (lf 1044928579017981984) (lf 7449862223) (lf 7449862223)) (lf 3195149) (lf 4295409716)) (node (node (lf 1417261) (lf 891803990382395400) (lf 1417261) (lf 1417261)) (node (lf 999920078253867162) (lf 8560226109981379395658) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881) (lf 12483231802))) (node (node (node (lf 9887652990688889487364) (lf 134700509380616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12684992669) (lf 8191246158425383026700) (lf 12684992669) (lf 12684992669)) (lf 9076843046387410583718) (lf 94567060389932)) (node (node (lf 10256777044239291965446) (lf 1103492970386636836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 44535120437257) (lf 936838887815544854) (lf 44535120437257) (lf 44535120437257)) (lf 17047675110) (lf 85768618377244)) (node (node (lf 11208532131) (lf 2147647496) (lf 11208532131) (lf 11208532131)) (node (lf 1513262256791076880) (lf 936859778536783904) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3293463) (lf 14630469684)) (node (node (lf 792728653582860428) (lf 1044931877552914440) (lf 792728653582860428) (lf 792728653582860428)) (lf 69825498701911) (lf 3342673) (lf 983104))))) (node (node (node (node (node (lf 548869) (lf 13422477384) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 936853181466918920) (lf 3288719403) (lf 3288719403)) (lf 140202833862875) (lf 3539285)) (node (node (lf 10537246853) (lf 134701985955848) (lf 10537246853) (lf 10537246853)) (node (lf 35738356211759) (lf 8560289126291302236172) (lf 35738356211759) (lf 35738356211759)) (lf 57731273498697) (lf 9060401204)) (node (node (lf 50031738740763) (lf 1103478676869480486) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912455614661) (lf 882802288551657494) (lf 114912455614661) (lf 114912455614661)) (lf 2105589) (lf 954848890963263516)) (node (node (lf 8338730055520019054755) (lf 104457765552136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399313) (lf 7674737337554715590692) (lf 14027399313) (lf 14027399313)) (lf 3326235) (lf 139646433263668))) (node (node (node (lf 1204363) (lf 14227898452) (lf 1204363) (lf 1204363)) (node (lf 12819226791) (lf 1071984262045827080) (lf 12819226791) (lf 12819226791)) (lf 123710025212113) (lf 3391845)) (node (node (lf 1302667) (lf 1103496267310956556) (lf 1302667) (lf 1302667)) (node (lf 175926223028256) (lf 747687700647411732) (lf 175926223028256) (lf 175926223028256)) (lf 24428445740) (lf 123154362794048)) (node (node (lf 1286173) (lf 1103489672657010736) (lf 1286173) (lf 1286173)) (node (lf 1695947) (lf 1044949469739221014) (lf 1695947) (lf 1695947)) (lf 140203773386943) (lf 11543167020)) (node (node (lf 10846928735012479320070) (lf 114354578178056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734814781461) (lf 7305703380186586021930) (lf 46734814781461) (lf 46734814781461)) (lf 3195179) (lf 704566))) (node (node (node (lf 4630814725) (lf 15435874390) (lf 4630814725) (lf 4630814725)) (node (lf 12550824083) (lf 76967961608204) (lf 12550824083) (lf 12550824083)) (lf 6778806309) (lf 3539315)) (node (node (lf 3288473609) (lf 134701985955862) (lf 3288473609) (lf 3288473609)) (node (lf 13490495621) (lf 936856480001851412) (lf 13490495621) (lf 13490495621)) (lf 811091) (lf 1144037459715145824)) (node (node (lf 4228128799) (lf 1103496271203270726) (lf 4228128799) (lf 4228128799)) (node (lf 120960239304844) (lf 792723697592205344) (lf 120960239304844) (lf 120960239304844)) (lf 3449251) (lf 94566053756972)) (node (node (lf 1908913) (lf 114354578259976) (lf 1908913) (lf 1908913)) (node (lf 1843401) (lf 7674737351848366751806) (lf 1843401) (lf 1843401)) (lf 3522871) (lf 116560715481146))) (node (node (node (lf 106507) (lf 1144037459111116896) (lf 106507) (lf 106507)) (node (lf 1414164371814629402) (lf 7674584201973245181964) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407277777095) (lf 3506559)) (node (node (lf 14161240211) (lf 134703328296992) (lf 14161240211) (lf 14161240211)) (node (lf 1035937878814244998) (lf 936833390257324054) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543) (lf 10469408796)) (node (node (lf 53330676293649) (lf 747674506507681800) (lf 53330676293649) (lf 53330676293649)) (node (lf 13893198023) (lf 1044931877552914464) (lf 13893198023) (lf 13893198023)) (lf 3260687) (lf 12482723892)) (node (node (lf 3020251173) (lf 1071947978161569800) (lf 3020251173) (lf 3020251173)) (lf 1810651) (lf 3260743) (lf 6711590976)))) (node (node (node (node (lf 286739) (lf 1035937872303915080) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 936856480001851400) (lf 3154468903) (lf 3154468903)) (lf 140202699612319) (lf 3359067)) (node (node (lf 253969) (lf 134703730999304) (lf 253969) (lf 253969)) (node (lf 96111964126363120197550110) (lf 96760244650004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1621361843598311496) (lf 425991)) (node (node (lf 102815008792731) (lf 1103492970520854566) (lf 102815008792731) (lf 102815008792731)) (node (lf 128107132035271) (lf 936853181466918934) (lf 128107132035271) (lf 128107132035271)) (lf 2007229) (lf 10469802012)) (node (node (lf 29140078338053) (lf 114354578161672) (lf 29140078338053) (lf 29140078338053)) (node (lf 5839167571) (lf 7305703377987562766374) (lf 5839167571) (lf 5839167571)) (lf 3211553) (lf 954865381221548086))) (node (node (node (lf 1597587) (lf 14228062292) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 738667307118788620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101305041) (lf 3342697)) (node (node (lf 1433735) (lf 16441851924) (lf 1433735) (lf 1433735)) (node (lf 1597507) (lf 792724797103849492) (lf 1597507) (lf 1597507)) (lf 1648378493358686254) (lf 13422878792)) (node (node (lf 18143888187405) (lf 1103503966308384816) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027415749) (lf 7305649328194964455450) (lf 14027415749) (lf 14027415749)) (lf 1153061708313116862) (lf 837764095402262572)) (node (node (lf 15503515811) (lf 747682203089190920) (lf 15503515811) (lf 15503515811)) (node (lf 14295916741) (lf 8560226092389193351210) (lf 14295916741) (lf 14295916741)) (lf 3178801) (lf 126450683117622))) (node (node (node (lf 1105927) (lf 1008926170010091610) (lf 1105927) (lf 1105927)) (node (lf 169328347742228) (lf 891789696731103244) (lf 169328347742228) (lf 169328347742228)) (lf 6778560549) (lf 3424633)) (node (node (lf 5436219409) (lf 134705744510998) (lf 5436219409) (lf 5436219409)) (node (lf 47833655337027) (lf 999907975236206612) (lf 47833655337027) (lf 47833655337027)) (lf 2023669) (lf 1138788)) (node (node (lf 6375596059) (lf 1103496271471706186) (lf 6375596059) (lf 6375596059)) (node (lf 6376005711) (lf 1044925280483049504) (lf 6376005711) (lf 6376005711)) (lf 3178761) (lf 11543543852)) (node (node (lf 10994466657705893576714) (lf 855774093314916360) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232909840411) (lf 8560181070686570725444) (lf 52232909840411) (lf 52232909840411)) (lf 3522875) (lf 102262635151418))) (node (node (node (lf 1155211) (lf 139646433427556) (lf 1155211) (lf 1155211)) (node (lf 105015911211163) (lf 7305676342096147333132) (lf 105015911211163) (lf 105015911211163)) (lf 127008828350631) (lf 1105931)) (node (node (lf 46732801122309) (lf 134705744511008) (lf 46732801122309) (lf 46732801122309)) (node (lf 44535120453701) (lf 104457765650454) (lf 44535120453701) (lf 44535120453701)) (lf 8121147447) (lf 10469425180)) (node (node (lf 10625756967207516225552) (lf 891789696731021320) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 16040714439) (lf 936856480001851424) (lf 16040714439) (lf 16040714439)) (lf 3195157) (lf 139646432968756)) (node (node (lf 97318390292621) (lf 936842186350477320) (lf 97318390292621) (lf 97318390292621)) (lf 15101304989) (lf 3162443) (lf 14630469696)))) (node (node (node (node (lf 1106053) (lf 13422755912) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 999907975236206600) (lf 7449468967) (lf 7449468967)) (lf 9371954918371161129118) (lf 3539291)) (node (node (lf 647199) (lf 134706147213320) (lf 647199) (lf 647199)) (node (lf 105015844126878) (lf 127550328324116) (lf 105015844126878) (lf 105015844126878)) (lf 16040878283) (lf 9060679732)) (node (node (lf 120409073885339) (lf 1103512761730449446) (lf 120409073885339) (lf 120409073885339)) (node (lf 15638012101) (lf 999906875724562454) (lf 15638012101) (lf 15638012101)) (lf 1720444884563640414) (lf 139648446742556)) (node (node (lf 10773348927598900822020) (lf 2147663880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839151171) (lf 8191237165519779430438) (lf 5839151171) (lf 5839151171)) (lf 3227941) (lf 6711410742))) (node (node (node (lf 872488965) (lf 14630469718) (lf 872488965) (lf 872488965)) (node (lf 11879686289) (lf 855760899175251980) (lf 11879686289) (lf 11879686289)) (lf 6913040483) (lf 3285391)) (node (node (lf 1695919) (lf 134703328296980) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 891809487940616212) (lf 13356277955) (lf 13356277955)) (lf 16040911055) (lf 123154362794070)) (node (node (lf 120956816408716) (lf 1103503967247908926) (lf 120956816408716) (lf 120956816408716)) (node (lf 13624713357) (lf 7305793443383040573466) (lf 13624713357) (lf 13624713357)) (lf 3187075) (lf 11543248940)) (node (node (lf 1368229) (lf 936833390257324040) (lf 1368229) (lf 1368229)) (node (lf 47834326425623) (lf 7674737344151785357360) (lf 47834326425623) (lf 47834326425623)) (lf 3375413) (lf 983094))) (node (node (node (lf 581639) (lf 14630715482) (lf 581639) (lf 581639)) (node (lf 11437260579116744491030) (lf 1044912086343401484) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 61029942616135) (lf 3539321)) (node (node (lf 114361021636748) (lf 1103489671180615706) (lf 114361021636748) (lf 114361021636748)) (node (lf 56630687899719) (lf 1044946171204288532) (lf 56630687899719) (lf 56630687899719)) (lf 2023651) (lf 1106040)) (node (node (lf 12819095707) (lf 1103509466014089296) (lf 12819095707) (lf 12819095707)) (node (lf 7449731147) (lf 936839987327189024) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 139649520484396)) (node (node (lf 12550791339) (lf 792724797103849480) (lf 12550791339) (lf 12550791339)) (node (lf 121510733373595) (lf 8560199086184591867974) (lf 121510733373595) (lf 121510733373595)) (lf 3375425) (lf 102262635266106))) (node (node (node (lf 1155085) (lf 134699569741832) (lf 1155085) (lf 1155085)) (node (lf 846779546229620890) (lf 7674701295563557027852) (lf 846779546229620890) (lf 846779546229620890)) (lf 9076870068535266394310) (lf 1008892087498440732)) (node (node (lf 47832446984211) (lf 1103486373316771876) (lf 47832446984211) (lf 47832446984211)) (node (lf 44535120453641) (lf 122052099178518) (lf 44535120453641) (lf 44535120453641)) (lf 7986798647) (lf 102265050841116)) (node (node (lf 2886000675) (lf 1044912086343319560) (lf 2886000675) (lf 2886000675)) (node (lf 53331750363153) (lf 936857579513495584) (lf 53331750363153) (lf 53331750363153)) (lf 3211543) (lf 116556286296116)) (node (node (lf 103915728511117) (lf 891809487940616200) (lf 103915728511117) (lf 103915728511117)) (lf 1826911) (lf 3342667) (lf 8053882944)))) (node (node (node (node (lf 1138823) (lf 981901273710936148) (lf 1138823) (lf 1138823)) (node (lf 16040468655) (lf 999913472794427400) (lf 16040468655) (lf 16040468655)) (lf 53332689952801) (lf 3408225)) (node (node (lf 1187975) (lf 1103475376589717516) (lf 1187975) (lf 1187975)) (node (lf 139650795946142) (lf 108856349032468) (lf 139650795946142) (lf 139650795946142)) (lf 15973761194) (lf 9060679734)) (node (node (lf 8043492070650799079562) (lf 1103496269324222506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1486230763019452426) (lf 999907975236206614) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 141304358887615) (lf 837764092583657516)) (node (node (lf 1368103) (lf 96760244649992) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 8560181054193896308774) (lf 14295916691) (lf 14295916691)) (lf 3260711) (lf 116554944118838))) (node (node (node (lf 1409392645) (lf 123153356161110) (lf 1409392645) (lf 1409392645)) (node (lf 3959857203) (lf 936825693675880460) (lf 3959857203) (lf 3959857203)) (lf 1859747) (lf 3359091)) (node (node (lf 2214731789) (lf 134706147213332) (lf 2214731789) (lf 2214731789)) (node (lf 46734143692867) (lf 891817184522125332) (lf 46734143692867) (lf 46734143692867)) (lf 1144045712428351662) (lf 123154362826848)) (node (node (lf 120958896808076) (lf 1103496271069052996) (lf 120958896808076) (lf 120958896808076)) (node (lf 14832672909) (lf 8560181047596826542106) (lf 14832672909) (lf 14832672909)) (lf 3260675) (lf 116559775957036)) (node (node (lf 1908903) (lf 104457765650440) (lf 1908903) (lf 1908903)) (node (lf 12618104422856248672326) (lf 8560226095687728234544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522869) (lf 12482773050))) (node (node (node (lf 9740205138888510980100) (lf 123153356193888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503480342) (lf 891789696731185164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 56631493189671) (lf 3359103)) (node (node (lf 3422724115) (lf 134701180551200) (lf 3422724115) (lf 3422724115)) (node (lf 98531217821735768159698950) (lf 1044957166320730132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859763) (lf 94568469331996)) (node (node (lf 35736342749213) (lf 76967156219912) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027448523) (lf 882802288551657504) (lf 14027448523) (lf 14027448523)) (lf 3244301) (lf 6711328820)) (node (node (lf 26941055131685) (lf 909818389160312840) (lf 26941055131685) (lf 26941055131685)) (node (lf 999920078253801626) (lf 8560289163674697580624) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567) (lf 139650460008506))) (node (node (node (lf 95118293082253) (lf 16441933832) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916332482716) (lf 8560181039900245147660) (lf 103916332482716) (lf 103916332482716)) (lf 9076870068535266164902) (lf 1008900883591462956)) (node (node (lf 84023517546408279781031942) (lf 1103496268921569316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729259970569) (lf 882796790993436694) (lf 57729259970569) (lf 57729259970569)) (lf 206716307161192) (lf 10469507100)) (node (node (lf 11476967587) (lf 90162369560584) (lf 11476967587) (lf 11476967587)) (node (lf 12396644407632502259728) (lf 1044949469739221024) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162395) (lf 123152013983796)) (node (node (lf 846773498580123788) (lf 1071953475719790600) (lf 846773498580123788) (lf 846773498580123788)) (lf 69825498701855) (lf 3375445) (lf 17046683712))))))
set_option maxRecDepth 524288 in
private def p21950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1754317461b8baa186a2fec5d50bf9186630c86388c5b186431645938c6e164a29cc65b0a71165632d8594899b191c26646318c8a133229fc63f0999129e31884a6802b14fc00a453b8a76005229cc539002914d629a801480bb0314028805c989701546254c4d81c2014c62e4579828615e260bc073182d2fd602c8bf4836701640d941db80e6076a5fbc07317ed0b9602d82e4811b01bc04643b389ca0eca08fc071023d0476038811c824701c409142e780b60b9a174c05b05d1301e15d8c0697cb01645f245a78a62144a02eccaf00b915e603480dd025204222b1c43d006504de0638c7e826b04dc28881348803082c06582a3045d05360a6805504a632a204dc5a90b4e192432d85790ac6026c07d42eb80b60baa04dc4010135174e30c85d28bef17542fb457f8cb215fa2d0cc4d0359150600a85410b4133de06d80f897e72fcc04d41a980aa06a22b3c567013533d606a8361017133ce06a8363017116662cc807c8de71ba414586f28ae718dc2b94cf1854605a2677c06b190533b61298c6699d702e4068813e99d317842a74ce7838e11e2672c5810bc5338e0018ce180a2017266fc54f1979337615a832298cb319404d4c4b841e312a66dc0d50ac117c632d85f08ac301cc10c80b880c3014404d85610cb2153c0308005198533360288ccc98d7026c63580fa999b333416c45f98136158432c85f899b3016410d80b898af094c62b4cd7806e01f266ac5530b51334e0638353198d333e1a58051056a333a668c051199f0bdc16d45f98bf20dea666c00700bd15ae2b5809a9997014407d4bff883e2ffa664c5530bf5331e17c853d80a214f2662c56101352fce5f98232998731340d446418cba19042664cbb80a232ea660c5530b65019662f8064997f031465ec05100c932ee01d805c997303141048c56996f01446304c9380a2324a65ac2a3046531d620f837e98af014463a86190b42069c007800518ad31d602885570afa31d2632cc650355316600a809b18b214e22d6c6190b5917ae2ea85ea8b33166404d4cb38ac6026a5ffc09b06fe2ffc2b04cb1993e0ab2657cc8502d132b602880bd00f2017c655c5530abd32a607080f8994f0e541fc83d2994b0fe443041cd80d60732651c2850549328633185cb8cba172a63ec06f01a207d463e4c9f8c9e176a2a1c5430bf9150630c85408b8f026c2e3805e8a9315243024c9d9826108a64dc4e90a01326633186118cba1842327c6510c9d15a62b4809a8c0319743004c29847e09322e4c2a51852172261dcc3b0495325e27883fd0a35325611f824a99270bfc01e8060992316fc2ef86570a0530fe120828d04cd197e330865f187d15be2b7865b0aa1323e11f82670b9219843258500991b0d9405c4c8b86e2105a610c23f184132260e7809b18b2169a2d2c6590b49321e0bb846103591676324859c990b16442a9c6490aa531fe02a8c7e9907014c04d8c6b01fd30861258c2104cd320661d85008b63169c2d8823098ff00e402e4c3d987a14022aec65b0ab9311e623823098fb01240464c7980d601540bb8c79039e166c634c65b0b4d3196634859c8bcb015463c45998ac219642ad4545818207a41184543813615142b545378b32168429b85430a9e17a463245658aca026a29ec09b0ac2159429b853d0a9e1794632cc6500c131ee32485e498f305dc0d44c77856a0eec16f4c7580ba000c07c4c738aba16c632d85b098e301d41af80b898df31ac04d4c6798ce026a636c6490af131ae2bc8c698c921592633c56708d603e22dac5430b69319600382da8aeb19642ba4c6380a600ec0628c6180ba317e04d85c78b8e153a2c2c6370b09314e629859898bb052c07c4c5b8cb216622c0c65b0b01178632c85e098b3196c2b145f58b0a18dc2fa459f8b1a05aa090c071024115ee2bd86370b3d315e07c805d18ab15d4629c6590a9d314632d856e989f150c2d04c4d8b42026c2a18568989705dc0d34c49845e311e04d8bf38b5e171e32c8560824b01c4092429b89d22fca14cc29b01660a622a5c54b0b8d308661085c8988b0eac621c6050a0615262a486548a9b15346134c4189d230fc2a6c54d0cbd132e13384cb07a50d1e0408346987f13a428d4c1d983a172261ec24d187719342dcc65d0b7130e632685028a8f193c2a385db05491826304854d8a9a192c2814c37845a0a9261ac38f075530ce27a82d7077d30c605b8418985f132c1264c2d89d2140a615c165084530a62a685d6984f13cc28d45c18cc21702612c39507a516ee2dd82a70a8e176a611c65f184319842db4c1f847a0932321c6430999180e32886028bff17fc307c6610c1d3076330864a983719843044c198ca216ea60bc22303b530561f3832b0681304e32786510c413046279828b04b1303e1c783a8981b09e413b45d18cb21742171c05b05c5302e2f3846b8c6e15ea231c2e508c611ac2714c09815602c40194c0780b60d9c1714c0586e202e2601c3ed068530061b1838a97ff19642fc442d89f61252213c42d084e144a20ac36100b60c1c15b82e48823105405a841097fb0fd45fdc27d0a252fe61fa851297ef06040ed46278cba189a5fac47317c92fce2808bf18a322fbe3258bed8cc2197a5f5c4ed0a052fa62778502873f0e741cf803297cf0904141826497cb060411081b297c70fe45f0c39507a1) (ReplayFast.packedGroup 6 0x6943124d07847a341a669ccd3049537e666082309bef06b42bd80fe9beb0a946f9c5dd0cd130ce13e8d708c1b0fa408b81388adf03cc2b78ce089eb13d43068c328c3b306c30e4df18162027c1c54ccd8aaa179c17b8ccc9bdf126424d8476851f051c14740fd98aa03f26f6c20918e914de29b81a89bd705cc66bc217035117ee66b85fa9bd330241724de786de0b926f2c4b7087611da6f1c08d17f309ec5fc4de1879e04326efc06b00d227bc13789b69bbb052c07080fe9bb7014c0a985689bb3083c0d64dc59b8a12ba6ebc4ed09de1e9a6eac4fb0a51374e27584fe9b73130c2628db89ba30cac1a24dcf84fa022c0ff4dcd85160a9a68dc07500e6346a698cd3100bd36be055809d00ea01bc6d74dc780ea01bc01580191b8d372e3188605075137261fa83429b7f0f8c6df4dc7868a0d0c1c282ca992332441264dc58c3215a26e1c28d0535370632685b9192936fe03a8071080e0f7a6dec391075536ee03a807107ca36d22dec5bd0c0a30d26dcc3ab049a36de2df86069b6b0e6c1f04d4586a635126d6c07300ea02ac0548dac9b6713bc6d945c38b96170a6d8cdb104b536ce12d85031b63152c32b4daf87160d0a6d6cd1d0941131e31986648983130426383be8307060c0c284e29b570fe430fc6110c3e108a6d4c06b040e15a229ac05502e614d2691c2b71a45369e1ab82b508c20b7a6d2c0e118d5368e03683550c49368610a81550ac9367e06080cb12c936760ab826f0239366e1b782e89b3308640f68d9782fe076a6cac48b1029364e252886c9b23122424288108cbf197c3254d8f9b0e02e403882769b1b327c5f44d179a2e0b6264ccc9907a5097e1a682f71a2e0b7212bc257098a097a6c5c473036536260a580e102113326664837a9b0f01cc11180b89b0b036c0708a2a9b0714e42a84c6b80a631aa66accd5039936060f08d7f82ee07326bec5310a5135ee103817503be073a6bcc35b08ae0b6a6bbc36d05d135b61b38d6c98df051463780fc9aeb055c1378223052d305e1378c169ae730642ed454d851a15326b8c3f5011604fa301c38f0c0535be21186230ccd180e64b83ab0c0619921f5c3eb0a2535b615d82e49ad7022c1014d6987360eca6b3c3e70116045c09e4d65847a0a2c12d4d638b9a30646144d6183aa30326afc3e706560f6a6aec39b07b5327e64f82a69ab7193c5f44d5989a212726abc1d5093d35560ea827084d308fc1344d5382ca04c26a8cca70c26353e327850298f70e441ea45e980aa17a463d8c4f1a9b159400581a89a9701b41ab86249a930f9c1f04d47856e0c241714d45856a0be469c4c0b80a60eec3248c0b01fd350e0978078851f082c151828e9a8300f406382ff00bd34fe21d849c9a7b082c15185690ba60a3a69dc3ef027d34e616d8d1799d2017a63fc457095d10e603c8d1702d50176151814700b90e4e0a8825301f103d663f820f02ee01440358039026e036c2a785510a6a316c2d28c51189617940e884f704a2094c21c8c2104ce03d42e683930c65048608e812101ce0f6a69bc1df02ea16c22a0c541035134d601d805e8ac710fc2b14d3385f2116c0318d3198a606a2697c253029a15ec0d34d2d84a6036c625857b01f134ae1b082e49a530c341714d278c66184c1e84d2582e632ec62981a69a470c2c1724d21843e08e22cfc5750b3d347e107817700d601542b485ad19ed342e05e8d0a980b08740ad8cf28b2f056c602419582ea073c2cb81949a3b12fc68dc43b094534660b5807b1a2f15742c74d0f86e2343a68ac20908b212ba602c22b1809344e2b8855e9a2332140b54d0f8a4e340a686c23f04c9342e01b8ce09a130d841714d07849616e42ec82a4802b03ec23580149a0b18942cf4d03845612fa680c429071533fe290851299a3334414b4cfd81e615cc00a4cfb894610fc0ce4cf9856e0baa67bc1d119eb098414b4cdd88a60baa66bc55300bd334e29f85b699a308ac2944ccb845633161b780b88b63081c2d881ce99870adc18582ca9973149c115829e8c1b18343184cb598ee157a657c00518ed32b615b82ca995331546704c8f99c23154626451f8456147c14f4c878b8216da63fc0c7040e00ec0ef8175039e31e62d48c778aa633822cbc5970b51026e0a9809a8b33019c2cc4c7580aa330a632c05518c9318e2778c8e88c7016c2314c5d80da334a29bc0570a6d19860a28c628cbb0d3c63a465b841632d232cc06d19b9194602b8c868c930d5463b464780ce32b2322c14519ed190e02d8cf48c7f0514665463d828a32e231dc34d19a118e60338cd68c6f083c63c406380a2018a02fc05100bd04260348108834f01540d3407d80ce01f20e7c06b039d042e034810a821b01a408642db80ae0b6a03cc06700f10c7e036831e85b3015c16c42df80ae0b7a16ec05705b906b602a81ac835701540d540ff80a603fa07dc05301f503f602980fc81f3014c07c432180da0c8203dc06700f5074603581d0864701b419146338ca2190a305c6510c15171632885c48b1319742c4453b8c9214ea315c6490c55165e32485968ae319242b846258cb2331229ac6590a6917be32c86328bbf19642f745dd8bbe17722e7c5df0b9d16fe2ef85be8b17177c2c546238c4a188a30ac6250c291836312860c8c0b189430245ed8c7a17b229fc6610a7d17562ea863a8c5f)) (q (ReplayFast.packedGroup 6 0x54c1ac8059038e03f4544833b066e2acc55d8c0f15a92a2602c804f147e28c451a832f147a01b467140fd86b20b540a981c7077601640278067017a2a2419781c5151a2abc5548a8b197637ec07e4a8d817a00dc0338059009e338c6708aa70aa207a42ae807c9517013c55c8aa90c9233a465d4a89955a2aea16ac979152a0be419d8a9714522a240a482d5038e2a3a16ac979017a00dc17c8a9700b22a3402782d5038a2a2a2a1cd3d15560bb41cc8543077637c454a45439a7a0e64555835905da01642a182f915ba37c454a8ab302a62de451f833715aa071c55d8c0f80da013c6714b7985da37c45bc8aad817a00dc02c8ab3009e0b545564add8162027c56e45438162027c607437d8a860df269ecaab05ee0e644bc8acb87761ae2555c39900b634f4566805b13160c045688ab71526054c1a780c900b22ac4176804f159615942ce849508a607140d4817315552ade02c805b156208240e38ab69597016c033806d14760cdc5654d3d87320bb4368842f00b62b3c21885131a7a2a7a706c0ad0042049413d811e9a7b016c4c58a93018a054c20e83f7015a0cbc19d8acb147601b41aa803714fa2a6469e8121024e346269ec05b131603145498059156202bc04f804f04c209e41358239157e2adc1298d3c9c170ec42c44a7d818a29f2703c0af015a14c414f4ce3818e08243128c6b0a9e338a6fec94705fa24ea689c17718e9179610785e4996b07a465a8638976b054462b465f8cbe326a59ec9b315bf09e408e42d5841205cc0f4859900fa0b542af859d0351275602c8209040e275256cc4ef1902307a567c025002e13941654ac796da0bdc5b74a9b838e2ed235fc05b00b210ec25a84808b4309f433f447f8c9a16e460f439988fe168402d898b15362b341808ac70d8a19b417e80c900b22ac402786b707321afa564c2ed0b112b1e2d0805b15362b345ed8aa185da1306012801715450e6627684ff0c9a192c3138c1b09820efc2288397073200ec0b98d8319752a6e02d85a1159e10a436845a185da02c404f85a105ee0be454d8adb1a022b7a54dc5a105ee0bb454d8df115b20bdc55681c715422aea54dc2ed0b420bcc17b8025002e2a6c2148ac715470f0c1654a9b967a2b64564842f08622a8c1978d131536381c1ed83af0b11344e062833b148229f60958a7c99fb315431f4c6f80b226041048991838e26124c3c4ff0a7e192a2d0c97d13220bb401280170b4210a41e18dfd131d16864bc814500b226044c8887908fe0bb405880ad00b6013c33686b70832104c36283c905ae0edc1de82d307361b0427d8df1131e0bd406684ff0c9a10ec27184810476149c320898702f6085412985a088ff0bb4058809f083a03dc23f8c0f8716263a5dcc2f1141d2e760e289d2971317c42cd4ac1842a315a23fc0f705da02c404f8ac108fe0be456ec38b15b511fe07b82ed0162027c02d8adc88f711fc26b847a958303dc17680b1013e016c5608add87162b32560c0f705da37c45608aad838a2ab2560cb7915b22a8602c8ab30412031c0b98a95015a2a840a28cbb18ae153c5608c5b197206a42308adc96f3071c55d4b3d804a005c27282cb116d2b4e01b8c608da30bb46f84589804a005c1654573801a0b7a098c0f3074a0f2207bc0f706ea0ddc05880ad00b61b442b98a93163e00e420981310796004406e8ae507b22cf458d457386ee03dc368830106ea02c4056805b0ae62b3c5688a9f08260f2c2c48ad30022000c0708a9907b22b2c59ec323165731dc2f94ad380b62a7c5698cbb038a2aaa569c3cb028a016402d8ab1015a013c2a785750afe0e4c0858abf153232e41ec8ad31596085c6a54a7d806e32d403d458982ca1aaa2b9c2ed06ee03dc36883c9074a0bf4056805b004200e406d813116f22f341d783b10ade29f42b9812702522cf419b83db023d15ce02c805b173a00e407985730aaa32ec09b8b8903822ee22b7c12f1a2504c636882ed06ee0f241d2830106e602c4056841307360f941d9856f165601dc19b8d490dae19e435581010a0a05943268589026115be01c81270add2cae195834294b32964595812d14bd2966097812914b115262828549181d145e2748516944f0cac24e4a1b84a6085463746d181ee016c50b866f00b227744d1837506ee02c4056804f1316270c06d8145083214543688c670ad6094c2ea8a030a4e12c450d46d180b2016c4ee8217042a286c2938a0281ef0bd417786d70a0a193430080f70d6a303c35c40f7874a1b4436b82f70d72071c35586910d3a03dc4cf823d1b660a8c4cb40f78d3a1aac16786d705ea141432b85dd0c9a16e417b805901ee26ec12982a681ef19bc02786cb0d561a4434e8165047a03dc126824b0086063467e4a2582e637b2368c2f505ee0dd41bb8a251c02264c06d82f500b20bdc4f28e010cde02c4056805b0d7210646ff82d7028a1b4451384fb08fe08542938a08944f145402c89e5009e319c2b582530baa28242598527144d38260a58da49c0f02b4010811f17f20492702c5b90495380e7018965025a26b2701c12f0252258a689c07b1a2603ca69cc013000a34e2700c05b13560bd44d14dff80b6272c17a89c28c1b09ec3064dfd85962f6e02d8bdb05ee0bf45624bdb80b6262c1778988944b016c5128bdb0602285a512c2f705ea28926fdccbb0a9e) (q (ReplayFast.packedGroup 6 0x107c1a78c570ce62f04703866c86eb19d40568021023e0f9c0a2811d018a016c1768341159e144c33f8673069e0dd41a58bd508561b0a33fc06b00da2ea41378c57178919d602d8021041208541078bb11b3a2e9a339c145018a00e40278c6083f304a4062805b00b2013c52c8b3115ca2cdc59f8145066e2ce40e3806d06962cd409ac1370412317a084c427060603f402d809f00b2005c2858511021210cc09a8675024e04a433f82fd0ce629645988b37011a0cdc0f981f916722ccc597806d06962b94345c20f0cc119fe02d8a7b02662cea33bc145151519d618180fd0212109c288850b08661074062803900b619cc67085550b2605ac0a2814315c919ce70681330ce904d621385110a16042421983f701fa02b40108077025e19cc13d8135024a19d61ec8c028ce70f0c33986750cf60e3c304c4ed0c120efa084c427060603f40628039015e02b402d80591326042403b812f0cfe23644c48b9b16763384647854f04a615fc5e38cf51b1105364c486768213109c4c9830301fa031401c80af015a016c02c8ce10a9e15542ba857f0b2626cc0848b9b163a2cec0948d89029a09844c84109860603f4062803919c2153c2bf805b06022624353868b0d321b1411e86a115ca36cc0a180dd02520a0c08446a1818a00e4670854f0aea027c02d8059002e036c0a28a8b024e04a40468b3104f20e4c63186a09367109c4c9830301fa031402d867f14b229ec0a2898902d5264e18180c500b60164099867f028a264c53d8a6b060229fc0e38a711346082462b8a74934702bc056826b84d60a5a4c9c0fd025e04cc33f81450606031401c80ad00b6016401088d913122e6c4c9811d04da09ac5d58bc7041e315a4c9c05900b62e6c0a280c5015e02b4011827b04fa076c5d5820f18ae264614b8bc691b305140628a8a8cff03f402d8b1d149e262433f4133815a027c010801702662b7c046467f815e016c011812f0cee09ec13e81db0cfe2c140f081e51612070457d442785da02c405780ad013e016c46c81450286051c0a48ae5161a2c7c2138e0d04d60a74203838a884f23640a2805b02922c7c46584270da1236617680b1013e23641c5498f807231da4c5ccab026d236618180fd018a00e446c8c770b21236620e830301fa0314056805b00b200840b58127025e23645358a59149e04744c5826b04da29d46968a6e931702b4093802100b603f418188d914b2047c1f1812f00b622944bc48d98252049c056802107da0cec199898b11b2047c19983ed131a134c21483da931b0fb44bc48d980b623644bc498b813e049c00b808d0252031401c80ad00b60164027802103e607e413c811d16722cbc5998b3716622b941598cbb01b625bc2a84989883e03da329c12f0ca5261604f801703e202324b7c06b02ee14e233ec03f0ca702fc03d458f81e615c42c143038cfa0c0c1f6858e860703f402d867d060628544e180cd1346051420e80db00b227742158a17069e194c0b5859118da0e4c4c246538cfa016c4d181450606285420e805913ba03f404f8017024e04bc4b7808d0ca627dc0f789eb1a5a26167038a028ca70334104804f0cde0df22c7c0fd00b619f420e89c306062854066858f111a144a2c7c05b1346051406d805913ba02bc056865302d616442c78c6d0b020e4c501829704c209ac2bc89b28ca7016c097896f015a027c02d8021002e049c0948b3d011917b60978d1886070c0c02d8a190dae122c365456f817e15ba181c48306e60c0c2f686530a0a1b5a33ec2ed0162027c1c5805b142a270c13fc27f083e1b0a13fc0f70d8503f617680b1013e09fc1c580fc8257116c10480cb0bd20b7c00680131bd903f607e812b0cf9260e02d89c1138e0bbc4e1498180b626045058a1505f628624c0c39914260bbc510497f85de27824b6c97305de25b24bec9f505de27ea13fc12b04fe25f24bdc1c7137909fe095805b04fe262a4bcc4310a2509fe07e812b04fe10bc33e45e393420bbc4d3439985ea2ee213fc0fd025621e41cc827f0bc6144c218867d97b6263a2f1c67d0bc625e233ec2f11311178e2f181c51325178e1dd83f70a22142c21983590292264c2f181c7066619f40a4804f18de26144c680cb00da311a33ec50f0a1602bc04f8017004607746f1897f130a076c0ef89828bc7264406582090bc602b4010867d04fa09e408e895f12f6019c6d245e392fe07a44af427f825601644c0412b80b601642f18ab1143600f417f85e307322a3c5488a950292016c56880c5086210bc20e805b1172144c54b8a8b024e016c04f8017011a28ec5498ab7018a09fc5458c5702562afc1358a98952f016c5498ab7018a02bc056827918ae0a5c55f4a9580b62a7a548c6d1151f286c17e85e300b62b32546c2530c792a2e6888ce09513153c6704a7d83d201f250dc05b01fa2b142f1c2f3073203f45658a908a87071c5d943058292054c4cb42d580b2278406689ba81fb0e64555835905da2b3c1fb80af015a027c02c804f1a7a150c1f682d502a60eec07e830505f22b6c55a832f067610c456b8a43154a144c03680bd14fa338c50d8a9d157a2b0c135823918660482182c35900b2013c4c7898113260cbc22d898d0c920ad42f185f1063d03f61cc8aab1a7a0b541dd82bd090603f418285ed0ca6141435d40fd87322aac69e82d50776) (ReplayFast.packedGroup 6 0x2bc056809f0042144c11c827d03ee09e408e8e030cf101ee06f80fd05da0bcc17c810903f201ec19d8b7300fa071c5af407d80b20cec5a980db0162027c09b854f0aea109c6808b7080f707e406f82f901fa00e402c807b16b2296c0e280bd1686071c65a8b5080f707e406f80fd0072036c03d82f9009e071c53280bd012a07045a7407b83f2042406f80fd00f602f40638a5c80f70bb406d80b1013e04b409b854f0aea109c03d8d0114c501ee09b85510aba00e403d807c825b0be401c80db009e29745b38095038a2d1a03dc1dd01b604dc2a78575072615442ae82f90072013c0108023012a01ec0f08127025a150c0e28b2d16d6305c5ae454396922d146ce8b2883f3042406f82f905e603f417680b1013e013c2a181f907160514062803901b6107421486770bda167c2138a87038e29ca33bc0c5067632a42138a9b17a5150e062810901be0bcc07e803901b60bb402c8df108520f0c2a1859f084e0cec5cb459f818a32a22a1c429083a051407e80db01be01645648a69172e04bc2cf84268213037c07e80390cee19fc06281090a86338417b82f300b22e5406d80b1015a153c2ba85df084e18fc5d182cf05a60cdc2098ba107960c8a2a1c0c505e60bdc01c804f03f21a2c3508ce10a861a8402781f905ee00e406d854f0aea18fc1678337038e2eec5c1806d0a691a8606282f905ee0bcc01c80db009e2f445c68ce102e6153c2a88575066e18fc5ee82cf00da14e2345c04f03f20bdc17c81c503822efa0fcc145018a036c09b82090a9e154c2ba8c5b0c7e0b5c1698d4c82130bdc17c81f9021207145414109818a00e4176810883f3036c0fc80c505ee02c4056805914da299c65d854f0aea316c213863f07262a0416b8a77083237ac2938a8483f30314176803901b604bc67081f90aa10426670812f0211025603380948cff0bcc17b82f90072036c02d8059009e2b1c5ab8b7f0cfe298403380bd038a2d3404ac173012a32ec1678d828cff19fc0e28b4c8cff01645ab8039009e05cc19b81c716fa2d8c03682b51b0604da04ac17300ce02f465d854f0aea316c29a80fb05a202540d4467787da0f0c20e82ed05e60bdc17c86770cfe1a2c0e38bd08d170bdc17c809f00b2005c0e38ba516fe1a84093812f15060cdc04681c117ba07bc5c6806d06a61a2c5d746a1828a031401c8a8a8cff009400b82cb176519de063841d05f20bdc01c80db00b233842a78575084e19dc5d28b7f12ae2f7c1c98145151610ac2898bc90252268c5a0467787860714063803919c2153c62d857501b6016456482f705e62e545b78b85041218fc0b982d70351068601f806701b6051432980bf0abe156c636853b0c4a068407c4675856a0c7a213c15306eb0eec07d407983d201e2181c209018e2ed207ac0f505fa0bfc5ec40f597960c045e740df860603f402d80df01ea2d84213805b06ea071c5bd442780b600e452f80bd084e19d42af807a8ceb016c52f80bd131d109e02d8a5f017a2bcc02c8b550072049c52c842716d216260a88ac0884f0084056811d04c2016c6ce8b5b084e07940e08b4a884f016402d8b5502ee083c05e8c79039903d607e805b01be2bcc06d805916aa0c0c0568021026e08242a785a50aea0e4c5b480f5024e109c52f8a591b3a04745ad82611b01109e07e830301be016c07a812700b22d5409b85570b6a0824063809f002e02340ee823086eb0c0417f8b7706762db207ac05b15e6036c02c8b55026e153c2a88c510aba031c01c80f3074a03d45bb837516da0bfc15f8b7b00f6297c0e28b4b0a6a01b41998b7486eb016c19d807b14bd03d602d82ed004a005c1b982fd05962b1a06fc0fd060600e4176805b00b2109c07a867506ea02540a2814716022c7458482fd0d3204dc589854f0aa2316c6288589074a03cc00780df034e36cc1e186c486eb0c0c07e80c500720bb402d80590cee2e6c58e8bb701b60dd409b4677860603f406280390d322a2a33ac6750d320c0c18080f501fa031401c86770cfd1a6620e89888cff016c0e38b208ceb03d4213830301fa016c58e814501b6031401c82ed19c20dd65458551083a07e662881308213051406d80c5007215442aa8c510b2603cc0b583a5083a0f2207ac427060603f406280ad013e016c02c8021002e049c097812901ea2e6c58e8a7b16760514046811d03ba09840848c7d03de2e1c5d58cbb02e6083c66a4109804202b408e826100b62c7402c8b9b176e19d409b8c570a9e2f1c2d28d9d1afe2eaa07ac0fd025e049c18180c500b6027c02c804f002e0bf418081f901ea2c045278b131642023419b81dd038e2c6c584867500da0d2c09b854f0aae18942da815f045d03d60108127015a03f418182fd060207e408e812f0212016c04f8059002e03d45358b93173e02340e38337171e2e64036834b06ea26141378b811722082c3304375838e07140fd40f5828a03f4093802106060bf418081f9025204bc062805b06ea29fc0e38a710cea315c53a8d9d01ea29ba339c3e706850dd60568021023e0424213830301fa027c00b808d06ea31f40f7830105fa016c33f8699066e071c3398b8b175a01b4345469986020bf402d81c7179d19fe02d834f069619cc19b83d9179919ce02d81c717ad0dd61ba8675015a008408f83e7028a0bf4062805b066e0f646fe8bcd0a26)))) (q (q (ReplayFast.packedGroup 6 0x4a44ec89af053e268c67f407d82122a8406f80fd00f604240618025069a036c03e89c51bfe01b408f80f706ee054c1dd8c6b041225ea08fc07b01be02c405686b705ae0eec36089c9083213ec35f407d81fa037c03d81090186009417686990d6e0b5c1dd83bd076e0f2406f80fd00f60424061802505ea1a6436284ff0cae17743268611075e0ec4360866d019a05141a6804f00fa0df436282150412085c147865f13fe1b1c23286be80fb03f406f807b0212030c01286990cda0bd406d804f045a01f408f814d1866025208fc20f042a04a41e986bd07c2071c5048d7513e101f60668145069a07e4633816f04a60a92012c2ed01b6013c012801705960e941e181a1059e01f450e89c700da0ad408f8091019627ec0e381c11442274c22d804302e6150208fc145056a0d4c03680db023e27ec0e381c11442274c22d804302e614d463a856d042a083c0798a070cee27ba08fc145056a0d4c03680b1015a013c104842f03ee0eec2f8811f143d01f61768025002e0b2c1e181a1059e036c05880ad009e0cec4b8896500da0d4c15a807d028a25ac0658209085e07dc1dd85f112ea047e08f8322859f01644f0833b12cd068600b82ed004a0b2c1d280db00b200fc0d0856f1375068617680b1013e013c0d0838b138d068601f806701b6051405f81a10ca504b6214811f8796104a03ec2ed159e01f2061c109065e01ec07e80db01be01640278337023e0cc409680c313c2271c0a2812f017e19f40d0c55f0aba31b40fb80fb01320b3c0d040c381fa00fc03d80c3038e37fc0a286990bd904b603d812d01bd0cc6033812d92e60bd40e38976823f042419b82ed065e01ec0128017023e019c4b989650d322a8c336411f82120cdc19a832f00f6037c07e80ad004204b44e389bd12ca0d346ff80cf0662054c0a589c9135a0f64706813f023d0cc601f805913760824027859903d2174a096c109066e0cbc03d80fd01b6037c0568059009e00840a2812d12e6259c4b5834d019a1a64104842f03f20eec0b58975024e380c0e6c3d9023d04b60a2807b01fa036c06f8059009e00fc09780bf0cfa17b42ae869903ee278410489fa821301ec07e80df021204b421286d1039a144406d841d085214e41588045028a0ccc198809306b217b44ba433180b2013c19889d7034225aa198c14501b6016406585ed12ce0cc44ba4539828a01644ed89f51422082406583bb06b231aa288c0db05da01644dd89bd041237c421489c902a60d641dd8c6b0666367a212c0df00f604b40e6810901fa036c02c804f084a14441a982b50a72276c4e089f5140208240a280cb19d914e606d8059009e0114178859f1376272c4df83930aee14e40b985d3838a26e22cfc2f1008a036c02c804f0b3e27cc4eb89fd072615dc29c8173038a27322cfc14505e2011406d82ed016202b402c804f0196167c4ec82a3041610bc0fc83bb02de05a44f1841d025e0f242098967067a35a22cfc0cb028a036c02782090aca319c29d825302e628240e289ce8a230bb402c804f138a277c4fc8a05028a032c10482a303f205bc20e8df0884b037c03d812d039a042407e80db015e01640278023084a27144ef8a0d13f205141588045019608240fb85810aba14e44b7817313da27442888c1703b626d413081291b1114460ee81f11a8625c2212c0af015a109428882970a87143c285809f002e09e46f145118a220d12217c145019631aa212c0df00f604b40e6810901fa0d4c06d80590da210a44c6889310fe220c443833182a60eec065820918d50a3e02c89fd041227920e6c1cd026201b417680b1013e0ccc447898d07150736098806d00ce0bb4058809f10ee25c41988979071504c6034806700d602bc0568021004604c44b1896904da076c13e811c826301a40368133066626d2096c07b01be0734096806700d225b409989b705de26c2096c0df00f604b4084897d0412260c0658145130203f406d804f03f207dc147807b1306042406f897d019605141a68699026205ba147c04f141e0ac4022853902e62e720fbc57703ee32ca0e6c0df00f604b4084897d0412260c065814501fa036c02781cd051e1a640b7866b03f10a3e09682091306032c0a280db015a0084212839304a615f463685d30b220a3c0b48261024e04a408e89b6884b283c02282b1130604b4503814501b6013c33581f902de05a420e8677085e27bc4b78cb2839b01ec08480df12fa260c1518131069a0d644488a07143e10bc21584250a2504c603d810901be25f44c182a30a8625b409682090196051407e80ad013e013c010801702620bbc34c8a010b3e05ac0938129011a26c40ee811d1b3a09844f48177039a16b46d4459f828a036c02781f900d601a44f48d75136104c64c182a3025a0824065814501b60bb40278a0f140e0ac4022859f03f232cc4b789ef0cee05ac20e81308cef008409381291b3a26da2cfc0af015a377c14b413181b618942b681308a87037c03d812d021225f410489830196051407e80db009e019c09781f902d605a420e86990546283c50382b1034210be05880ad06b60d645118a1f0a4e10620fcc5910b1a31b431281f785a603ea084c07b01be03f408481c7130104b602c897f13b504260e3810900fb0bb4058809f071610bc218807c82132254178888a812b02bc04f823880fb) (q (ReplayFast.packedGroup 6 0x4e24b8cd6f0a35187e30f8be2906f0fec1fe883692df0a3c611865292db0b040614577870215da4b5c05b198925a61f981171b69259e1fc842292cb029420c496397e2140a4b0c4ed1aa114ae27d852a8c1f183c1e948d9836e11f241cc3f70a5920d611e825a902713bc62180c2901f08f427782588e8311846f6432586c60c941a0401f80e2007c3a047638d8e09c22a1c5430c411d06139827500e61b1a368c07100e609d2363c245048e00ca362cdf50a311b0623e84790d7f0dbc17143d582020f52305c60b0c25174e1fd85d28d7b0a2c64b46b788060fec41f46a7880620ea350c4df04e11a660658a248d1701341d945478a8e140233fc28b1a0d19f61c78838868f0fd41a34677809a0b2a336c23d0c8230e2335c4cf09a211da29fc3bb148113de11e84f70a7d19761408c36855b059415643ab871e0eac60f465b832218e631c8be88cb31d040c88653847a092a328c4d30a25192607684388b1712146e944399b7210e2154c58b0bba059413c8c0d04e204041408d53055201dc11681fe8c8f062412543ad985e0eb2322c4830cbd18e611e8c3a8bff30a4126823d0f2117b624587708bc702d414f45df8846304c27f45d387fa20d2164c3f105920eca2d0c4e91a9d167e1418d8c8b230a2c6c6429d8446055c14e4577870e02e22b7ccb10a0515b6279828b0a3111962328d0c8acf13ec24044398a0619342dc860108710eae6db83aa8ab703b42ad455f872231ec2ff83a88ab7059460f8d730559153606785f88a830e3c2a045438c160efa2a0c0ed09da311223fc47f17d114e638a80ed105d14de2e58be68a6b0c64186847a8a4305943fe451186ba1662266c23704051306441825310f511966508518887330bc1d5442f89d213bc3b140bf89e6153203ec0bf00f910ae0648ccc884b033c119441780aa368212fc0c904bd0ef60a98c0a87730d6c63f43b7842a34ba098c373026101060208a7c876b01544b7439985f20e621d8c14f1bc10ebe1f38dd086fb12146ca437784f6359a19fc0cd0cb90cf6065865a866b0d4c32c433184261942182c0570c910b5601b864683ef0fa40fb40df82b2037a0e6c15903990b461f68dc6859f08a46c5428f8516309a13fc15b197109b6029864484d702f431c424384422fda0fcc461026d07de08b83de83e701a4035826883430dc411280b882f70db46a3416d98aa017a0a6c1df080104de69c8536826b05dc6ec41338a6214b2098c2f701e904ae4098d91101d047e0b98215034d03f615b8d0881ef119c6f340df86d20f6420b40b1887a0ca424e40af82fa06ca056c1d503f50236025808c80f312144c3403f88c2335a012c02501be02bc01f899705da02c404f838b05ee2bd201fc03f015e009406f80fd05da016403c803905ee0be40568df116062c9c52981c70ca6262c58540ad815a0cfc19e80f6815b0bb4058809f07160bb41798131018a0be417b80b1015a016402780f716062c9c19b81c70a262c8c585806d06a60ad410481370a9e177c3128323028e05241e58b0f164a148420b410987ea04fa03cc025015e1b4413f89a6807f02bc01280df05da02c404f803f057a0bcc1c585e2807f02bc01280df01fa01e44cb89a10212269c19d832f12c2269401f8353056a194c2ad85df063d042601280591336037c07e834d1c0203340e28999008605cc0e3899f041204240d0896082131a6407e812f03d216840a6407980720bdc17c86d1164e071457e8af5018a32ec2a785510aba042462d8059160605cc10481a905a201e4529813315ce01a406e853480f304bc03c40af804a037c07e82ed023e04ac17980af131a04c656788c8815f10a405780ad026204d40a1814702922ba41358b10826b02bc0568af7029e0554570826b15dd04c617c82f3007210a402c804f02622bc45758af915ee0cec0e38359148e2bb403380bd04123182098c2f905e610a402c804f018a04c409a8b1715fe2c645268359038e04cc5838ae3041204dc0348c5e826b0164027833b065e295c5248a5514a2071c1ac806d026a292a098c0c5007210740978a8a8257047c214802501be03f443d899713520c144c6816d026204ac4b0416d86b20cec09989a10666265415889a501ba04a41e783230bea042a095c025023e037c21489a9060a0d644cb841d01fa00fc05f812f03e626ac09581dd087104ae01280591336037c22d8359015e027c0958999144a08e44cf412b804a01644cd80df08b60d6402781c1133e04ac1048ded07720ed42b38c65048605ec26685930a9605b4151825a83e701644cd804f038e267c1048cb30aba01e40e28998834306840278133132a0cdc06e89a5132e0ad40a18c58834302bc011806b00ce01a44ce8961132a07cc13681da823f0bb406f8025098203da084c1c7161503de2f182f305ee2c52061c391075101f601f85ec80f7166c0d4402585da042470580fd01be01ec0618109004a01f403b8373068501f606f80fd00f60424061802505ea0d341b9805900fa0b544dd89df12ce279434c806d01ee071c4eb40f780b226ec0a280db004203dc07d8c6b18da082c4ea859113b205ac09381291b3a26ba07bc2ed067e01644dd8acf016202bc05683bb13c603dc105820d13b2279c29384190856144c2a1829c81ef05141768acf01b602bc0568059009e07e40b7816b0546) (ReplayFast.packedGroup 6 0x2ec4af80d5147e28b456d8a3101462b2451d8adf03652b26516895f028a01ac02880d5147e02ec17b842b077634d4520854f0aa618945648213146e343c5224adf806202941754add86960d3451e89ab14752b6e0358145041e1984560834f06a228dc520827f14892b5e1dd8a2895ab05245164acf869e2ffa543c15b0a4e1264543841a959b06dc5174acb85ee10a451f4ac980d608442b24ac798a606aa562c209041e28d466d8a3295870d94293842908312afe0ef8a32957b00ec55d453f8b2e14fa55dc0c900bd2ae617b895e956f077c1184ab5980e28ea0f6c0a5044607b411c4ab380d6344a558ca33155f35d45154aad92be2aae067821705ee07e231bc1df0c6d2aa61978a38954f082402a8dc4954b28fc229820915461b3c1168061069a0d441a78a3b148a290402d8a2d01ae165c51b8a8d14512a8e000800b1a612a86036834b00c118d665e895e8773083422b834d077218d425743b9841a033c1dc823108ae0bd431584a509190ee610683b90b5d17be51a820d019e0bdc0fc8a31036e28d45508a4305ee08340678a2f0076017c2a783b98bde0ee2550c20d019e0bdc0fc81bf14612a7e23082b106b60b7a4d8cd6313ad0c2e18580f68f7b09f403f813e8f771ecc3fc82830fb11cee39d8797051a1ef239dc28b050a1e42396c7bb0e421cb4146873a8f7726c439582830e691e563ca87ba953b2fa43d94a1384f2284a54dc887054622224fac3f5068117ee06485fb13e92a661588d78952f25744a5846112290ede0b983b6929b2a5c22c845b12992a5e48b84571219296e0258a5a952b189c17a8a9386022232008c01105b1284e606815704e125ee17b82ef1425006e00d803105951b56277897a8d9f346c36786d50db52a465f48c1d17cd1b5624286d4942f285c1474a8f89b6137c23b40f589060be407a40a98152027411c4a8b945e113451c4a8788320f8c1f04a858b0e17dc1914a8380ea01cc2514a818906293253fc42918010c161828ce50761293627d843b149929f66b68d2b068529ee13c81ef043a09dc0ab80b894ef124c6034627912a189c4ab426b995609aa534c2f705fa29a253ac2f711f529ce193849c94e3120424a4a6994d2252a313c2f7129513263c4878288a3189c70284c908a129be06480c71259092e0b98179049529b62778c810ca529ae24a889494d3250c0268a5a94cf085c104893294cb05cc531c209035129860e288948f0b33a403147118f0a03b43884a5f8192271a52ec4ef1389296e2728cac94b313944174a5789ca295641384851059294e286850f19d502ae28684d3015626fc2094a03819e280a528c43b093d293e21d84b5093d293625a84769497031c65d41f7865607da4dac1591369292627d84b508f1291e01880290046006c13d8762941f283c65d451787f6145a511c28d0482099250fc215035507e61ad81f8943b02f402f4a1b86c20ba22e4cbe70506172250bcdf31b99284607080fa8217038408541838306076a090c15704de04820b4c14502d1283e660822e941b116c09b4a07856a0d4c16d42678482099a502c1590239280e1068bf280f7083c03d4a0188a605cc0d449ab86ce0aec17543b58bd20b6c006c00d002631d212ec05300aa097203dc3b500f50e5e636853b072e26aa4ffc3e3080e0f724fec0c71bf2017a4fdc38f13f319b4221863893ef062431c49f586960dea4f9c04d0339131e263851a93e3013415c49a589e626922e3c0510b8d27be03982210171050e06e8143021506160ed8185093927b65b28b6107762bb24efc9df0bb116f62de8c2890730a0441c49eb818e017a4f4cc9d17d5279e062826d007205b24f2c1e7088e06524f1c43b1aad27866f9898093bf172c4eb49dd865635224edc105194d27660768c1e93af08fc1334169818a05a4642805e93ab0bcc5e849d38b9609924e8c241050609624e7c2791aa927366ab81d50d41109610684249337022c4cd499787d2265a056c2790159010606080409397014c633409b80a6026a4e4c1451355271e17e803d00bd10ae21582f708d618fc00880031a2d10ce29883e30865271664f850087d714c41f54433880e10ca4e1c49f048612024e0c06f00ea0d124dfc07100ea0f824dec4d909b603a200fc27b014e02a414f801e937716042a849a38d8e0e7c4d180328f771eec40049b983be0a92262c4c50a3526de0ef8d0c857301d415c49b582b609ca4d9c28304cd26c614582850e3d26be1428266935b086410f849e85730ae401949ab81b603ea2ddc5bb049526160508984879b172c32083cd04cd26a62798d64934f0eec70447bb8fc20a0c3dd4981850a0a9a33ec9810cfa20824d2c653190e35924d1c11301d11e6e2748db118591e563ca879a9343086c23c499f8072017a4b1c4e912c5267602a8ce28f371f04146879a8f2b0a2c142879493370fd41a2499989d213bc3dc4789890a1e224cbc11707c1265624a81c893270fbc13d85a693230adc1734487890e21c24c7c21d053d262e223866c93130a2c15249878eaa06443c54985814a106a4c1c27b052a043c139498187220e5440e497f87120e0c05c42c385860eca2d0cc970b4219924bec20d188d19b6277866c8c1f183c2db463189f208f4318497b847a334a4bcc4f1072a100c64c851a92ef021c0844975847a13e431949738202))) (q (ReplayFast.packedGroup 6 0x11ac2aa895f159a28c42318a3506120c445428a38950f0d44543446382da118c10d8a89150d2b364af80f908d615542be8c4f05da02445668b03146a024c2314b0385da02440d3c1a700bd2b364f581a7800a069a07cca2915de28a406c80f888c728a40298091005e118c10d821d043228c451b8a3302a201ac5668565019234a451f44639452024406c802f0042009c0b688990172190c05d8a3f12be28b40a280f9139611ac03480010aaa28ac02f80e501ce0bb4180846314852c060dd8a30950f2a1c5224acd8b3a337409a4a859a82290a2f7c5830b3a05dc2c3c253034d14f6010802702da02ec06480b906ca28fa23ac35b12be17bc17b81bd0a7a115c521446f88de11d42714205837228ba048ca29004e0814010816d150a29140168587036612dc05c84b5159a28ec06c809115f305b42138a41083210a40dd80d6812308145428a45005a161c0d9846914862b3451d809108d6155456fc95f05f232f2566c587150e2a145224a87805e2b32542cadf0b0d0ec61d88a3c8b0f28c41078a33042a28dc57c826f150a085c522816d0b0e29042938a870746106a2c3ca31041e28cc10b8a45093228f410a8a3715f209bc5158261013203641e783b10b0e17dc1904af9946205b41028215052e28da542ca31042a28dc102816d15f20a8410b8a4506d628f41b78a3b056a0dc4520820f1466085451b809901b209841378a2b079e2a141d84af9842e12ec5224ac5842e29140b6836515892b3e0a48ace87ff116410b81a90b4617f42ea83fe82e328a42298171035e28c20b8caef019205c410b8af900d628cc0bf8a2f12be2bfe0d48afd98b6153c65d4af9842e0d44064817118e92bbe0a28a2c8423085c1dd846104212a261a8835b06ae28fc51d8a3d00ea190a2e4c21f191910ae2d18c5b0bd6153c16d800700c505d6627813482db257c215816d147e05d451d80b505fa2a22215c95f145a05b451f80c915f2290465e85590bfa0cfa064c0c912bd0dd6035806d15f628ca0baca2902da28fc1a681751462050451680cd06ea0eec520815b02b228dc5158d85042a094c03489ca86eb05b451f8a2d069a0334215895e8577094c08f416d82da257a07bc35901ee28ea0b6c175146201540a083751486172451b815702b628b45148a2b1b0a2904062806902da0aec51d80f7038e03f451a8a3904122b9e01e8c6081ef0d741aa8a4501ee28f215dc5c9146e055c5158069145a03140ad8a41145236141ba8a4302ea28c40a083590776109c4ce846b146a155465d8ae682db0bb418a830f147228ec01e816d084d03de15d80f68b9328a40ba8a3104a608541ba8a43145a03145468d250b912b9e0e18a2e8b9328bc0e18a3486eb0dd41dac0c514590dd65778175146205042e48a3b08b60be41da8215146e0dd462a8cbc8b930c3457e8a3d15f2290457780b50b92324c54445c980da05d45188055028202d4050854f0aaa154c2ba857f1b46164c20b820f041228dc0ab8ae7145a28a4515838b1b0a0f3c20e810d0b9205ba57ec30d057602d41714aef81262be45208355147a2bbc17f8aa895df024c57c8a4106b228ec577854f06aa28f402f803d15512be60ba8a310282056c57c4af7958228da577cc5b013205d45188af708a606ac5148253146e056c520835515dd2bee24c8a3c95ef024c0ba8a3102822bdc57cca37158228a257bc15b14820d5457ac9ab14792b8e1868d6c955b031c4af417595c62bd42ba814102ae0dd45148d8514762ab407d8a4502ea0b3a1bac14102ae056c5148d8506ea290257ac54f12be2bd452181bd037228d45258a2e95eb2b2405a80c71a8232f451c82f915e7351c51d4ae782ae2b9c5144af186b60d441ab8a3b147e2bbe51e8aed861a301a575c3bb05b92ab65718aad14592b8e5718a2c95d306fc5214aad82b629041ae8157145601a40a080b512be031456f8aac95cf31345154ae592be28dc151820b018a06dc517803b141e077c5198bf517ca28ec22984991a8a28f2571c95f018a28dc0dd8a35067a16cc0db855315c332ec5174aad934e2ab451d4adf841a2b260dd8a34955b01a465b803d1513351c51c453f98ea12ce3128005151106b602d86cf0172361c1028227043a28cc5188a3502ee06b40d485a30baa34521ffc21706920db41b083670966290451f8a3d0602032455083ff06fd05d60c08a3302fa28bc0148023155a11cc0ba853f14752ab60c08a3302fa28bc018802900462ab451d83bb1482165c0ad8ac91586035a566c473155b0dbc17540af85f20264048820500b21b3c15a8aad08a62f940578a33145e081c01d8a3500be153c2f082d914520eec564859714812ab60488d4500762b32159c34b05660c7a545c1bd1469097e17682ff05ca0adc51c41ad8d9e116c22c8a3b19962912007c15100a6094c12f85651906167400781ac84bf00240058df68427089c5568a30842306b42bd8ddc82eb257c2398a3b08d2290c05d803b05f2017c2a785a502ea35ec51a417581aa28fc0ba834d06a228ec2398a4482eb28b406a8a3f0076114c03581751476097c5458211042628dc5228a2907762b7613f8a4095b710740b74a8b8cc228a20bac0d5147e029401d846d14860c0455d84530312153c2ab8c5b0c5a05d4518846d14860c042468d47151505d60ba820f03512b2606a8a3f15ba) (q (ReplayFast.packedGroup 6 0x9e0108007146228a404880d90456089451b8a3302a2094c6774021800e28c407c8a4100c228ec0b6802101922ab40f68a3f146a02dc2148311043e08642098a451466118409a8b89005900865148aef000e28c40308a3b004e28dc010821d044608ac51a8a33148a01ac0bb87408043069c1ba80211489069e5148027146e018451d8053012215942a981a7000e28c40748a2b01222acc6ba8a32834f0b5c31a402780c228ec51480071462014c0488253004e29141ba85650aa616740d582d7034e257a0d5c091000e319451840278356001c5188061147602442308c650043018451d80071462118425480f9148203a45158021004e05b4035806d0da628cc51e836907b202e44c2849b0acd06ae0038a3101f229040748a2b00c228ec0b680b7035601ac0368a33147a08941ec8a450836126c23085670da506ae0038a311452014c04885650b3a06ac5228225189628ca0d5c0611476024423081aa800f03e45208007044228cc0358091043628d45568a2900a6089c51b81510ad617dc01686250b1a02dc0b68a2d0546054456d8412805b03a4515806114760f2c1ec83351479001e4af8061147628a413180f9148207b4048802d05422bbc00342a180c228ec17b80f9148203a4515816d00da000451e805f06d20f642ac84130bfa10741bc400780a615ac65b85eb000e06cc229863a84c703e452081ed01d228ac0308a3b1452014c048816d147e0d8c51681450852104c1e583d9147a01b415a8cb30be20c8a108caa9147907b6010802702da02ec06480b906c628fa07cc0f9146228a40a9806114760eec04881bb146a2ab40db81ed12be28bc01d805f0ab2118c2e385eb08a615ca0f6c1bf14860be44af40f9945a018451d80f9148a1184514809103da03144af41ed82a60eec00640f981f228d4514815300c228ec1dd809101b2087c29e837518d50436230800c81f32ab4514815300c228ec1dd8091001a11845228375145202440a9806114760eec06c8c6a801b17a400682de81d3043407c8a4501d228c4514814b00d2018451d809101b20084013816d043e14f40f680b901aa28fc1a689a713962b3452041ed81f22914514814b00d2018451d805301220d241b5837106ca15ac51e8a41147e17ac15a83bb15720b62086ca35155a28a40a5809100d2014c1088cb318d203a451881ed04a628dc0868263146603a45188177012205b467b426380c228ec51480f9148a28d408681ed01d228c41298a3704fe29041dd8aad029602440348053042215ac30d8cb30b0203641318515080a0f3c57d426382da0a8424c82610761084651480e9146207b41298a37146a043407c8a4500c228ec0b683591482149c14f41ed946a03a45188a2912be18f4516412d9a1e2902086caad01f229140748a311452052c0308a3b012203640b6822b044a28dc519825304c617bc0f6810d06b20d341e58a41147e12f42148c8a81f303a45188a290296018451d809108c20d6c07c812d146a2ab41758253150e28da096c0f9016e018451d80e9146228a40a580d902da086410e8a33146e05dc131825304220cc41758a410b3603242c08a3f025a043207cc061147603a4518846114520364010802702da0ef405d80c901f202e451f825306c60d7c51b8a41147a33d418243bd80c228ec1ad80e9146228a40a5806900a602442b48c4f007e12cc4af42eb80c228ec1ad8a290296024403480e91462118463240f980c228ec51480d90042009c0b680bb019202e451f836306be29041de8a3c81d300b407480f9155a28d410d81b281f303a41758a29029601a40308a3b012203e452281bf1486257c22b8cc681f303a401680f885d7018451d802d06b6291407cc229036503a6080806101f206fc07440f988ea28fc08080f9044e0bac514814b00d2018451d805301220364010802702da11a41b28a4301722b7c2a785750c4a0d6457c8527148111d608080f9044e0bac2298a29029601a40308a3b00a602441a684750ad629142f5846914860bd4237caeb15b90bae0308aad0a7a28d40de80e881f303e457441ed945201a40a580d90122272a07cc10100c228ec010802702da120c074822901f20d241a680b9147e03545168ae5146903e60308101090603a4114853d08a628a40a5806900c228ec0488cc712bd03a64de8a8f08ee137407440619452014c4e3889905d6018451880f91456052c048806903da15a430c8473148a114c25741ed85d6018451881b10042009c0b680bb019202e41b08a3e81f30394073846e80c328a4577802f004e28a407c8253146e02441758453138e257c543816d154e28d43218a3f01922acc5198d75145601a463a806102e60bb451781ed05c52a9e4af89c705d6114c048802f155a2a9c1b782e305da2a8c0304aa781222ab44e382eb08a62acc5198a2901f2094c51b8a45154e01a45574a87843a088c51a8a33155a2aca4e3c0f91452271c51f8351069e29145208a8714622b361298a8584fe28da4e3c02f069234a2188ca290042009c0b68c0501aa28dc66c825314610bae017831105d5118e0488be5146601ac2e3431186c228fc0648a2900a60d241b68a4102a602441b38a3d00da18942a7802f05ce0c2451c89c712bd03e607c836d148228a41a4815306c228fc06480d901220d9c51e806d139503e601782e301f2) (ReplayFast.packedGroup 6 0x28e2048c00f00ca28ec02d836102da00a436780b904560322007c0651476257c0018aad0122114c20a8a39007a2cac049806514760d84048845305ca0abc0078a3d001a0c7a048c00f147a019451d836102da016c06c80c91b0e28cc0478a3102ee00340018209000e17942cd8c690be2074413083210796041c04840d9801e28f403680d90006023c5188209155a003c51e806d12be014400680651476114c20a8ae7147103660068003011e28c4104895f155a014429f40c9819228da049c065061a28ea007c06514762b8c047853500ca2ad2006ca2900ca28ec02d800312be05b45788a45001e29041a78355147e28f4638800d1459003e5788a451452019451d817b1472024c0078a3e8127257c01e809700ca28ec001808f14620d2c17e8abb147a153c07f89aa80cb024c0328a3f0006023c518820912be2ab451480d908a6037c522802904320d64074c00f1481037e4af8003011e28c45148065147e082455681f906b6043417683bb14fe290206cc003011e28c4104895f155a014406c8a4508c20d6c369853e81b3019451f8003011e28c4104895f0052116c62e8a3d093228cc2f28c5b0a9e350455440658006023c518820912be2ab455582f7069a291409b845301b228cc51480df01f2019206fc15101d228da06cc08f1462257c0018209069a2ab417b813708a62aac52280d9146e037c51480e982a604b206fc08f146201ac1a6895f05ee000c1048aad00cb014403240d9811e28c4035834d12be0bdc0018209155a014403280c982a228a204cc03b00be153c2d28d7a811f023c1108a3300062ab40db8d37145d023e02c816d013228fc6388a3d0192023c51d40c9813228fc02c816d06c202e401586cf148611b41878d2a811f026451f80590006257c0b6808f14820d8c05c86cf148600a452280d905da032206cc6cf0052291452183630006257c1c58acb019303a4102408f813228fc001895f011e0be45218029148a2b541068aad12be01446a5854f03722b82047c099147e01640018aad0192290c0148a45041a257c0478cde8193000c4af816d0d9e02e41b28a4508ae083456a8c5c81330164001822d02da06fc52186cf017206ac4af8a430006026451d847306da0d9c5228a41147a2b540d3409988a6257c1808003155a0ee4522836b0421000e51a80df1602000c367816d08b2116c5228a3b043e25aa001c95f0192016402d8a29076a28c451d82f900061a6c1298a37038228bc0b9803b00be153c2f08c5b026a06a4522809908dd000e06480d900b60164241847b12be28ec17c8a2904fe29041ac800315d503664af805914620ed45148589146d03261098a450d9e120c4af816d04be0324518847b029e158405c8a3301b2087403585e5146e167462d854f197a257c17f8a3902f62bc420b8a408193097c1098a450d9e257c0b68cd9019228ec0da8a2f076a098a064c34904361b3c003816d0c860b8451f80c9006a05c460440c992be086c367816d0c8628fc18080c919922aea12fc25f1601098e4af82f900760d246a2805f147a153c1b485e114822b5c16e425f842629144af816d042e053c2b08a3301b2179462d854f04be28ec1ad821884bf257c12f895f00be00f467c8a38829f085c367895f02da02dc1a480d9043228ec321836d06ce28fc5208a3d06022a841ff814f02aa05dc5158a37146609bc6cc8173145d086617c813684271b3c4af816d004e087c51f80b901920c041b7836b1476084651e8ccf0bd6156431a41ed841a15920d5ca35155a06cc0be8181145e34dc51941a786020144036820d069215320bac17b02ea28e44d5803d0bf628f20bac2ed0602290c2368d76826b316c2f0803f002635e207fc37304122ab402884531546189455283511486119c52240e98076083455681f900be28c42a780590b4a05b41068d7b03f228cc4f78a308053290c06f8a35037e28c40e2895f145e00ec1048a2d155a0c6401480f7147603a402f854f0b4a35ec5148a330cc203e624c806d147903de233849481d3082455680e905ae28a43308cbb001233f2074c17304122ab457f4029805229040078a2881cf0adc18540df838e290a001c2f90bce17ac2358559084e000c03140d9876a257a047c5a501b2023c51940d986ae2a2c5568be500da11b451d80570c4a024e5778a28811f023c5454091824a28aa047cd7b040901860a48da2805b0a8c0b7402986b228ec18780f6804f03542e4400f92be003c5428093012e0164010cac11461003e010816d001e087c6794021800e00a400c802b00ea1b3c51e8a4306a628ec233830f1bd1003e516895f146a0084518800f146e0a8c4af809301322b940db8a43145e11a45078be5157d003e214816d001d00865468a84801f149c1a48418801b08a41158a31151a28da003c89900c228ec0748a2b01ca039c003835b06b20d4c1a68a45148228f451f849709c6148c21480de800f003c07c8a41000e29141ba81ed004228a404880d9145a0514635400780c228ec0038a3108c203e4520800f03da0084514809115de0032007c021000e28c40308a3b145202440168027148a11840078a37043a088c51a8a330426179451f85a30bd6369c54f8210805b02dc0108007146203e45208061147628a406c808f01922ab451f8a350622087c10c80ff148a28cc2be846102e9))))) (q (q (q (ReplayFast.packedGroup 6 0x29c20c1c49d094608940c141318262084450c44138b8a2742202c4a9011d0ffe3f787f107f21fa21ecc85f108620a4301886e87af04144bc43b384f209c21cfc39f07650ef63db87fd05061f721bfc35106fd0ee6190812a86d700a41b58d56876b1e34324883087631f8c38281651019050e0a189bb040d0df65de83bb176d0de65f2849e86eb09e40ea81fe834301cc0d042e9814202d41c542a185d20a8437d436d8d4e21821b4cdc109fd0d7e5f48bef0ad90d5e1a8854c840f00e40628ce080d701ac1038564811b0d0c046834086970e541fc84f4866b09f438a43319b6e36f2192c7690dc604143b24041808231cc2a2432393be0a9a0e7c20f02ee073a190c4b91a7d0c46082860f18510c2e3ad86e901da1e3a175c04d19850ba615086f2833306640cd803285430a84381828d0dd50b863b28c3f0eb90b7e1ae820d0292058c62342dd850a13144d742c3818a162215cc28304cd0ad62f6878a85430a1414186f085231dfc37281650ed509b63e289d90de9099643185210e29098e094898084bf1c3c3c188270c9221aa10fc73b0f75087614289d682fb099c132817d0af6179210dc39508060efa10cc15b1585084e10a858684230bd44bd4205818e32f20f6c3011579076e06a8d2083a30fc416141cd88762922055ca5714b1029e05380aa835b00dc50e41438252050a00fc02b003d06ae1f28d5c834f031c6a2401f8032007a0c3c3e70649060660380fd068505f60a58a1082eb0bc454c417188420f441b9831d13e905be2e2825882db13c41428ca31be6146a0b5c3ed0b4d012e165804b1805053e42c81050e2d019e0338051017a2b4a09bc59b0aba010209ac32b0a12128c25084dd0a3a0f6a096c4b51a7d04ae251849d024b089425f412380d6322208ec1d9030d043611381b280f705dc03d4107851a1cca07fc4470c8103e600780e989ba277206fcdc1185903661428c96819305140b540af8b961844265409f823a048c0ac83da813b3344296400980120274245848910d10276243886a812f00c40ed8225016102460ea82790401023e3298c230ad901b61fc861e80d30fe4425406590a220dc42c405d841e2aca01ac0cb188d00a60ea84a2804300cc21f81d9001f0cac251400d819607b2005c25304da15ec50f400982560df440b4007897e0dac2514003864e34fa000c001001228c40018a3704162b22001c009146206ec0048a3112be00040018a3501ae08341038007148a28cc51d802917ca02bc24184711bde28f2004c001042a28dc10b8a450006027c5628a3f041228d44af8a2d017600245178cbb0ab217f40e38a43060209fc19f8a408013000410481c11469001e000820714660834522820917ea28c2000c0010016000c06b8007147a00245768a3a800f28a41ab8355000d002e00080971452000c05d80a312be05b406a8a89147e29141a7800b148228c413f8af68017002451d895f069e0d445208a4508e605d2004ca29069a0d6c1ac8a3f000f03a4522400194522bbc000800b1462001c0048a35000602ec4af805118c200d401e803b001a28e2003c003000e05b4035806d00d228cc51e8a2b030209bc6ce8c17024a0f5c3de400b800228a40058aef001e28d45148003017602944af80510c4a1594630899d0a9e16740028cbd03520bb416b845305d228ea007c0010012002e0358069156100265148003145a051406a8a3f017602944af80510c4a31842a7803d197a28e417b8af2800328a400180bb12be28dc0a880211592000c05d895f145228dc0a88021145228dc0a8895f00a2000c05d80010c4a153c0048a39001600d401d800d945e05f400180a3013e02744af80070366114c01982b9056e28f40dc8a3b18ba290a005ca29146e05444af8051000602ec0008c608013257c01e800c800328dc514800100160024517800d0a9e316c2c381b71461003600180bb19c2257a004ca37145a257c0348a2b00da28f400480011452054400180bb000e05b4151805d1976049c2a78555023a07342e885750b260984520863f02de0ff4148400380ca28ec048800306da2b54520400380ca28ec001808f146202445148151146e00340b6814b145601c402d81531482165c52281ad1486361c5198209155a003c2ab85b5156e0714517400f801e28fc0328a3b12be000c5568a5f197a28e41768093856e0b8a048c00f147e00340328a3b0006023c518820912be2ab40488a39007a0bf42e38aa300da114c57a4091812628cc039800d00ca28ec02d8003011e28c4104895f155a01440b682b7012215940368a3d06ce02e41128a450192114c55182ed180d03260328a3b00da28f41b3808f1462348c3698459148502460328a3b01220b8c05b816d019228dc06c8515053d0366001808f14620824556895f00a200340328a3b06ce28f4036856b0baa0dbc2588a448193000c0478a3104122ab44af805100ca28ec1b38a3d06da29046d185af067a28b2049c00f147e00340328a3b0006023c518820912be2ab4028816d00d605dc5598da90aca114c2d686190aa6297c51c82b70122379c1728a45016e280c0e884b1050a347c51b409192be003c51f855314be28e403283091475003e00680651476016c001808f146208244af8aad00a205b41b0800f00521b3c05c8225146601ac04885651566154c2298d41082a) (ReplayFast.packedGroup 6 0x1cfa2f1c85d0ba712943a5432d822e0fa41d0832d07c113ce05b85e2812f10f404b416f89e614640b78664883326d420c45d194aa20ba2bec57d10e906161728de71ada02dc0c240a18166028411c45c9994a2152190c4a50f61098e21d832104c516be3aa85ad894a21aa04bc0970b4f0ca425140f5868235b407a42639b2e128a003c007093d04c629284fc800300e401b800081eb03d4098413782e604dc531406584c620f4432840300c9098e41b806900c9087610e8263185104f609e80c28b470e4427b459d81ba01ea2cbc39509ed163614182b9025229720b8c3f902e104ce26c8132899b01743ed439d894a1c8a1bfc0cf06fd086e278821a872f0bb4266437d84f20df20e8c39d03a1038e071839686af08341ab44f580de13d22c3c2f9141913361808a68842f031c50741f9842e07e2262c6d10989120604184cc85270a5414984808b031f6c24287d4827b0af409e457d90da1214439457b8fea12143fd45779082121442345738f6212143da439987321e222b4c79f0ebe19243764567847a1e4a2b1c1570a3d0db62e9836c89d713bc27587ae8a8b32543298790860b03841824119823215141ef84e11369151608c83e0864b0c9417043998a8a20b207ac0f50732282c17d8a148ac3274c331455d81861df201acbe90cae17741af835d0b2226240a480348a7b14f4392454d872a18222a2c6490e2514fe1fe8c2a830f061c20c453d985a195c2ee864d0b960a1406f89b719450db61b6884e830b061425045378142259229ac3db0a1a138a293c41902b20f82235c15b0171118e25287528887129436f4405894a1d5a1f1c3c700f10f563fc85a10fcd0ad623181cc82fb09e44e64163817e1e740be83e302c6002440887e3056a129439e844b080a278a0b1cc9b0c96195c5f685c10bba204435886ad0fc61dc4382828b0ada0a3c25289a91b9a0a941ae815302c625f20bec79d017e0f8c40883d5056a1f8c0be860d101505f6145823d02fa201a1eac3e30f3a02fc30683d50fc50fae13d813887ab202c64d864b17da0a3c2018806827709f404583f5027502fe05f881682fb13cc201839502f902fe05f87c307c61e7414683c3101a168440343cd851a041412cc44b184105f6263844312dd02fe40b88050f860f8c408879d02fa1f0c05f83e30f3a090427487050ee203b461e40bf900a1f0c1f188110f3a02fc12c817d856a3644146824109d2140c3cd864d0c96172c2e089fb02fa203a12cc3d507c502fe3ce8811079a0ad4405839113f10176146824109d20d7c5f4859f0c9a192c32b80bf0292172c2e085dd06ba288c12c8ca3019601721eacc9b0c9a172c61f83d514450f3603c879d09de13fc1f587c3079a0a3440c43cd900a09042778079103202fc40584ff0c9a1804061844507990fae32686110c02200c404839101860af41f5813d87ea04f21f1c07910310ec625b84b901710d9e25b8de506ce34fa1cfc46b1a7d04d6082896080f320441cf852700f213941e188170762201c40689e907c60fe413c81d507e2202c09a851285c712d41714235846a08dc05c42e381620b8c526452b896a1252293cc3307d5148619589688a2b0cac09644638486293a1cfc39f10221f0c23188168a13055c09c439f878601e200bc017073d068600b81a08333005c0cc44f9802e27c2013c017004d13d600b8a7a8997005c52944c5802e1d8a259c017134512c600b897e8937005c2bb4487802e1b1a240c0171b1d02e600b80b88067005c01940d78102035a03cc079100911ee1438d5688eb0594238c96708ea188203cc47100f2204413d8d7107c511d62768d4e88e3201c40b87710a821c12237c4071abd11ae603848080f301e440b446388d61e7203cc07908c61f0a235c7e317d20a0c32686571b1a172c25285dd07622f9c39e82a5039608b46e744638fc61e745f4864d0b96115e15c8be707ab04040e580f8827b09f4045899b027a0c741ea441f8876270a20dc1cb093d0fae40883e3894a1cf203cc805101620443e188170fc601e422488130f3901e640b83910f3a01e427788150a0212d4528864d039614da03cc4eb086e090403c437d83aa1a840144371935a034411c404b80963052156c2ad04de277218bc37108310ab6195800f094210ec68742ab9abe07dc26e812187ce0cac007812107bd046e1f1840709ba135c1ed84970129008600b89dd02360082144c4e3050f005c2b14225896a278a04ac4071af9016e25a8dd480b313941f5404f87ca35a2012c28313722f9a00bc0250d5e005c1e286b4802f1a741128017045a1b5c02786910d96196c0118680809f062434886d70c721a72011c27d1ad5005e36b869d0d7208941e386c3071e13e4355805b17d6193432586550cae180460d86230bba0ea414482bd002e0c6c24181c706fa0efc4f4842102ce0d3427c80250d56013c3378547050e17e200bc059002e008c18c8c33012a06740e44289851205841554225862e1aac112869d17d2195c2ee83c70d860ab433c437d80b60fdc4f6841f06fa2c2a18bc22d0d3a089402c83c717d21b0c32a8623062e07240c486390d210c5e18c83170836192433c441b8d5619c4343816512ce305434442258cf61a5c0768224882f14c429542258d7630d430385bf183e1a7a108ca2709ba357a098c131144227545ec41b98372)) (q (ReplayFast.packedGroup 6 0x91c25c408f83ba08f4145867f134a023c4b785bb028a12a4106835d0196278c3698c4681ff12943a487450882112c0af40e98042013c3678789094a016438d40bf8042013c3678573094a0164393405d80b600842458163009e0cac0d5805d017e07cc1da85ed1a7e12a42b6808f0cc606442dc8620817f013c0d5846e80bb0f040c3405b8042013c24286cf0ff6129439b805984f2075406884b9055a0872027c0e909de008424580bf0906013c02c8a4f025a0ad40e68a4d03960cac02d819f059a017407f810317ce170c4e841038fa21f3423a87d281ff2a4437b405d8fd21fbc1ff854c80b30f141cc404f80b203a42778021091602fc07f8103087604d4027818d050601740a78258831b1f44220844b0f9a057e1ca86d4809f10ec513800f0952072c0af8be7009e17341e28c1913b220c20afc35f0fbd04d63df87ff079a0a343f78a27001e12a40e58464820703a401084850af6133443940e981d2008207fc02101d21c5c37b86ff00bb121402e404f88ae013c51340e9890603a437785730f2612d421d82b5144e016c3d387ab026a1eb2074c48b017e1e643dc8793050a1e9c2d083c70f59016601084830dce1d8427780590f121db43b3815f039a17340cf841280b3008424287610eda1d9c02e878c809f173c25484f4804303a40278059020629b40c4808309de140432685b9094a1a143108745004215743a4402183a20e6c1648020809f040c27785010c9a172c0c6805915b229b411e804f01fe064c2c6866e83271fbc1ca87e8809f040c27785010caa188c326805914da2b640c680e902420f9c2e5818901da08f427784470c820e346af89dd137e0fdc207840d0202102c61585ef0f7e1f9411a8269009e072c30181fc831b016408184ef0a021294536864d031a172c27786ff0dee2f9c1418a5d0a8e032c2d84059820613bc28086570c9a180407481930dce07cc25286950eda1c6c0ea8083055a01643c082a9043b091c0cc4059894a1c6c13c80590c860f8a0f9c4a503561c6a0c9c1030dce13bc280864d0b96057e3b6876708ae187c15c41038ec203a4081815e810709e40ea80910112020c156806f090e131413b82930a3a0c9c2504103894a1bbc3cc8727020609e411287ab0f6a162c32685b90c020eb43d080590f5a059423887a682bf03a43b0879902061eac6eb87930dde04142b38501187a193407685cb0c221e844eb83c3052e17ea081c6ef02420cac3d68dd70c9205943d085f70bbd03a607481030326057c536818901a210120afc0e90206064c27785010c96170411e825d094a195c2ee8bed14da062406884430e6e1a0c0af40d184f207540568091055a01bc0448487098a13cc06841938dce1e3427785010cae17743258bed058a07743b686930d1e057e14789890ada0b7c6e641038f7203a43b086ef0f32326c32686570b721774237810301da1e840d583c30a2d040e126824f0476062421f40e9843a077407482ab09de08f456c85010c9a192c32b85cb17da17042ee82a1020616343ef84ef04ba26242b68dcd051e3044065820906ba057c3528c46820713bc280864d0c96170456c8a6d031a064c3df87ff0b9607cc11e84ef051a106c5118c3f101e096c21a81cf0206190407185a8854313bc28086570bba19342e58a6d05421bfc15382a501961bdc69b8be6855703a43cc86ef0f261ee42d38c9a81d310bc280864d0b961d84074863b0ece0ae430f86e681d31dbc3b282e1064a106c08080e8843b0aac280864d0cae16e42e585dd0bf2129410e8ad90e6e18f436f858d0cba1cd231ec457083d087639586dd0e42087438f45f98556140432685cb0ec218f419287670bf20ae231ec5cb0bde18ee22b87668abb0e544c54325864a1dba274c1d50bd1112611e843706950aae27484ef0555037e281864d0892112c300863d0aba037c31d4399890a0e62276c32b025a17b21dac3b50e2d0e7627684ef07390b16252871a8557129439541ab865600a41be84dd0555061e195839b058a06ac4ee8159030d19be3e883950f99197664d864d094a13a438d874914da08f42238641072a1d1228bcc9b0c962fb4326861109d21eac37787ad0a2e0fec254851b050205f43d389db0f25190e3be896d0ee9106e64d864d0b96370c51184a9083512e60ea89e3097217a22b3c23f0acd0476122811c8b4f193432b85b90b96177410e44f58cd215b221fc9cf0cba02b21d6c0ed049e113c1d6411d887e0472156c43d0b4d038e02980e2819b033456742ab855a0aaa068c0d109e918fe038807507bd168e21b85a289670764259463d90b2030c418463b8fa2030c3e346358e7e030c3a4455d8aba1dd2310c73f13b21b7a30fc1050ef9186e1358d0a832b083c0ca460f82b202e21cfc43b073d181e19380b88c07020c19b84a10a3b12f425d80b8882f0cac1f389dd07be137428e8a26852f276c3d3405b8a6212d4528805b082e074c14b45e78bce209a2fdc7d30fe20a0c3d6440b8fa61fc44d987ac852f102c14b45f988861294082874887a30f445f085eb8722206a237c4a50e4d107e3ea84a50e61090627d84b51a7e17ac53b841e826709041418db28243101c08d846f024204ca2f7c5ef0e6d17de1fb81aa8bdf12943fa45ed894a12143a945eb8876127c12184788bd309c414f827784e2055c13b45e7894a) (q (ReplayFast.packedGroup 6 0x3c3d8807902e2133c09884e70a62003c3fa8beb0cae177432585c10c9a172c31c838d066a2fe420f8195952200940ca89d0866b01e40b5c00f04bd01e62d7839d02e213ec4388079085a0024424813107da0664267816b05ae0cd40768ad0873b0f1c09842b989ee16dc3294171857213ec0b888710262025441087a3103a1ddc41484370b2e16dc32c42b9826202540b8867d09ce1ddc3d1823d104220a427d8871086e18cc2e68531099e0d2c3e483990e0e041415c87e487330fbc5fd4171801e209a098c4fb09ce04c4007817110461f94281864d0c9619542dc86110b82188c1cc879f104a206c60f865300860e7440f83f912ce329c2cb83950c1204a422f89d0873304c40b8800f0ee505c6098800f09ce0e641c885030c9a195430086110c460ea415e885d108205c412f4399873a214a098c39d02610d2e26b84db073104c633e878b09f621c427384d7105e218c36d87b7109221ac42b823d086e0fe44ba86311b960d2c69386130c0a0af40b1831d194e30d424e81010a72148c08c8130873b135c26c8a270a46357a1ccc9cf0a4a355a0c0c4fb03010e36077847e8653054c1944111820a04421c4c56d051e0d74145823d0bba16fc2a582a5054e194c60880cb02920d1a163c0ed056500561638014806b0b1c01a4383858e34121b8c2c70d310036163800c86db0b1c65b40cd858e03321abc2c706ad038e16380e286d30b1c2e34347858e28921a2c2c713390cc61638dda865b0b1c6f64329858e31aa04dc2c701350c96163856a863f0b1c3124317858e1592188c2c70a750b8e1638c4685c30b1c33042df858e312209ac1351a190b2e30589da8593215c007885283c307840f281e91231078647981e111e905761b1860e826313f428e813102b9034604180d0858f1b6400786cc84eb35840ea824704ea0a5414941358b9e04d2162c2c5066e13e404842c583aa0df40d585630941017603a805c849b0cac1268d5e85670cc460f400380060b8a12cc4ef106909060a38240829709f412c410b8296042a001c4b700050aae0768391020a0c4441c89b0827b1804308813c855309e427442a1982a034c1d7412190ea0a143fe4095880e02540478120812b02546df84330712147208dc31909290256203811b0a62025429784d913fe35d424f429792960bcc4a140d78172126c06b42938a3a11ea146c51309aa09c213bc80110ce059438c426b879e0acc21042698f16098e0078782833b1924384413d872204f200ec031003a067212dc4c90f150266063809884b302140ff424f85161b12126c527082104a606e81290b1e15e2120c0cb19e108760f4861a835b06b40f4826a83fb0d5418f41f7917a144a08ac115074627720f9c5390f1507663ca800f043d00fe1148be5000d004e1b1846a800b0d6c230842b007e004c002878505b5058e0b1881683af278406c416d87fa05b2083c1070e5100060008ce083270d640c941cd8fea1c3c0b2885c831b06341b688448357358426f80288333301c50d89910681064e06382090b0d00462ba85e107760d640088426831b0db42e44181896a0e7a0bfc365097d057e1b2812a829f158428c41358cd2325a088cdab194d040e21e8113050e0664042809081ff0b1c04383ae81bf301c0c0834480570d9c1714019803200ac16589c0817f09ec1fa814e80b725dc165404b8b96016a007c0211866003a019c19d02fe33ea007c00f0042037c08183c306560b44088804b07060e2407f843b006634fc05f8409076103fe007802102c6122c24a82e70786012c1c182d1065603fc218842904f6357c04784d909ba12c404e83b880970cac0254111865a025a019cd1b07ea09040968a4f04f6044419481d912ee00ca081c00f0786037c0b1848b1bae13fc3268601026903fe4bb898d059603a64a5894305e6225206fc3c7001f0084619800e80bb0ca4019400f8042017424185ed0876037c276832b144e003c0748263048607241b881db0ce5037e010805d0916058c2f6843b078a1b3c1fa80df04f603fa06fc05d1bae17b412080de80bb0084619805c81ff04e40878109010203fa074c27b02061374074405d80ba14143258bed094a17bc23784050ba61af43a2405d804230cc01083f500ba0f146d781d10306057c52782410966061e13d8976830713941cd852106560b244ee8d5f022a0a1c51385230305057e02e83c502c61294162846f0ba6118c3a484490e8904d6252874912da1cfa02ec0211866141432685cb0042017409a85ef0c7a11ba09ac3f504f604d4328810280bb1414325802100ba057c25282c508de118c39f85a30e91057e13d83f51a3610ec25a814f92ee04440584135822e105a02ec5050c9a0e7402e4119870e0d1a088c113027103d624a80f4816302c424f81d9006503fe1d880fe82070cac4cb40ff893e12740eb860681d30fd41958a2703ee046418b405d894a107c162860100b902fe1958a27011e0ec4095408f87ea0cac08883de80bb0da4227863480b725cc4eb404f8a3a29ca010c04f00b60174047802113ee020a010c08f00ba008424581630cb61b7c3a28541078a1cfa047c021009e016c3c4822505890176010804f00b615cc25282250e4d016e010804f090a1b3c4cc805b00ba02fc074823d01fe09e40ea80d1055a062432985b70b820974047857d0332) (ReplayFast.packedGroup 6 0x21da027c1c51116250c027807789a2133c2418009036e11e2027c1b71192001c493890b041201440638589116e239c49a820704fe153c4a08c0700c224f2017c4e5060e32b2013c209158e27aa00cc30f01ed001e003801902c600bc027802706de024c445850d013a037c06a81bb11061afc1578d9b08a6070444088791a4221ec02381ef01b601ec442404f837600bc241800709a2133c042402f8032021a013c0270032001c268849d14d600640038c07111a058c17a8081065e2242013c1c7014a19aa00cc0070a1a1344267804f033200640dd8ce68033001c0b1807705fe013c603850d01be296c1a08d09005e134c013899b00320d8411a84d503de284c04f81f501520abc0cc84530a1e141c07b8473122a07dc46e859d124501de0278007180e143406f8a5b0682342401784d3004e266c00c8361046a13540f78a13013e07d405482af0332114c058891b116e235c23980dd00f6242a013c04f000e301c28680df14b60d0403b80268163013c052c007180e3562027c1c7009e001c0b18063014a189c19d861b11550296003804f02c60c0417c89470676186c4524063811e0a5a027c00702c6134426784e503ba013c00e8677038606d436082e70129013e0ee804f00c6009e00380a51436071c01340a9807a00ec47c40a5800e058c0e380a180e60cec04ac0e9011f0254040c2f105f2222a039c8ab114a0be443b40638102013c031800702c601cc448894705f2071c4ab4081809e018c003816300e6071c54a4073800e14346038a5b0681018e00381630a1a229c06f88a505ee21da027c06300ee0774003850d009e020403980df011d027617f82fb1121023e0b18a93128d01ce0038163011e01cc04ac93b05fe2232047c0070a1a037a040c04f00ee001c28681c701be252a027c077000e058c28682cd010202f417c82f305ee023c31388ff037a0d0c65d854f18b61264027408f838e01cc4a140818102021e0e388948103001c0b182f51122001c0b182f1111601ce268832f03b61272031c077000e058c28680df00c601cc17c8080810b11f40044081910a0794440407380e607940e3892280e7071c481406391f6079448e4019800e13942868018800f0214003404f922202046f58958800f071c003404b8a1a143c283889511de22ac16a812f03ed001e02584cf06ce02d405280b70a1a134411c8381009e001c19381ef0685012e1e3804b09ca1344031800f135a132c12f4063809608d42d7404b85da08b4286850f09ca134c0dd81c100c60a040ad815707ba01cc032805b052a0b2404387eb0f521dec40e883f0f9e156c38582a500961762043c4e500b60a5428684cf0a1e141c1fc878110461f4c15585090e1901ce0ad815705da23b4466889312b6244c48088db018a32fc01d81730a9e15442ab8c8f0afe1654316825104aa0254272805b001e0a640cb82610af23242031c50d09aa143c272808700c6016c4cc800f0a06193432586570b72172c2e085dd011e24dc62089b502b220ac3c3813900e5023e26a850f043e10644498913119a0b0c4764063810e133c26a850f0a0e023c29689b502b2027403188811186237c16188f080c7018c43d887d076e220a031c03b00c6153c62d80a9119e231410a8173023e34cc0d480a11196114c2268cf9119102a601d80630a9e316c15d88e1122a23440628c8f089602863eb82830fed0276444893911ca23dc65f85570c5a02562258490811f139426a850f011e26d40ac84110f2a0f2c444893911ca235447b814308960f62047c9371126244c480803b02e6018c2a788cd18b6084a043c4cf0a0e134c1fb852d1abe0192013c0a10152134426780d5004e268411c408589a22a0a040c91112b211844a3407f83a626b40ff4079818207a411740738042192421c80730a8a1bb437e8043032901ce136830a80b705ac02d83f507d601cc0c3805a80e7016c0878113022e04040388095001e01bc1438073031202c428e8033063a0f2408c82c9057a098c31c855f0f3d01ce04a805b00de01c40898287021e02c425e84bb096a1474039811d0376035c1e44073810201740d98dc903b60e1c4ca406f83aa09ec037820106ea08dc0cd8073035601d413a407383aa09ec037820103360dd411b807100e501be13d806f00fe021413a80738226043c149405b812a003c05f80790656145408a84eb0a061954311805b07ee1034047809d093a128426e84df09a201cc144808701fe0e2c339409d881a103c25e80b9034201c407c408f801e0cac04082a10ce60af41b983870842002441185491075016e19583e900f218fc6af8211011e0e8404e851d0a1602041508673070e016a05fcc33001e04c424182b509d615cc2e884c90b020b2428182b30c72193432586570bde03bc05f409582d630cc04a40bf8b9617042ee8194812b025405f813184c6003c3ea874f0f621fd40f38a6c817f098c24182b50b02003c2b9874f071a1fd204ac16b04f60b444c984d509a2260c05f8d3b0102147203cc269099e04c403c81710a620254273833503ba2ff41a58021033a0e743f68797058e1bf21cec02117d6150432586ed0dea129c2e08a910b4a073c4e8419d8042067219ac4cf026201e40b8853109f6003c19a87430f4a1f9c1ce870901da15dc56c439d97f21f2c1c6c63903cf079c548433580f2)))) (q (q (ReplayFast.packedGroup 6 0x7e448a82270026034c02581e911550046186831912960c4c4a182b105da256c1ac82d90776233a006c01102c6002c002800709ca003424a81c9021a00c400d8d2b00c5003600c802700220014229802d000e06fc00688f511c624cc48388c706ba299c170400d80a2031c01988df120a23c40a4835d001a32bc196403380660d741aa891712aa04dc19988ac8067031c01988e11182054c1a34033818e05241a38917118a0834170402d800e24c448188ef12ba08341ae82e1119d0066019802700160044002802d06ca340c00c846906ca340c229822b09aa143c14c829f04c217a41378141093200dc01e88fb11d224344a2835506e100f60638359007a230c1a388c4807b0d641dd8345121e0c144684037800e24a446388d3060a24aa019c02707ee133c283852900220014295802d86ca058c003893112060724016806306760874455402d88e60b3c01882e4804f002c00880050a1e1394016802700b600cc1b18429071612042d7403382c6001c267850712b62404294892f092a006423484531292244c179813712820cec454402d8016001400380a3016e088c113838b039210a424a8901125e244c49084530c6d009e003802712b624044978495037e114c4898a6518b6153c525402782b60a7a008c89510fe009c2148893037e052444a849508a600144408007110e220c09b837110ee0d54199888e8017002c44a8319000a22044448007110e0044229887f028e0074441813706e221dc1a480d306660e2c447842906aa224a00ec1bf1129002e0088453000e1344267801d00160bb41868313063211f44a5894312620ac40638d350a9e155c2f085b505b6281c1ac895312b601d401e88ee8017002c00e8007126224e410588ef054607ac10b400b803a00442298027083a10a40df80450016031c525854f0aaa316c2c98a651226238448481550059002e003892511c6241c00588c6804f13941e4401d8022001448188f70632058c00e88fb05e623e4197833b11fa226c1a988c3000e23d4105815100cd007600388f5018e11b4478858911850046008811b12720e14286819911de225400289030076252c00e80328023141c26780270a5a0014003850f006e080c1998010806f141c26780270a5a0014286850f006e01dc146812500f20bb418c8007112a24c4481893912b62574063803b041605541ae836880f3009c00280070716125405d80d3112a24c4481893912b622ac4ae80510076082c0aa81e90a2101de01b8507099e009c29684d10256025c197807702c612540c280e880ef134428384cf004e14b401b812b0666001400382ed063222544988903035a22aa027c8770132227a023c007039100de0138005000e0d241b0838102c6125405088951262240c49c895b006e03040f48051041605542cc402789a22a0c003811b126222540028903018e24e4013802f11de00cc02385570b6a00f40e4404780be0bb46bb403d800e24c449c82a304161354287814d080201e449181dd1156088412180d302ba09ca019c147000e24c410580c71296018c02f83690aae0d6c1a985b512ba254c0a68499124500be054888b008e2202013c415004e0c5424a4027800a240c49c894b003b225401d80071262082c4778147003a0d4c1978952803b22540038931018e0db2002c00709a2133c002804d005e0cbc0e281b708fa00cc0ee803d1296254c44a8931122a015c1a980c70412007449c88ef028e0a8c16f401d800a07140db84cf09a20134017847d003a21c4013832f0066128c01e889503e222ac48a8007126208244a5895306a6343c4ad88ef0292019a01ec3130011009e4a68a96803b00140db84cf038a1344026802f08fa0cbc272805b002313440af849c800b1344267801d000a120c0db8011004e01ec2b94027800a00440db801d0312120c26884cf061a11f431c825a802306dc008803d000a120c00e82ed09a2133c186847d04b602ac07687b7009e1302008c1b7000a0074013848305da001c483890b1106231448482050a9e1784040830d121a00440ba89131a1e245a013c03d000a120c00e84d1099e01dc03d8007118e082443d803905da0c34465845b1a6621c401381791b65020626884cf00f501de0028483003a1344267807700f70c3423e4077807a001400e82ed0312139412d80ab061a0f1c03b8871108e016c007857d0b42216a03bc45b08aa223449d88e9074e0ae44f3403d836e00f4022404f800e013c46388e30586241a027c0c7040a15542c98241118216244704045800e21e445988b1116a0c0c457403d90f200f40db801d05da001c0228d0f061a22e445988b1117e031c0fc4045800a06dc00e8007061a22e445988b1032622ea01ec005003a0c34241803c800b0074186801d05da1434287850714c207140fb88cf129600f400281b7122900160038931018e267c2a7801112b615d406d8005072625746878938807b134426788d8803b058c0e28095038a013c00e8895038a134426781b7007a11e46b6849c807b00f446780071262245410480c700a2162467088ef1272153c0a2827f063e256c1aa8c0712a50076027836102c6143c27282ff001201dc0db8453110621ec43c887f01b6002c0a2888904560074174838b053e034c02d810914b20b04388401d808a107435f82af003a01ec03e888503e2) (q (ReplayFast.packedGroup 6 0x171464d8459101e096a003c28b09de0f1c0b184890536197c4e284ad0956052406580210d9209a417181eb14d9001601081cd0b210006000800500160044009801b0412001c5378051197a153c2ab85530b6a08c4190801d11d60cf40168019004d00b6475820900c205244a7831706ba256424c81e3123d0076000800500160044009801b000e29bc65e85590bfa0074016834f06f500b60038a6f041232f42ab85b504620c840038a6f041232f42ab85b5046208cc2728a17004e016c6c94027800e29bc1048cbd0aae16d42d68230803b001c002801314de000400580110036082465e85570b6a08c402880cd067a0c840038005002629bc000800b0022006c1048cbd0aae16d411885ad003309a40038005002629bc000800b0022006c1048cbd0aae16d4118823302c6139402d8019031206440e4864510d90066272805b04d225bc536886d090a006200dc00714de2444470801b007222c200dc05f0aae15642da85fd067a0cfc484891304fe245c106835106fe10940b083688027004400288910016220c02a8001041221fc0668893000e21ec0a28357112e09fc4448a9b04a61e62008c0010016001400382ed0022224444180131116006c0e48881092a05cc2298a63026e166c43b85f114b60cdc446888f069a19d200dc2ed09ca0044009888b000a224433b82b7111a0bd45304013800a004444882fb112a0714002801111220bbc44682fb112a0bb424a8467112e0d442298001019e002c4418881068e21ec0a2887e80230bb4000800b000a001c53780111222006c49f809d12ae125422981c50025006e002801105da006c4a382f912ae07140028957092a114c0058911000e29bc0008013802623fa00dc4e5000a002c48880010a1a0adc52d867714fa229c47f8453026d004617680010016139417e82f70602006c48a890b121a296c17580e7113a23c400889168037006c0e283968037000410482fd05da002c00280070392125400d802f11f2296c073817b1136241448088c306a2054c033401b88a6001c537801395fa2992000c00b000a001c272892d110e241c53780010a9e316c00982ed05fa0bdc1808927125224c417580e7092a23d45338a008027001c45984e5002607cc0028007125a221c005890714de001c093803900021544628854f18b615d4286850f118e162406d892501e203cc09c88e31aea279c0b489c91232341c152838f041e17944f284f70bad004e0028007125a221c005890714de00042aa85930a9e15d400981270036001c616864b118e238c5f685890192325c4e4401b89ca003c02d886c802700842728269104e0036076870e800332f40038a5f124e0bb417b892914b60002005c00d0026077400585ae802700345f281b7000e003428781fb00161d52006c00d003a06fc0038005005a004c00684530a1e255c018895d08e6252c3138027036e006a018c4d1099e12a40198476805b004c0068005005a00c4236847312ae2574019c033036e240a019c20d00660bb417e894314b601044554033807608340f589fc8063001401681af0026003422981bf129619ac313802713e6240c01d89eb0a9e1784503895309320264491402f94ea23fa016c00d0039009e313831b02c5006e1018903066e00ec4f5895319d2333a009c00d000a001c498892d110e11b449482f70926058a006c1b7000e00344438005125a0c0422988f503da155c316801a801b114c00680050026006617680190037123c007848c803318bc2ac8204802713940b1809d05f20c044a3893f195a11cc52d804d12b2229c00888fe801b00142728891001a058c04e82f51116223452d8cad08e621dc0268897110200461068040801b00144488269019e114c0cf84e505da003402d8999001e12343d8886d0c56140c2d9864b0cae2fb42e08389101e082c119400d85da001c287848f10d618a42f081b7110200c44c383090406223419b8a07111d002e26884e500b600fc1bc40058016120c0028007001a058c0e48011011e002423984d10032001c286850f040604fc0098755001e1d3a009c4e5094a097a008c4e5001a0cec0058483000a001c0e480090362058c36780fd00e60f2420e84b10282004403e887f05f223a2008c8b905f221e2006c00b0906001400384d1099e135428784d305da0c34189802f001a004400d802708a6004c0fd8a4d093200b2018c881089a222a009c2ed061a0034008801b004e114c0028313005e002c24184d1099e135426980131bde2934016c535005a0f1c032402d800e224c4a4892f034e2542009c00d003608a41b284a9000a004c68e8031066600b2018c50d0a1e141c018875712c600cc140828c80671cb44b14031833e135428787590e3a1ca411e816f050209c4083402d800e0784450889b03be227a013c229000a001c268850f09ca05fc02d8be503f6128c3aa833303c22284027889a8037002c186801b00190046186800d0016004400dc483099e134423b837880330ccc24e401188520c34006821900220064540800a80330d8c28684d3049a1042009c4e500b616ba008c229000a001c26884d50a1e13940bf805b17ca07ec13884a30eaa0ef419981e1114500360058483000a011a005c00d05da0c6444a8005062600bc0038931120627ac2a785e1018e0c344a5800b002210a410c80a712ba) (ReplayFast.packedGroup 6 0xc008800703b2000c01d8003002200041e28061001200bc2788269009e08fc1eb8016800f006401980230006004400083c5007e09a411f8495009e012400683f10876005c04784e700d2001a024c3d700c100fe001803a80670064001807a8033000c00c4023800600440ec8001004607741e28a090132025c30d8a7917860cec5e440238006004414c400380020f140018075006601cc619800300020f1424a800907e20664016806516f5000e03084fb00020f141f8803f00e6022c06f8003087612d40c081b9037a008a01fc02d007e0194096831d00da023a019c09500c100860478020805b0f0c0004021801a008200fc0b31861005e047843b1a7e128c25481cb029d005600a87d2801f041400b400184d2003c0398061003e00bc0008077075600b200fc269001e01cc03085bd186601da00ec02f007e014c619806503ad0066008802e802b05940144011803200440ea8dad04f200740568049055a121c1548081045612841998339066e005429983c70105007600c800118fa034200cc09103820dd2008c37d02fa125c00881d507660914123837d01120172008cdad04f2004200bc3fb00fe02bc261807c801701cc000c06f003204ec0878113002e002c000801f131e147c04240178032007409d8113003e0fbc13d81d504e2291c2708001013a0b143458016803b273c09d80870202007c04f86130cca00740be831d095231ec01987e50ada012a04fcc1904d208ec323809d81160242042c14b08f50066299801880d3008404980e514090086042802080c7018c034803481370b4c0b1409985e6058a04bc2f702c5025616b816281270f84164408f86560b22043c117059102161f282c881030894040407180e20572041c0f502c5020613c84b880ff0f4c30b86150b9e199c16e407d8cc6146a002c00510d501ee002812080f3001413b4077800a07ca03ac00510e101ce00285ae80cf00142d64065800a0992031c0050d6d0186002884880bf00143e7405b800a20fa02cc0050f81015600287f280a700143fe4051800a1c32027c0050e29013600286e0809700143d14047800a1d32022c0050e7101060028758807f0014431403d800a200201dc00510e900e600287e0806f00144264035800a219a019c005106500c60028732805f00143ee402d800a1eda015c0050e0100a600286f8804f001438c4025800a1d1a009c0050e15003e002882e801709bc14e400580160012006c39b0591002e1e2816b1866179c0138029001a178c093801304c6016c007821f00160f52009c00f00b6004c32a86230c9a184430082610c1a0b24032802501860f4413584230bea15e2006c263001e0034014c43904c5009e1e38004804b0b240c683d3184a17aa010c3db059100760818028800300041cc401b80022fea00cc00117f100560008512800f00042714005801e1fd43d88163000a13bc0938007002a0a0c2818a910266167c326864b0cae014c0a285cb0b82177413389d1054a03841048177039e032c2d485ab024631b42c2810b01f6026c169854c802b001c00c8005002a30cc397401580de1d3a003c4ef002a001c28186570bba19342e585b90032006c13080250a8a098a00dc00503ba21741d2801b059236ec0c1401b84c6210423f8639031e11c40948960803321b43d880150032004c325865717da170400e401985161e042d08778802b0f0c003c163000e00142b4400780b6001c3f286a90f2e1dac3fc823d002611fc326864b01d603bc2dc86010b82006410f880f1882258c3cd824b07ee054c00a40198026193400c85ee802b12a400d80c308060afc00a401b84220b22003c12700b6001c346875f0f0e0a2c5f48d8d1882258c325865702920d745f685dd1312032c10683830d7a1de2003c05b000e006c009864d0c96195c5f685c10f621844300826100b613bc11e847f0c720974021801d10561d44075818b0c1a0b241c880c3057e0c440f585830be615bc2bc8c7b03fa0f4a00ec47f0c72010c11e84ef04ba17742c8835f051631043cd8389131230441ae820d029211740d180cb062e038c336401b800e049c005c05b043e004c326864b0cae16e42e585c10bba15142ff80430492002c3d9853d0f21002e15382a50196016c2778259101e09740a28209032a1f143ec800b06be31041ae8382800f016c0ee827d000e087c009864d0c96195c2dc85cb17da17042ee8545054a062411681fb039634343c886a30fb20e244078c41034a00d2003c1dd00b6004c326864b0cae2fb42e085dd00321e7c359882b047a26a41c489890ada16441478c1102a60694255800680330ddc09e82c8802730b454e401180b20dac6ab807f097d002e11e828b0b4210e43cd859106be3104075816706ba0ca2003c0cb05c5001601087f5000a016c003845300160f1424a400b800e0014005805b00220f14010877907e2114c0b1819905ae0f0c1488b7a802300844208005000e002c010870f00b62b640e88a6d031213bc280864d0b96114c2c683c502c60b9c16b83c316f605943e980830bc5002e02d8489078a058a003c02110d2001402d83c509f600ac0df8180800b008443680051312356c2ed4005800a0a2c5f4835f18821644325820d02920d7406585c1095e175430c83250662015412b4005800a114c14584ef000e093c4c485db0c9e))) (q (ReplayFast.packedGroup 3 0xb40008063001a0054009805f001e016a00ac03900f20414191401387ae13c43e9801512e100360018011002e09a4016800100c600140098027005201441ca84f1047e03642638663088a1104223845080030004001801900220034016801707e2023c01080930a6e007c038808c803301cc0168003007600740304017986601ca005c4a50089001e0018007001600b400083f30a66006a005c005094a001c00582690006049c000872d008a00c40128041002e0f0c023401780ae00041d281d702da036409a81610196198c2dc85cb192a30a44eb804301ba0f14079809b0ae201aa003c00700e500262528024800f) (q (ReplayFast.packedGroup 2 0x3c00a8013004e0a140144015806e0a1402f401380060044007800d005a00040318017000e0e540098035007201e40884013850a13c43e985430a7d003e01680030002018c00b80070fd200ac01e805500b20e5427882cb077d003600180110002005c00687e9005600f41eb8058801b000c008801704d2) (ReplayFast.packedGroup 1 0x2800d0016003400b800100ce0132000c00d005a000c0008007000a00240338041008e14fc30e821a801b005c0018011001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21950 : (runProg 6 (evenMask 217) (s21950,get4 s21950 0) p21950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h92 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u92 (R u76 Z582 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z588 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z591 76) 92) 108)
  have u20 := (R u84 Z970 84)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21950 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5652 u96 96) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1127 u118 118),(R Z6848 u68 68),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2412,Z3708⟩,⟨⟨(R u102 Z288 102),(R Z5974 u68 68),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1553,Z7028,Z1553,Z1553⟩,Z2665,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨Z599,Z6390,Z599,Z599⟩,⟨Z1837,(R Z7220 u75 75),Z1837,Z1837⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z6735 u68 68) u74 74),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z2057 102),Z7494,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3443,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5766 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1167 71),(R Z6876 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3760⟩,⟨⟨(R u71 Z320 71),Z6058,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1605 u91 91),(R (R Z7077 u74 74) u80 80),(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4394⟩,⟨⟨Z649,Z6482,Z649,Z649⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z7276 u75 75),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3247,(R (R Z5209 u91 91) u96 96)⟩,⟨⟨Z928,(R (R Z6756 u68 68) u75 75),Z928,Z928⟩,⟨(R u121 Z2126 121),Z7618,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505,(R (R (R Z5470 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1248 57),(R Z6898 u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u54 Z2561 54),Z3835⟩,⟨⟨(R u7 Z337 7),(R (R Z6174 u75 75) u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1726,(R Z7140 u74 74),Z1726,Z1726⟩,(R u57 Z2939 57),Z4654⟩,⟨⟨Z705,Z6618,Z705,Z705⟩,⟨(R (R u102 Z1971 102) u118 118),Z7390,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3325,(R Z5275 u124 124)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z6785 u68 68) u80 80),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 Z2279 108),Z7769,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3572,(R (R Z5519 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5842 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1447,(R Z6941 u80 80),Z1447,Z1447⟩,Z2632,Z3881⟩,⟨⟨(R u1 Z398 1),(R Z6298 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1803,(R (R Z7173 u75 75) u80 80),Z1803,Z1803⟩,(R u121 Z2963 121),(R Z4935 u124 124)⟩,⟨⟨Z768,(R (R Z6714 u68 68) u75 75),Z768,Z768⟩,⟨(R u71 Z2010 71),(R Z7437 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3382,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120)⟩,⟨⟨Z1079,(R Z6813 u68 68),Z1079,Z1079⟩,(R Z2346 u125 125),Z3642,(R Z5586 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5681 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1135 7),(R Z6854 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2431,Z3716⟩,⟨⟨(R u102 Z292 102),(R Z5994 u68 68),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1559,(R (R (R Z7038 u74 74) u75 75) u80 80),Z1559,Z1559⟩,Z2674,(R Z4282 u90 90)⟩,⟨⟨Z620,Z6414,Z620,Z620⟩,⟨(R u108 Z1846 108),(R Z7241 u75 75),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u126 Z3202 126),(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z864,(R (R Z6740 u68 68) u74 74),Z864,Z864⟩,⟨(R u102 Z2071 102),Z7549,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3452,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5777 u114 114) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1174 71),(R (R Z6884 u74 74) u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2485 108),Z3793⟩,⟨⟨(R u71 Z325 71),Z6090,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7084 u74 74),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2825,(R (R Z4445 u96 96) u114 114)⟩,⟨⟨Z653,Z6506,Z653,Z653⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7293 u80 80),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R Z3258 u125 125),(R (R Z5220 u91 91) u124 124)⟩,⟨⟨(R Z940 u20 20),(R (R Z6761 u68 68) u75 75),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7667,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3521,(R (R (R Z5479 u91 91) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5814 u56 56) u107 107) u120 120) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,(R Z6904 u75 75),Z1296,Z1296⟩,(R u54 Z2572 54),Z3854⟩,⟨⟨(R u7 Z341 7),(R Z6202 u75 75),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u102 Z1756 102),(R Z7149 u74 74),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u57 Z2946 57),(R (R (R Z4681 u56 56) u114 114) u120 120)⟩,⟨⟨(R u7 Z714 7),Z6642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1977,(R Z7402 u80 80),Z1977,Z1977⟩,Z3337,(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),(R (R Z6790 u68 68) u80 80),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u124 124),Z7789,(R (R u108 (R Z2289 u107 107) 108) u124 124),(R (R u108 (R Z2289 u107 107) 108) u124 124)⟩,Z3589,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6963,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2646,Z3886⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z6322 u80 80),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R Z1816 u107 107),(R Z7185 u75 75),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z3019 57),(R Z4952 u91 91)⟩,⟨⟨(R Z779 u12 12),(R Z6719 u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u71 Z2018 71),(R Z7454 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨Z1088,(R Z6821 u68 68),Z1088,Z1088⟩,(R u126 Z2384 126),Z3649,(R (R (R (R Z5622 u56 56) u96 96) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),(R Z6860 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2448 u107 107),Z3735⟩,⟨⟨(R u7 Z305 7),(R Z6010 u68 68),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1577,(R (R Z7045 u74 74) u75 75),Z1577,Z1577⟩,(R (R Z2692 u20 20) u56 56),(R (R (R Z4302 u56 56) u90 90) u120 120)⟩,⟨⟨Z629,Z6430,Z629,Z629⟩,⟨(R u108 Z1852 108),(R Z7262 u75 75),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u126 Z3209 126),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z882,(R (R Z6745 u68 68) u74 74),Z882,Z882⟩,⟨(R u57 Z2089 57),Z7598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471,(R (R Z5425 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5787 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6888 u74 74),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u108 Z2497 108),Z3810⟩,⟨⟨(R u71 Z329 71),(R Z6118 u74 74),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1663 1),(R Z7100 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2849 u53 53) u56 56),(R (R Z4503 u56 56) u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6526,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u102 Z1952 102),Z7325,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u126 Z3293 126),(R (R Z5232 u56 56) u120 120)⟩,⟨⟨(R u84 Z950 84),(R Z6771 u68 68),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2173 108),Z7698,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3546,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5820 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1355,(R Z6911 u75 75),Z1355,Z1355⟩,(R Z2584 u58 58),Z3861⟩,⟨⟨(R u71 Z363 71),Z6242,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1768,(R Z7156 u74 74),Z1768,Z1768⟩,(R u121 Z2951 121),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6662,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1987 7),(R Z7412 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352,(R Z5302 u114 114)⟩,⟨⟨(R Z1049 u53 53),(R Z6800 u68 68),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3606,(R (R Z5563 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5866 u56 56) u120 120) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1495 u125 125),Z6985,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2657,(R Z4058 u90 90)⟩,⟨⟨(R Z461 u12 12),Z6350,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1821,(R (R Z7194 u75 75) u80 80),Z1821,Z1821⟩,(R u57 Z3030 57),(R Z4965 u91 91)⟩,⟨⟨Z811,(R Z6725 u68 68),Z811,Z811⟩,⟨(R u71 Z2023 71),(R Z7465 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3415,(R (R (R Z5360 u56 56) u90 90) u120 120)⟩,⟨⟨Z1108,(R Z6827 u68 68),Z1108,Z1108⟩,(R u126 (R u102 Z2391 102) 126),Z3663,(R (R (R Z5635 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5706 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1158 71),(R Z6867 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2452 u107 107),Z3756⟩,⟨⟨(R u7 Z316 7),(R Z6030 u74 74),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7061 u74 74),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2761 117),(R Z4342 u91 91)⟩,⟨⟨Z641,Z6450,Z641,Z641⟩,⟨(R u108 Z1861 108),(R Z7270 u75 75),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R (R Z3233 u61 61) u64 64),(R Z5056 u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z6750 u68 68) u75 75),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z2099 57),Z7612,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3498,(R (R (R (R Z5440 u56 56) u91 91) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5794 u107 107) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6893 u74 74),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u57 Z2521 57),Z3824⟩,⟨⟨(R u71 Z333 71),(R Z6142 u74 74),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1692 65),(R Z7122 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2864 117),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z6594,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨(R u102 Z1959 102),Z7377,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3319,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u84 Z1000 84),(R (R Z6779 u68 68) u80 80),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2206,Z7715,Z2206,Z2206⟩,Z3564,(R (R (R Z5507 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5836 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),Z6925,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2620,Z3866⟩,⟨⟨Z387,Z6266,Z387,Z387⟩,⟨Z1787,(R Z7164 u74 74),Z1787,Z1787⟩,(R u121 Z2956 121),(R (R (R Z4723 u56 56) u120 120) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6686,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1995 7),(R Z7421 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359,(R Z5312 u124 124)⟩,⟨⟨(R u117 Z1067 117),(R Z6809 u68 68),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2336,Z7825,Z2336,Z2336⟩,Z3615,(R Z5576 u114 114)⟩⟩,⟨⟨⟨Z268,(R (R Z5958 u68 68) u74 74),Z268,Z268⟩,⟨(R u126 Z1535 126),Z7007,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2661,(R (R Z4110 u56 56) u120 120)⟩,⟨⟨(R Z514 u12 12),Z6370,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1828,(R (R Z7200 u75 75) u80 80),Z1828,Z1828⟩,(R u57 Z3034 57),(R Z4977 u124 124)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z6731 u68 68) u74 74) u75 75),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2052 u38 38),(R Z7471 u80 80),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3425,(R (R (R Z5384 u90 90) u107 107) u114 114)⟩,⟨⟨Z1119,(R Z6833 u68 68),Z1119,Z1119⟩,Z2402,Z3689,(R (R Z5642 u96 96) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5666 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1128 u118 118),(R Z6849 u68 68),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2413,Z3710⟩,⟨⟨(R u102 Z289 102),(R Z5978 u68 68),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1554,Z7029,Z1554,Z1554⟩,Z2666,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z602,Z6394,Z602,Z602⟩,⟨(R Z1843 u44 44),(R Z7222 u75 75),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4990 u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z6736 u68 68) u74 74),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z2058 102),Z7517,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3445,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5771 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1169 71),(R Z6877 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3762⟩,⟨⟨(R u71 Z321 71),Z6066,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1614,(R (R Z7079 u74 74) u80 80),Z1614,Z1614⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4397 u114 114)⟩,⟨⟨Z650,Z6486,Z650,Z650⟩,⟨(R Z1897 u53 53),(R Z7278 u75 75),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3254,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨Z932,(R (R Z6757 u68 68) u75 75),Z932,Z932⟩,⟨(R u121 Z2128 121),Z7624,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3506,(R (R Z5471 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1250 57),(R Z6899 u74 74),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2564,Z3837⟩,⟨⟨(R u7 Z338 7),(R Z6178 u75 75),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u102 Z1743 102),(R Z7143 u74 74),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z2940 57),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨(R u7 Z707 7),Z6622,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z7398 u80 80),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3326,(R (R Z5279 u107 107) u114 114)⟩,⟨⟨(R u84 Z1009 84),(R (R Z6786 u68 68) u80 80),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7774,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3574,(R (R Z5529 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5850 u56 56) u120 120) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1461,(R Z6943 u80 80),Z1461,Z1461⟩,Z2642,Z3882⟩,⟨⟨(R u1 Z402 1),(R Z6306 u80 80),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1813 u107 107),(R Z7180 u75 75),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z772,(R Z6715 u68 68),Z772,Z772⟩,⟨(R u71 Z2012 71),(R Z7439 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3384,(R (R Z5326 u90 90) u91 91)⟩,⟨⟨(R u54 Z1080 54),(R Z6815 u68 68),(R u54 Z1080 54),(R u54 Z1080 54)⟩,(R u126 Z2377 126),Z3644,(R (R (R Z5595 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5684 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1137 7),(R Z6856 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2437,Z3719⟩,⟨⟨(R u102 Z293 102),(R Z5998 u68 68),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1560,(R (R Z7039 u74 74) u75 75),Z1560,Z1560⟩,Z2680,(R Z4286 u90 90)⟩,⟨⟨Z621,Z6418,Z621,Z621⟩,⟨Z1847,(R Z7243 u75 75),Z1847,Z1847⟩,(R u126 Z3203 126),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z869,(R (R Z6741 u68 68) u74 74),Z869,Z869⟩,⟨(R Z2081 u120 120),Z7550,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3458,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5778 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1175 71),(R Z6885 u74 74),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2486 108),Z3795⟩,⟨⟨(R u71 Z326 71),Z6094,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7088 u74 74),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2842,(R (R (R Z4458 u56 56) u96 96) u120 120)⟩,⟨⟨Z654,Z6510,Z654,Z654⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7300 u80 80),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R Z3259 u125 125),(R Z5221 u91 91)⟩,⟨⟨(R Z942 u20 20),(R (R Z6762 u68 68) u75 75),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7668,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3522,(R (R (R Z5485 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6906 u75 75),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u54 Z2573 54),Z3858⟩,⟨⟨(R u7 Z342 7),(R Z6206 u75 75),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1762 u114 114),(R Z7152 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2947 57),(R (R (R Z4682 u56 56) u114 114) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6646,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1981 7),(R Z7404 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3339,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨Z1023,(R (R Z6791 u68 68) u80 80),Z1023,Z1023⟩,⟨Z2295,Z7798,Z2295,Z2295⟩,Z3591,(R (R Z5553 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5860 u56 56) u114 114) u120 120) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1476,Z6964,Z1476,Z1476⟩,Z2647,(R Z3923 u96 96)⟩,⟨⟨Z450,(R Z6330 u80 80),Z450,Z450⟩,⟨(R Z1817 u107 107),(R (R Z7189 u75 75) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3020 57),(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R Z780 u12 12),(R Z6720 u68 68),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u71 Z2019 71),(R Z7459 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩,⟨⟨(R u54 Z1089 54),(R Z6822 u68 68),(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R u126 Z2386 126),Z3651,(R (R (R Z5623 u96 96) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5696 u114 114) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1145 7),(R Z6861 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2449 u107 107),Z3737⟩,⟨⟨(R u7 Z306 7),(R Z6018 u68 68),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1594,(R (R Z7046 u74 74) u75 75),Z1594,Z1594⟩,(R u84 Z2702 84),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨Z631,Z6438,Z631,Z631⟩,⟨(R u108 Z1855 108),(R Z7265 u75 75),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z884,(R (R Z6746 u68 68) u74 74),Z884,Z884⟩,⟨(R u57 Z2091 57),Z7605,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3472,(R (R (R Z5428 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5788 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z6889 u74 74),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R Z2504 u80 80),Z3818⟩,⟨⟨(R u71 Z330 71),(R Z6126 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1666 1),(R Z7102 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2850 u56 56),(R Z4565 u114 114)⟩,⟨⟨Z686,Z6530,Z686,Z686⟩,⟨(R u102 Z1954 102),Z7336,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z5233 u124 124)⟩,⟨⟨(R Z969 u91 91),(R Z6772 u68 68),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2187 u74 74),Z7707,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3547,(R (R Z5498 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5825 u56 56) u114 114) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,(R Z6912 u75 75),Z1358,Z1358⟩,Z2613,Z3862⟩,⟨⟨(R u71 Z364 71),Z6250,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1770,(R Z7157 u74 74),Z1770,Z1770⟩,(R u121 Z2952 121),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1990 7),(R Z7415 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u117 Z1053 117),(R Z6801 u68 68),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7815,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3611,(R (R Z5569 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5867 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1496 u125 125),Z6989,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2658,Z4082⟩,⟨⟨(R Z462 u12 12),Z6354,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1822,(R (R Z7195 u75 75) u80 80),Z1822,Z1822⟩,(R u57 Z3031 57),(R Z4966 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6726 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,(R Z7466 u80 80),Z2030,Z2030⟩,Z3417,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨Z1110,(R Z6830 u68 68),Z1110,Z1110⟩,(R u126 Z2393 126),Z3665,(R (R Z5636 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5755 u107 107) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z6868 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2453 u107 107),Z3757⟩,⟨⟨(R u7 Z317 7),Z6046,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7065 u74 74),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2764 117),(R Z4350 u91 91)⟩,⟨⟨Z644,Z6462,Z644,Z644⟩,⟨(R Z1867 u68 68),(R Z7272 u75 75),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R u84 Z902 84),(R (R Z6751 u68 68) u75 75),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u121 Z2115 121),Z7613,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3500,(R (R (R Z5441 u91 91) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5796 u107 107) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z6894 u74 74),Z1235,Z1235⟩,(R u121 (R u117 Z2544 117) 121),Z3825⟩,⟨⟨Z334,(R Z6158 u74 74),Z334,Z334⟩,⟨(R u65 Z1698 65),(R Z7123 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2865 117),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R Z702 u80 80),Z6602,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u102 Z1963 102),Z7378,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3321,(R Z5246 u96 96)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z6780 u68 68) u80 80),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2207,Z7718,Z2207,Z2207⟩,Z3566,(R (R Z5508 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5838 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R Z6933 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2623,Z3868⟩,⟨⟨(R u1 Z389 1),Z6282,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1788,(R Z7165 u74 74),Z1788,Z1788⟩,(R u121 Z2957 121),(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R u71 Z751 71),Z6702,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1996 7),(R Z7427 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372,(R (R Z5313 u90 90) u91 91)⟩,⟨⟨Z1070,(R Z6810 u68 68),Z1070,Z1070⟩,⟨(R Z2342 u125 125),Z7830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3616,(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5962 u68 68) u75 75),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u126 Z1536 126),Z7017,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2662,(R Z4114 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6374,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1830,(R Z7208 u75 75),Z1830,Z1830⟩,(R u121 Z3055 121),Z4978⟩,⟨⟨(R u1 Z827 1),(R (R Z6732 u68 68) u74 74),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7472 u80 80),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3427,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨⟨(R Z1124 u118 118),(R Z6834 u68 68),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2404,Z3691,(R (R (R Z5644 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5669 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1129,(R Z6850 u68 68),Z1129,Z1129⟩,Z2427,Z3713⟩,⟨⟨Z290,(R Z5982 u68 68),Z290,Z290⟩,⟨Z1557,Z7030,Z1557,Z1557⟩,Z2668,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z609,Z6398,Z609,Z609⟩,⟨(R Z1844 u44 44),(R Z7231 u75 75),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4999 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R Z6737 u68 68) u74 74),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z2067 102),Z7541,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3446,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5774 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1171 71),(R Z6881 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2481 108),Z3763⟩,⟨⟨(R u71 Z322 71),Z6074,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7080 u74 74) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4411 u56 56) u120 120)⟩,⟨⟨Z651,Z6498,Z651,Z651⟩,⟨(R u102 Z1899 102),(R Z7284 u75 75),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3255,(R (R Z5216 u91 91) u114 114)⟩,⟨⟨Z935,(R (R Z6758 u68 68) u75 75),Z935,Z935⟩,⟨Z2136,Z7625,Z2136,Z2136⟩,Z3517,(R (R (R Z5475 u91 91) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5806 u107 107) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1279 121),(R Z6900 u74 74),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u54 Z2566 54),Z3840⟩,⟨⟨(R u7 Z339 7),(R Z6182 u75 75),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u102 Z1749 102),(R Z7145 u74 74),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u57 Z2941 57),(R Z4666 u124 124)⟩,⟨⟨(R u7 Z710 7),Z6630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7399 u80 80),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3328,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z6787 u68 68) u80 80),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7776,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3575,(R Z5545 u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5851 u56 56) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6944 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2644,Z3883⟩,⟨⟨(R u65 Z430 65),(R Z6314 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,(R Z7181 u75 75),Z1814,Z1814⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z774,(R (R Z6716 u68 68) u80 80),Z774,Z774⟩,⟨(R u71 Z2013 71),(R Z7441 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385,(R (R Z5327 u90 90) u96 96)⟩,⟨⟨Z1082,(R Z6816 u68 68),Z1082,Z1082⟩,(R u126 Z2380 126),Z3645,(R (R (R Z5614 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5690 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1139 7),(R Z6857 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2441,Z3722⟩,⟨⟨Z294,(R Z6002 u68 68),Z294,Z294⟩,⟨Z1566,(R (R Z7040 u74 74) u75 75),Z1566,Z1566⟩,(R (R Z2689 u20 20) u56 56),(R (R Z4289 u90 90) u114 114)⟩,⟨⟨Z625,Z6422,Z625,Z625⟩,⟨(R u108 Z1849 108),(R Z7258 u75 75),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u126 Z3205 126),(R Z5040 u124 124)⟩,⟨⟨Z873,(R (R Z6742 u68 68) u74 74),Z873,Z873⟩,⟨Z2083,Z7559,Z2083,Z2083⟩,Z3469,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5780 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z6886 u74 74) u80 80),Z1182,Z1182⟩,Z2488,Z3799⟩,⟨⟨(R u71 Z327 71),Z6098,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7090 u74 74),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2843,(R (R Z4501 u56 56) u120 120)⟩,⟨⟨Z657,Z6514,Z657,Z657⟩,⟨(R u117 Z1914 117),(R Z7305 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3260 u125 125),(R Z5222 u96 96)⟩,⟨⟨Z943,(R (R Z6764 u68 68) u80 80),Z943,Z943⟩,⟨(R (R Z2161 u46 46) u58 58),Z7671,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524,(R (R (R Z5491 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5816 u107 107) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6909 u75 75),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2576,Z3859⟩,⟨⟨(R u7 Z343 7),(R Z6222 u75 75),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1765,(R Z7153 u74 74),Z1765,Z1765⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4683 u56 56) u114 114) u120 120)⟩,⟨⟨(R u7 Z719 7),Z6650,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1984 7),(R Z7406 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3341,(R Z5296 u124 124)⟩,⟨⟨Z1044,(R Z6795 u68 68),Z1044,Z1044⟩,⟨Z2308,Z7800,Z2308,Z2308⟩,Z3593,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5861 u56 56) u114 114) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1481,Z6966,Z1481,Z1481⟩,Z2649,Z3947⟩,⟨⟨Z459,(R Z6338 u80 80),Z459,Z459⟩,⟨Z1818,(R (R Z7191 u75 75) u80 80),Z1818,Z1818⟩,(R u57 Z3021 57),(R (R Z4960 u91 91) u114 114)⟩,⟨⟨Z782,(R Z6723 u68 68),Z782,Z782⟩,⟨(R u71 Z2021 71),(R Z7461 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412,(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120)⟩,⟨⟨Z1103,(R Z6823 u68 68),Z1103,Z1103⟩,(R u126 (R u102 Z2388 102) 126),Z3656,(R (R Z5626 u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5699 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),(R Z6864 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2450 u107 107),Z3739⟩,⟨⟨(R u7 Z314 7),(R Z6022 u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1595,(R (R Z7048 u74 74) u75 75),Z1595,Z1595⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨Z632,Z6442,Z632,Z632⟩,⟨Z1856,(R Z7267 u75 75),Z1856,Z1856⟩,Z3211,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨(R Z887 u20 20),(R (R Z6748 u68 68) u75 75),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 Z2095 57),Z7607,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3489,(R (R Z5429 u91 91) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z5790 u107 107) u114 114),Z35,Z35⟩,⟨(R u84 Z1209 84),(R Z6890 u74 74),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2507,Z3821⟩,⟨⟨(R u71 Z331 71),(R Z6134 u74 74),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),(R Z7105 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2862 117),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R (R Z699 u74 74) u80 80),Z6570,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨(R u102 Z1955 102),Z7346,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3317,Z5234⟩,⟨⟨(R u84 Z997 84),(R Z6773 u68 68),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2200,Z7709,Z2200,Z2200⟩,Z3550,(R (R (R Z5500 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5827 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1361,(R Z6914 u75 75),Z1361,Z1361⟩,Z2617,Z3863⟩,⟨⟨(R u71 Z370 71),Z6258,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1771,(R Z7158 u74 74),Z1771,Z1771⟩,(R u121 Z2953 121),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u7 Z725 7),Z6670,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1992 7),(R Z7416 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨⟨(R u117 Z1058 117),(R Z6806 u68 68),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7820,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613,(R (R (R Z5574 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5872 u56 56) u120 120) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1497 u125 125),Z7002,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2659,(R Z4086 u107 107)⟩,⟨⟨(R Z464 u12 12),Z6358,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1824,(R (R Z7197 u75 75) u80 80),Z1824,Z1824⟩,(R u57 Z3032 57),(R Z4973 u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z6728 u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2035,(R Z7468 u80 80),Z2035,Z2035⟩,Z3422,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨⟨Z1114,(R Z6831 u68 68),Z1114,Z1114⟩,(R u126 (R u102 Z2394 102) 126),Z3666,(R (R (R (R Z5640 u56 56) u96 96) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5759 u107 107) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R Z6869 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2454,Z3758⟩,⟨⟨(R u71 Z318 71),Z6050,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1603 u96 96),(R Z7066 u74 74),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z4358 u56 56) u91 91) u120 120)⟩,⟨⟨Z646,Z6466,Z646,Z646⟩,⟨Z1871,(R Z7273 u75 75),Z1871,Z1871⟩,Z3245,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z6752 u68 68) u75 75),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u121 Z2117 121),Z7615,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3501,(R (R (R Z5451 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1239 57),(R Z6895 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 (R u117 Z2550 117) 121),Z3830⟩,⟨⟨(R u7 Z335 7),(R Z6162 u74 74),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,(R Z7126 u74 74),Z1712,Z1712⟩,(R u117 Z2866 117),Z4622⟩,⟨⟨(R Z703 u74 74),Z6606,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u102 Z1965 102),Z7380,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3322,(R (R Z5255 u56 56) u120 120)⟩,⟨⟨(R u84 Z1003 84),(R (R Z6782 u68 68) u80 80),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2209,Z7724,Z2209,Z2209⟩,Z3569,(R (R Z5515 u96 96) u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5840 u56 56) u114 114) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1365 u28 28),(R Z6935 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2626,Z3875⟩,⟨⟨(R u1 Z392 1),Z6286,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1790,(R Z7166 u74 74),Z1790,Z1790⟩,(R u121 Z2961 121),(R Z4922 u91 91)⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z6710,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u7 Z1997 7),(R Z7432 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩,⟨⟨Z1076,(R Z6811 u68 68),Z1076,Z1076⟩,⟨(R Z2344 u125 125),Z7835,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619,(R (R (R Z5584 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5966 u68 68),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u126 Z1546 126),Z7019,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2663,(R Z4218 u107 107)⟩,⟨⟨(R Z518 u12 12),Z6378,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1831,(R Z7210 u75 75),Z1831,Z1831⟩,(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R Z4985 u96 96) u114 114)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z6733 u68 68) u74 74) u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7474 u80 80),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3428,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1125 u118 118),(R Z6837 u68 68),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2407,Z3696,(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R Z6851 u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2430,Z3715⟩,⟨⟨(R u102 Z291 102),(R Z5986 u68 68),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1558,Z7034,Z1558,Z1558⟩,Z2669,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z615,Z6406,Z615,Z615⟩,⟨Z1845,(R Z7240 u75 75),Z1845,Z1845⟩,(R u126 Z3200 126),(R Z5019 u124 124)⟩,⟨⟨Z859,(R (R Z6739 u68 68) u74 74),Z859,Z859⟩,⟨(R u102 Z2069 102),Z7547,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3449,(R (R Z5407 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1172 71),(R Z6883 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2482,Z3776⟩,⟨⟨(R u71 Z324 71),Z6082,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7082 u74 74),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u54 (R (R Z2795 u38 38) u53 53) 54) u56 56),(R Z4442 u96 96)⟩,⟨⟨Z652,Z6502,Z652,Z652⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z7285 u75 75),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,Z3257,(R (R (R Z5219 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z938 u20 20),(R (R Z6759 u68 68) u75 75),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2145,Z7636,Z2145,Z2145⟩,Z3519,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1280 121),(R (R Z6902 u75 75) u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u54 Z2567 54),Z3841⟩,⟨⟨(R u7 Z340 7),(R Z6190 u75 75),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u102 Z1751 102),(R Z7147 u74 74),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z2945 57),Z4670⟩,⟨⟨(R u7 Z713 7),Z6634,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z7400 u80 80),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3333,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R (R Z6788 u68 68) u80 80),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7777,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3579,(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5852 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6954,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2645,Z3885⟩,⟨⟨(R u65 Z431 65),(R Z6318 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1815 u107 107),(R Z7183 u75 75),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3018,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨Z778,(R Z6718 u68 68),Z778,Z778⟩,⟨(R u71 Z2016 71),(R Z7442 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨⟨(R u54 Z1083 54),(R Z6817 u68 68),(R u54 Z1083 54),(R u54 Z1083 54)⟩,(R u126 (R u102 Z2382 102) 126),Z3647,(R (R (R Z5619 u96 96) u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5693 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),(R Z6858 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2443,Z3733⟩,⟨⟨(R u7 Z304 7),(R Z6006 u68 68),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1574,(R (R Z7042 u74 74) u75 75),Z1574,Z1574⟩,(R (R Z2691 u20 20) u56 56),(R (R (R Z4301 u56 56) u90 90) u120 120)⟩,⟨⟨Z628,Z6426,Z628,Z628⟩,⟨Z1850,(R Z7260 u75 75),Z1850,Z1850⟩,(R u126 Z3206 126),(R (R (R Z5044 u56 56) u114 114) u120 120)⟩,⟨⟨Z881,(R (R Z6743 u68 68) u74 74),Z881,Z881⟩,⟨(R u57 Z2086 57),Z7581,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470,(R Z5421 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u20 20),(R Z6887 u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 Z2491 108),Z3800⟩,⟨⟨(R u71 Z328 71),(R (R Z6102 u74 74) u75 75),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1659,(R Z7096 u74 74),Z1659,Z1659⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4502 u56 56) u120 120)⟩,⟨⟨Z663,Z6522,Z663,Z663⟩,⟨(R u102 Z1951 102),Z7313,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z3261 u125 125),(R Z5229 u114 114)⟩,⟨⟨(R u84 Z947 84),(R Z6766 u68 68),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z2164 108),Z7680,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3545,(R (R Z5494 u91 91) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z5817 u114 114),Z88,Z88⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6910 u75 75),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u54 Z2579 54),Z3860⟩,⟨⟨(R u7 Z344 7),(R Z6226 u75 75),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1767,(R Z7155 u74 74),Z1767,Z1767⟩,(R u121 Z2949 121),(R (R (R Z4684 u56 56) u114 114) u120 120)⟩,⟨⟨(R u7 Z720 7),Z6654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1986 7),(R Z7409 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351,(R (R (R Z5300 u56 56) u114 114) u120 120)⟩,⟨⟨(R Z1046 u53 53),(R Z6797 u68 68),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2310,Z7801,Z2310,Z2310⟩,Z3596,(R (R Z5557 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5862 u114 114) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1487,Z6975,Z1487,Z1487⟩,Z2655,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨Z460,(R Z6342 u80 80),Z460,Z460⟩,⟨Z1819,(R (R Z7193 u75 75) u80 80),Z1819,Z1819⟩,(R u57 Z3022 57),(R (R (R Z4963 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z783 u12 12),(R Z6724 u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u71 Z2022 71),(R Z7463 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3413,(R (R Z5351 u90 90) u96 96)⟩,⟨⟨Z1105,(R Z6824 u68 68),Z1105,Z1105⟩,(R u126 Z2390 126),Z3661,(R (R (R Z5629 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5705 u56 56) u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1148 7),(R Z6866 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2451,Z3741⟩,⟨⟨(R u7 Z315 7),(R Z6026 u68 68),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7051 u74 74) u75 75),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u117 Z2757 117),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z635,Z6446,Z635,Z635⟩,⟨(R u108 Z1858 108),(R Z7269 u75 75),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z6749 u68 68) u75 75) u80 80),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u57 Z2097 57),Z7609,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3491,(R (R (R Z5437 u91 91) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1220 84),(R Z6892 u74 74),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨(R u71 Z332 71),(R Z6138 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),(R Z7121 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2863 117),(R Z4594 u107 107)⟩,⟨⟨(R (R Z700 u74 74) u80 80),Z6590,(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨(R u102 Z1957 102),Z7370,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3318,(R (R (R Z5244 u56 56) u96 96) u120 120)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z6774 u68 68),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2204,Z7713,Z2204,Z2204⟩,Z3563,(R (R (R (R Z5506 u56 56) u91 91) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1362 u28 28),(R Z6915 u75 75),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2619,Z3864⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z6262,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1773,(R Z7161 u74 74),Z1773,Z1773⟩,(R u121 Z2955 121),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨(R u71 Z745 71),Z6682,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1993 7),(R Z7418 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R Z6807 u68 68),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2330,Z7821,Z2330,Z2330⟩,Z3614,(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5954 u68 68),Z247,Z247⟩,⟨(R Z1498 u125 125),Z7004,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2660,Z4094⟩,⟨⟨Z509,Z6366,Z509,Z509⟩,⟨Z1825,(R (R Z7199 u75 75) u80 80),Z1825,Z1825⟩,(R u57 Z3033 57),(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z6729 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2048,(R Z7469 u80 80),Z2048,Z2048⟩,Z3424,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨Z1116,(R Z6832 u68 68),Z1116,Z1116⟩,Z2401,Z3670,(R (R (R Z5641 u96 96) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5762 u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1165 71),(R Z6875 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2463,Z3759⟩,⟨⟨(R u71 Z319 71),Z6054,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7075 u74 74) u80 80),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z647,Z6474,Z647,Z647⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7275 u75 75),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3246,(R Z5208 u91 91)⟩,⟨⟨Z917,(R (R Z6753 u68 68) u75 75),Z917,Z917⟩,⟨(R u121 Z2119 121),Z7616,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503,(R (R Z5467 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5800 u107 107) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1242 57),(R Z6896 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3833⟩,⟨⟨(R u7 Z336 7),(R Z6166 u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1714,(R Z7138 u74 74),Z1714,Z1714⟩,(R Z2876 u120 120),(R Z4650 u114 114)⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z6610,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨(R u102 Z1968 102),Z7381,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3323,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R (R Z6784 u68 68) u80 80),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R Z2210 u44 44),Z7725,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3570,(R (R (R Z5518 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5841 u114 114) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1366 u28 28),(R Z6939 u80 80),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2629,Z3880⟩,⟨⟨(R u1 Z395 1),(R Z6294 u80 80),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1791,(R Z7170 u74 74),Z1791,Z1791⟩,(R u121 Z2962 121),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z761,(R (R Z6713 u68 68) u74 74),Z761,Z761⟩,⟨(R u71 Z2007 71),(R Z7436 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375,(R (R (R Z5321 u90 90) u91 91) u114 114)⟩,⟨⟨Z1077,(R Z6812 u68 68),Z1077,Z1077⟩,⟨(R Z2345 u125 125),Z7846,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620,(R (R Z5585 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,(R (R Z5970 u68 68) u80 80),Z287,Z287⟩,⟨(R (R Z1547 u90 90) u96 96),Z7020,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2664,Z4226⟩,⟨⟨Z519,Z6382,Z519,Z519⟩,⟨Z1834,(R Z7219 u75 75),Z1834,Z1834⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z4988 u56 56) u96 96) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z6734 u68 68) u74 74),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2055 u56 56),(R Z7481 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3441,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨(R Z1126 u118 118),(R Z6838 u68 68),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2411,Z3707,(R (R (R Z5651 u56 56) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21950 ok21950)
