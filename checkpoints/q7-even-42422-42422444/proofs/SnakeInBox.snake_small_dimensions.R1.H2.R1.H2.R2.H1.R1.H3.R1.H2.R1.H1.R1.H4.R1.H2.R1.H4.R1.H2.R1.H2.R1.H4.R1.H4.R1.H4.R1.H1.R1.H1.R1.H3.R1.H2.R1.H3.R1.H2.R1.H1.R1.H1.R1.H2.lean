import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25156 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123154362843232) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 8043735278220454035508) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 5903651732698609958920) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105569) (lf 828755800930730020) (lf 2105569) (lf 2105569))) (node (node (lf 1663115) (lf 954846690732048408) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 12885737536) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 7010483400919983849484) (lf 15101206735) (lf 15101206735)) (node (lf 3162411) (lf 909823888060923952) (lf 3162411) (lf 3162411))) (node (node (lf 15944596496403) (lf 8053653532) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447589) (lf 981890279936835648) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690034767) (lf 7453232284685629177876) (lf 53332690034767) (lf 53332690034767)) (lf 3457383)) (node (node (lf 85232590831888008332066826) (lf 7896125292435443646508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 1144031961552830550) (lf 175926223028272) (lf 175926223028272)) (node (lf 1958097) (lf 7305631313796454940698) (lf 1958097) (lf 1958097)) (lf 1144008871808172039))) (node (node (node (lf 1335443) (lf 83570937004056) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 98964100382772) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 91268592222216) (lf 14698537163) (lf 14698537163)) (node (lf 3227913) (lf 111061680865316) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 11543085084) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 13691027532) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (node (lf 3408183) (lf 13960151120) (lf 3408183) (lf 3408183))) (node (node (lf 954846693886673028) (lf 123152013983772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1008926169741606984) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 104463537258516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539321)) (node (node (lf 2214846491) (lf 8265123224305089069100) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 1103492968507588616) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023635) (lf 909828290133966874) (lf 2023635) (lf 2023635)) (lf 100064618807350))) (node (node (node (lf 13221568645) (lf 810731503863889944) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 8043645207327418089526) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 7674728314962298044424) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227925) (lf 7453376409769309945894) (lf 3227925) (lf 3227925))) (node (node (lf 2214731785) (lf 98962892029980) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 123159932829786) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 3342663) (lf 111063828348996) (lf 3342663) (lf 3342663))) (node (node (lf 118209782161559) (lf 810742498980167724) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 981896877006602316) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603336999258325028) (lf 828750302432985110) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 83572212072472)) (node (node (lf 855771900802187414) (lf 8043600170231632674868) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 16443113520) (lf 1613893) (lf 1613893)) (node (lf 7986798679) (lf 7453223284083444187168) (lf 7986798679) (lf 7986798679)) (lf 15033524320))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (node (lf 1342097980609806346) (lf 9371909859828724056118) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6375989319) (lf 7231790286609372577804) (lf 6375989319) (lf 6375989319)) (node (lf 3391773) (lf 111062083518506) (lf 3391773) (lf 3391773))) (node (node (lf 1204243) (lf 15033171996) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 954868679756546112) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 84672327663636) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490135)) (node (node (lf 101715094462613) (lf 119858310889516) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732696719070564040734) (lf 981901275053113428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 827469) (lf 855766398881218582) (lf 827469) (lf 827469)) (lf 1105948)) (node (node (lf 123708011454623) (lf 7822284277342989189172) (lf 123708011454623) (lf 123708011454623)) (node (lf 56629748359235) (lf 7674476113383164837896) (lf 56629748359235) (lf 56629748359235)) (node (lf 1810621) (lf 12349341728) (lf 1810621) (lf 1810621)) (lf 105562176946240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 954862085102796852) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154308) (lf 6051252706886319079432) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))) (node (node (lf 81000834017446539126980612) (lf 8265105198911463276568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 14227767368) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 87970325725196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309867) (lf 882809992917844030) (lf 3309867) (lf 3309867))) (node (node (lf 46731190542357) (lf 112158239719452) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 105559962189888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701903) (lf 7453250299084138692628) (lf 69825498701903) (lf 69825498701903)) (lf 3342703)) (node (node (lf 119857371897994) (lf 918828888829296684) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691421857) (lf 1008926171352268890) (lf 106115691421857) (lf 106115691421857)) (node (lf 1712305) (lf 7453223280784909303834) (lf 1712305) (lf 1712305)) (lf 12080021515))) (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 12214403126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 891813890416492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 3178765) (lf 130852890460196) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 981879282806915100) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 909828289194442764) (lf 1744981) (lf 1744981)) (node (lf 3211583) (lf 15973417070) (lf 3211583) (lf 3211583))) (node (node (lf 954862087250813060) (lf 6845923356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925158) (lf 1144037459110920264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589652176) (lf 8781532965983954173972) (lf 140752589652176) (lf 140752589652176)) (lf 3359103)) (node (node (lf 2080595991) (lf 1008900882584829996) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1103489670777962516) (lf 5033746499) (lf 5033746499)) (node (lf 1728691) (lf 104463939911706) (lf 1728691) (lf 1728691)) (lf 589835))) (node (node (node (lf 11074183301) (lf 7527091320773662916632) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 918834386253217846) (lf 1368201) (lf 1368201)) (node (lf 936861435992506508) (lf 7674755336560062316552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3277079) (lf 114360350015526) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 864791188308672540) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 139652607492186) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 828744804740546580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162443) (lf 114362497499206) (lf 3162443) (lf 3162443))) (node (node (lf 7895918115861830975622) (lf 7527091331768779194412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 9371954907919625748556) (lf 12953559221) (lf 12953559221)) (node (lf 65428391780423) (lf 90170020102166) (lf 65428391780423) (lf 65428391780423)) (lf 10200743947)) (node (node (lf 53330676293663) (lf 12080185396) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 16443277380) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114783927) (lf 91270202834976) (lf 17114783927) (lf 17114783927)) (lf 835595))) (node (node (node (lf 79791760533807327459983364) (lf 864774699392434200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 1008906380142968886) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))) (node (node (lf 3422740499) (lf 17046683676) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 7896125303430559924288) (lf 12282405043) (lf 12282405043)) (node (lf 120960977617050) (lf 7231844334202947633172) (lf 120960977617050) (lf 120960977617050)) (lf 3244383)) (node (node (lf 88520954912905) (lf 139649520484396) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117039) (lf 9371954912317672259668) (lf 140200686117039) (lf 140200686117039)) (node (lf 69826438291535) (lf 7674737329858134196246) (lf 69826438291535) (lf 69826438291535)) (lf 116557292929052)) (node (node (lf 123708011454609) (lf 954862082686779444) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151012419) (lf 828743704423596040) (lf 56630151012419) (lf 56630151012419)) (node (lf 1720444884563640414) (lf 7305793446681575456800) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 139647305891912)))) (node (node (node (node (lf 1335429) (lf 774702701744455704) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 9371909858729212428340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081278531) (lf 7453205256490795139080) (lf 50033081278531) (lf 50033081278531)) (node (lf 3293443) (lf 891813892295540772) (lf 3293443) (lf 3293443))) (node (node (lf 918813498284261508) (lf 9371927857734559154200) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846773498580123788) (lf 819272) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 7453232280287582666764) (lf 6107619411) (lf 6107619411)) (node (lf 3260721) (lf 936856486981271620) (lf 3260721) (lf 3260721))) (node (node (lf 99516071190675) (lf 116555078336540) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 112156897542216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451407) (lf 7453277320681902964756) (lf 69825364451407) (lf 69825364451407)) (lf 3506547)) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 1144034160576233562) (lf 141300197744801) (lf 141300197744801)) (node (lf 811091) (lf 91269800181786) (lf 811091) (lf 811091)) (lf 954862086377865268))) (node (node (node (lf 1409392645) (lf 774702706844860440) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 119858981978166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448781) (lf 101164197330952) (lf 5436448781) (lf 5436448781)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 1144008871808172060) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 14227914836) (lf 11745452199) (lf 11745452199)) (node (lf 186922681532436) (lf 7305766414088694906892) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 98967589650476) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 139646433427528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589553824) (lf 8781559987581718446100) (lf 140752589553824) (lf 140752589553824)) (lf 3539327)) (node (node (lf 6375596055) (lf 1144008871808630828) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103492969715548186) (lf 14161584323) (lf 14161584323)) (node (lf 2023543) (lf 7453376403172240179226) (lf 2023543) (lf 2023543)) (lf 13691347020))) (node (node (node (lf 1105927) (lf 10201137176) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 8265096208204882935862) (lf 1351817) (lf 1351817)) (node (lf 1695823) (lf 9127575560) (lf 1695823) (lf 1695823)) (node (lf 3424537) (lf 7453277332776530870314) (lf 3424537) (lf 3424537))) (node (node (lf 11879456909) (lf 100062269456412) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 139653010145376) (lf 11879686289) (lf 11879686289)) (node (lf 135254360342726) (lf 82473304375316) (lf 135254360342726) (lf 135254360342726)) (node (lf 3342673) (lf 130855440597066) (lf 3342673) (lf 3342673))) (node (node (lf 18143619768341) (lf 819749696892747820) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1144026463994839116) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 93468555034646) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 963853892201398296)) (node (node (lf 53330676293661) (lf 119858847760436) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366530) (lf 2007134) (lf 116561924366530) (lf 116561924366530)) (node (lf 25233924214) (lf 7305703374689027883040) (lf 25233924214) (lf 25233924214)) (lf 983051))) (node (node (node (lf 684626317392527492) (lf 83569595187224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288703019) (lf 1144014369366786102) (lf 3288703019) (lf 3288703019)) (node (lf 16040714439) (lf 6272586616372495335436) (lf 16040714439) (lf 16040714439)) (node (lf 3293473) (lf 101166881685552) (lf 3293473) (lf 3293473))) (node (node (lf 12013707411) (lf 1008911876090232860) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 7896161332227578953792) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 87970862596116) (lf 15101305051) (lf 15101305051)) (lf 3375457)) (node (node (lf 6789122479188201341064) (lf 8043645201829859950636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864796144030826654) (lf 981902373356781654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13503584176538181550126) (lf 909809594409762838) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060515868)) (node (node (lf 1008911880453079184) (lf 1144013269854912564) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140754603131118) (lf 7674737335355692335136) (lf 140754603131118) (lf 140754603131118)) (lf 116557293076564)))) (node (node (node (node (lf 1597575) (lf 981868287690506264) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 981883682867068980) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 7231862342004387381256) (lf 120410282221763) (lf 120410282221763)) (node (lf 3547567) (lf 104464611000356) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 9371954879332323426328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 116561923440716) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 93467883945996) (lf 14295916739) (lf 14295916739)) (node (lf 3424565) (lf 13289062470) (lf 3424565) (lf 3424565))) (node (node (lf 117108257235077) (lf 117654455762972) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578662) (lf 1144030862041055304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 891813891221798932) (lf 53332689952801) (lf 53332689952801)) (lf 3424633)) (node (node (lf 1279039888305635340) (lf 9371900847131911159852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7121298999747529801888) (lf 1144037459110969440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023669) (lf 7453277323980437848090) (lf 2023669) (lf 2023669)) (lf 98965107179572))) (node (node (node (lf 4630814725) (lf 7527082313574408159256) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 12214796342) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 7453340364479616499720) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260687) (lf 7453340380972290916390) (lf 3260687) (lf 3260687))) (node (node (lf 1140957193) (lf 918833285130780700) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 123159664394326) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 107761535320076) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3506497) (lf 12751454270) (lf 3506497) (lf 3506497))) (node (node (lf 84023517546408279781031942) (lf 7822230229749414133804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 963882477154910284) (lf 12953526455) (lf 12953526455)) (node (lf 1859779) (lf 7305604289999667413014) (lf 1859779) (lf 1859779)) (lf 117656804573195)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1103492970520854566) (lf 15235342531) (lf 15235342531)) (node (lf 8121147447) (lf 114359544709146) (lf 8121147447) (lf 8121147447)) (lf 14630469643))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 8265105215404137693238) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 6124985642184786214924) (lf 7449747535) (lf 7449747535)) (node (lf 3244315) (lf 7453340383171314171946) (lf 3244315) (lf 3244315))) (node (node (lf 11879587985) (lf 13690830876) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 983142) (lf 12953460881) (lf 12953460881)) (node (lf 135254360244374) (lf 7010456383720266088468) (lf 135254360244374) (lf 135254360244374)) (lf 3490133)) (node (node (lf 1261025489527685140) (lf 11543314476) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956079) (lf 963886876543598676) (lf 69823350956079) (lf 69823350956079)) (node (lf 15973761226) (lf 909828289865531414) (lf 15973761226) (lf 15973761226)) (lf 83571944390680)) (node (node (lf 87046200935750735069642768) (lf 12080578612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284410613892) (lf 5903588682303826657288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2105565) (lf 882806692772347936) (lf 2105565) (lf 2105565)) (lf 17046790270))) (node (node (node (lf 614411) (lf 918817893578801176) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 117660629778496) (lf 3288702989) (lf 3288702989)) (node (lf 53331750363153) (lf 7453178237092054122508) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227943) (lf 107763951239216) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 1144019866924613660) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 954868680964603968) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305037) (lf 7453223277486374420500) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 828750302635262088) (lf 918828887084433452) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9371810785588483047582) (lf 1008923971121053782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114718415) (lf 130851950936086) (lf 17114718415) (lf 17114718415)) (lf 11543863340)) (node (node (lf 2617548835) (lf 918833286741590068) (lf 2617548835) (lf 2617548835)) (node (lf 113263053914246) (lf 7305586267904576503816) (lf 113263053914246) (lf 113263053914246)) (node (lf 140204243271870) (lf 10738188320) (lf 140204243271870) (lf 140204243271870)) (lf 117656804851798))))) (node (node (node (node (node (lf 286725) (lf 123154362990688) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8265096207105371308084) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 828747002958528520) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105537) (lf 7305676355290286866468) (lf 2105537) (lf 2105537))) (node (node (lf 1155085) (lf 954846691940007960) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 12885884992) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206733) (lf 7305631306099873546252) (lf 15101206733) (lf 15101206733)) (node (lf 3195179) (lf 114361021104176) (lf 3195179) (lf 3195179))) (node (node (lf 29139004465171) (lf 139646433034268) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 1008911876358930496) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701915) (lf 91269397528596) (lf 69825498701915) (lf 69825498701915)) (lf 3162479)) (node (node (lf 10404368998033136959498) (lf 8043699245025388494892) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 1144031961552978006) (lf 175926223028256) (lf 175926223028256)) (node (lf 1958065) (lf 7453205266386399789082) (lf 1958065) (lf 1958065)) (lf 1144008871808172043))) (node (node (node (lf 1597587) (lf 1143997876691763224) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 1144013269855141940) (lf 12148121765) (lf 12148121765)) (node (lf 14698504387) (lf 7453250292487068925960) (lf 14698504387) (lf 14698504387)) (node (lf 3260681) (lf 909817290991157284) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 94562832187420) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 13691043916) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 96766418878476) (lf 14698569923) (lf 14698569923)) (node (lf 3424567) (lf 114361558089808) (lf 3424567) (lf 3424567))) (node (node (lf 954862087250813074) (lf 123152148201500) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505322663) (lf 119854821228616) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556703776) (lf 7453367392674450538516) (lf 193520556703776) (lf 193520556703776)) (lf 3187075)) (node (node (lf 2214846487) (lf 981879283478380588) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 16442785800) (lf 1597507) (lf 1597507)) (node (lf 2023603) (lf 936849887898239002) (lf 2023603) (lf 2023603)) (lf 12886007872))) (node (node (node (lf 10000375941) (lf 9371756720948718764056) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 8265006136212335362102) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301325) (lf 107761266884616) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162391) (lf 108862791794726) (lf 3162391) (lf 3162391))) (node (node (lf 3288473609) (lf 98964099989532) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 14630551642) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641470535) (lf 9396011020) (lf 52232641470535) (lf 52232641470535)) (node (lf 3424585) (lf 114362363281476) (lf 3424585) (lf 3424585))) (node (node (lf 118209782145171) (lf 9371756731943835041836) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 9371927886321861476428) (lf 12416622745) (lf 12416622745)) (node (lf 61029808365639) (lf 7305631311597431685142) (lf 61029808365639) (lf 61029808365639)) (lf 810731504870522904)) (node (node (lf 1318945) (lf 819754094939258932) (lf 1318945) (lf 1318945)) (node (lf 46734143692867) (lf 2007224) (lf 46734143692867) (lf 46734143692867)) (node (lf 7986798647) (lf 90170691190816) (lf 7986798647) (lf 7986798647)) (lf 819207))) (node (node (node (lf 1122313) (lf 864774696171208728) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 981884781036519478) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 7305577262904345001996) (lf 7449731143) (lf 7449731143)) (node (lf 3440925) (lf 909820589526040618) (lf 3440925) (lf 3440925))) (node (node (lf 1543675923) (lf 819228) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 105559961960512) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275482) (lf 6493974571253223391252) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359067)) (node (node (lf 88520954929289) (lf 123156845821996) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372719) (lf 9371927890719907987540) (lf 106115691372719) (lf 106115691372719)) (node (lf 827437) (lf 7305793441184017317910) (lf 827437) (lf 827437)) (lf 229387)) (node (node (lf 106113677861009) (lf 8043645206227906461748) (lf 106113677861009) (lf 106113677861009)) (node (lf 47834058006599) (lf 76974940848136) (lf 47834058006599) (lf 47834058006599)) (node (lf 140753864720572) (lf 101165807943712) (lf 140753864720572) (lf 140753864720572)) (lf 116557561364552)))) (node (node (node (node (lf 1106053) (lf 9329115236) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 9371900851529957670964) (lf 15235080355) (lf 15235080355)) (node (lf 1477220814650114056) (lf 828750301493461000) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139))) (node (node (lf 112711552868493) (lf 963853891194765336) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 14362001480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7453223273088327909388) (lf 1728595) (lf 1728595)) (node (lf 3178801) (lf 909831590682116158) (lf 3178801) (lf 3178801))) (node (node (lf 46732801155093) (lf 1144026463994478620) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 105561170149440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701855) (lf 93468420816916) (lf 69825498701855) (lf 69825498701855)) (lf 3482023)) (node (node (lf 119857170497674) (lf 918828890037256236) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691389089) (lf 119854821310554) (lf 106115691389089) (lf 106115691389089)) (node (lf 140753461969072) (lf 90170288537626) (lf 140753461969072) (lf 140753461969072)) (lf 12080734260))) (node (node (node (lf 1409359877) (lf 7822194189957278826520) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 909828288926007304) (lf 44535388921869) (lf 44535388921869)) (node (lf 3195149) (lf 7453250308979743342630) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 1008900880973791260) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (node (lf 186922681647172) (lf 936849886958714892) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277119) (lf 7305793463174249873470) (lf 3277119) (lf 3277119))) (node (node (lf 1237015) (lf 8053882908) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8053882952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709823778976) (lf 7453376399873705295892) (lf 123709823778976) (lf 123709823778976)) (lf 3383707)) (node (node (lf 4228112411) (lf 9371954890327439704108) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 16442884116) (lf 5570617411) (lf 5570617411)) (node (lf 1108019663920054450) (lf 855768597904474138) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1138760))) (node (node (node (lf 13221666949) (lf 819738701776470040) (lf 13221666949) (lf 13221666949)) (node (lf 1450149) (lf 918834387595395126) (lf 1450149) (lf 1450149)) (node (lf 990906280989769868) (lf 111059801817096) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3293463) (lf 11140841510) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 918834384642424860) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 15033204832) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 7231799298206673846292) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293515) (lf 13288325190) (lf 3293515) (lf 3293515))) (node (node (lf 7896026202252887867526) (lf 7822239236948668891180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 112158239916108) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 7453232285785140805654) (lf 61029808136231) (lf 61029808136231)) (lf 10201686040)) (node (node (lf 35736342732825) (lf 112162266251316) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 16443293766) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577650871) (lf 7453250305681208459296) (lf 16577650871) (lf 16577650871)) (lf 1138790))) (node (node (node (lf 9740205138888510980100) (lf 9371810764144247308312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 100062404050998) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7305586270103599759372) (lf 16040730831) (lf 16040730831)) (node (lf 3211553) (lf 909828291610361904) (lf 3211553) (lf 3211553))) (node (node (lf 5570224147) (lf 918839882200645660) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 918839883945574464) (lf 12148170915) (lf 12148170915)) (node (lf 120960977551514) (lf 7305631310497920057364) (lf 120960977551514) (lf 120960977551514)) (lf 3277151)) (node (node (lf 101715631349909) (lf 864785691287486508) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 116556286427220) (lf 140200686117023) (lf 140200686117023)) (node (lf 69826438291503) (lf 108861718052886) (lf 69826438291503) (lf 69826438291503)) (lf 116557561364508)) (node (node (lf 864779649745617040) (lf 981883680853655604) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56630687883331) (lf 7231790284410349322248) (lf 56630687883331) (lf 56630687883331)) (node (lf 1720444884563640382) (lf 7674728328156437577760) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 112159514984524)))) (node (node (node (node (lf 1597573) (lf 10200776728) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8265123228703135580212) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 7674566185375712411656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 1008889886126374936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 835656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151171) (lf 91268860657676) (lf 5839151171) (lf 5839151171)) (node (lf 3309873) (lf 13154844740) (lf 3309873) (lf 3309873))) (node (node (lf 117108257235091) (lf 116556286296092) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 112158239719496) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 96766955749396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619)) (node (node (lf 15944730714125) (lf 8265096202707324796972) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 123152148234336) (lf 106115557171361) (lf 106115557171361)) (node (lf 811059) (lf 7453250302382673575962) (lf 811059) (lf 811059)) (lf 963869285364187188))) (node (node (node (lf 2483134469) (lf 9371720692151699734552) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167947789) (lf 1071957875511640072) (lf 5167947789) (lf 5167947789)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 819754091852234780) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 14228062292) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 7453340366678639755276) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375425) (lf 108864402407486) (lf 3375425) (lf 3375425))) (node (node (lf 84022336846697872777953286) (lf 7084360466799689891884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 954875277900152908) (lf 106115288719541) (lf 106115288719541)) (node (lf 1153045214430625952) (lf 114359142055956) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 83571943604235)) (node (node (lf 6375858207) (lf 94566053888044) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 16442982432) (lf 15235326147) (lf 15235326147)) (node (lf 8523817079) (lf 7674737332057157451802) (lf 8523817079) (lf 8523817079)) (lf 14227767303))) (node (node (node (lf 73735) (lf 112160387203096) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 954863183272247350) (lf 1515697) (lf 1515697)) (node (lf 5436465227) (lf 130851011411976) (lf 5436465227) (lf 5436465227)) (node (lf 3490073) (lf 96768432144426) (lf 3490073) (lf 3490073))) (node (node (lf 14026940557) (lf 1144014369366392860) (lf 14026940557) (lf 14026940557)) (node (lf 1450157) (lf 835684) (lf 1450157) (lf 1450157)) (node (lf 118211594469526) (lf 8781325800401094754324) (lf 118211594469526) (lf 118211594469526)) (node (lf 3375445) (lf 13959413840) (lf 3375445) (lf 3375445))) (node (node (lf 13745439023113) (lf 819749698234925100) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 8043744303011894837332) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400238163494748198) (lf 7305703369191469744150) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1008889888475185176)) (node (node (lf 53328528744465) (lf 123157382692916) (lf 53328528744465) (lf 53328528744465)) (node (lf 954875284410613892) (lf 16443621486) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 25233924214) (lf 7453277327278972731424) (lf 25233924214) (lf 25233924214)) (lf 1138808))) (node (node (node (lf 106507) (lf 83570937364504) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 12885491776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 828747003226963980) (lf 1712209) (lf 1712209)) (node (lf 3227941) (lf 7453340386469849055280) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 105559827677212) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 8043735284817523802176) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832853205) (lf 8781370836397368541204) (lf 14832853205) (lf 14832853205)) (lf 3408225)) (node (node (lf 720660063086346376) (lf 864785693166534700) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1144019871287656622) (lf 981902374564741206) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2089199) (lf 8781559988681230073878) (lf 2089199) (lf 2089199)) (lf 9328951324)) (node (node (lf 8265006124671624741008) (lf 7822338320538517733428) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768159698950) (lf 81372987424776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153061708850118846) (lf 108862389141536) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 1008923973335646294)))) (node (node (node (node (lf 1204363) (lf 1008889885857382424) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 9371927873127721943092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 7453223270889304653832) (lf 13758980291) (lf 13758980291)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707))) (node (node (lf 1187979) (lf 1143997876692353048) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 117661435084876) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 828759097855049740) (lf 14295916691) (lf 14295916691)) (node (lf 3506485) (lf 108863999950918) (lf 3506485) (lf 3506485))) (node (node (lf 117110136316053) (lf 117655797940252) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578646) (lf 981902372551442504) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 909828289731313684) (lf 193520556818512) (lf 193520556818512)) (lf 3449251)) (node (node (lf 1279038238836817932) (lf 8043744281021662281772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595545776) (lf 1144037459111116896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2007267) (lf 96767358402586) (lf 2007267) (lf 2007267)) (lf 98965375615028))) (node (node (node (lf 9463472261) (lf 8043591147639215128600) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 139650191573046) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 7674701293364533772296) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293455) (lf 104464745218086) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 954862082686615580) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 14362116182) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 7453376395475658784780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3522881) (lf 130854635290686) (lf 3522881) (lf 3522881))) (node (node (lf 100615582834835) (lf 8043591158634331406380) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 963882478497087564) (lf 106115288719513) (lf 106115288719513)) (node (lf 1859747) (lf 7453178242589612261398) (lf 1859747) (lf 1859747)) (lf 123154362793995)) (node (node (lf 10671579287) (lf 819754093060210740) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 16443031590) (lf 14161633475) (lf 14161633475)) (node (lf 8523800679) (lf 10335535130) (lf 8523800679) (lf 8523800679)) (lf 14630871130))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 963870382527004726) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727)) (node (lf 3277083) (lf 104465013653546) (lf 3277083) (lf 3277083))) (node (node (lf 14027071633) (lf 14227767324) (lf 14027071633) (lf 14027071633)) (node (lf 1581233) (lf 17046683750) (lf 1581233) (lf 1581233)) (node (lf 1108003719927611542) (lf 7305604288900155785236) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3539285)) (node (node (lf 1261025489527668744) (lf 112161729380396) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956063) (lf 9371909876321398472788) (lf 69823350956063) (lf 69823350956063)) (node (lf 15973761194) (lf 12349259798) (lf 15973761194) (lf 15973761194)) (lf 98965106622492)) (node (node (lf 87046201075363972919787536) (lf 139650057355316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 116561924366468) (lf 828739306377019400) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105533) (lf 891813892027105312) (lf 2105533) (lf 2105533)) (lf 105557948628999))) (node (node (node (lf 1155211) (lf 9371864807339775852568) (lf 1155211) (lf 1155211)) (node (lf 3020201997) (lf 119859653066816) (lf 3020201997) (lf 3020201997)) (node (lf 12396576851988690042896) (lf 7674539165976971395084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260711) (lf 7453376415266868084784) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 112155286896668) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 9371900858127027437632) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832804045) (lf 6494001592850987663380) (lf 14832804045) (lf 14832804045)) (lf 3539297)) (node (node (lf 1269787) (lf 94564711465004) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 1008923972329013334) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114718383) (lf 6125039693076896153626) (lf 17114718383) (lf 17114718383)) (lf 918828891312324652)) (node (node (lf 2885984291) (lf 918833288083767348) (lf 2885984291) (lf 2885984291)) (node (lf 117661100425350) (lf 7453160220494521352200) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105599) (lf 7305658340891777351716) (lf 2105599) (lf 2105599)) (lf 123152013983751))))) (node (node (node (node (node (lf 548869) (lf 1144037459715145824) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 954862083760619572) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 7453178234893030866952) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248821441) (lf 7453250307880231714852) (lf 17248821441) (lf 17248821441))) (node (node (lf 80999653353768227677749252) (lf 9371900836136794882072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 139650862661696) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432081) (lf 7453205258689818394636) (lf 14027432081) (lf 14027432081)) (node (lf 3244331) (lf 11811930160) (lf 3244331) (lf 3244331))) (node (node (lf 46732801122323) (lf 981896874993221660) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 1008911877701107776) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001999) (lf 8781397857995132813332) (lf 53332690001999) (lf 53332690001999)) (lf 3285391)) (node (node (lf 120407194820755) (lf 8265060173910305767468) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926222913568) (lf 1008926170010091610) (lf 175926222913568) (lf 175926222913568)) (node (lf 2105553) (lf 7674566195271317061658) (lf 2105553) (lf 2105553)) (lf 819754097288069172))) (node (node (node (lf 1597603) (lf 6641602569237720039448) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 1144013269855158324) (lf 11611185285) (lf 11611185285)) (node (lf 8043708269824413548682) (lf 96766150443016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 918828887084204060) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 13691191372) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 855785093665898508) (lf 14698569875) (lf 14698569875)) (node (lf 3522871) (lf 1071971072872398928) (lf 3522871) (lf 3522871))) (node (node (lf 7822230218758660702340) (lf 123153356161052) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 1144034160575987784) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890896033) (lf 7674728321559367811092) (lf 123709890896033) (lf 123709890896033)) (lf 3219847)) (node (node (lf 4228128799) (lf 981879284820557868) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1103490769752735756) (lf 4765294659) (lf 4765294659)) (node (lf 1859795) (lf 12349292570) (lf 1859795) (lf 1859795)) (lf 12886040640))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 864791190724673590) (lf 1450151) (lf 1450151)) (node (lf 121509793800333) (lf 7453376393276635529224) (lf 121509793800333) (lf 121509793800333)) (node (lf 3211543) (lf 8781541983078813581350) (lf 3211543) (lf 3211543))) (node (node (lf 5435957257) (lf 1144013269854748700) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 14630568026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 130851279847436) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457353) (lf 13154107460) (lf 3457353) (lf 3457353))) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 1008918473428697164) (lf 12953526425) (lf 12953526425)) (node (lf 61029808365607) (lf 87970996813846) (lf 61029808365607) (lf 61029808365607)) (lf 810731505138958360)) (node (node (lf 35736342749213) (lf 9371765743541136310324) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412161093) (lf 16443228222) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986667575) (lf 7305658338692754096160) (lf 7986667575) (lf 7986667575)) (lf 819211))) (node (node (node (lf 40133852209157) (lf 7896071238244798824472) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611234467) (lf 981884782378696758) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 7453151215494289850380) (lf 7449862223) (lf 7449862223)) (node (lf 3490077) (lf 8781559999676346351658) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 835612) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 105561169920064) (lf 3557187619) (lf 3557187619)) (node (lf 1558295504352788506) (lf 828750302298767380) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391835)) (node (node (lf 101715631349911) (lf 11543543852) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691372703) (lf 1008922871475208276) (lf 106115691372703) (lf 106115691372703)) (node (lf 630829) (lf 7674728322658879438870) (lf 630829) (lf 630829)) (lf 1138716)) (node (node (lf 123705863905425) (lf 864790091213045812) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630151028807) (lf 5682263782215928414216) (lf 56630151028807) (lf 56630151028807)) (node (lf 2089087) (lf 1071957877122252832) (lf 2089087) (lf 2089087)) (lf 123154362794056)))) (node (node (node (node (lf 1138821) (lf 9060679782) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8043744285419708792884) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 7231844327605877866504) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3227907) (lf 7453277329477995986980) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 9371909843336049639448) (lf 112711552835717) (lf 112711552835717)) (node (lf 846773498580123812) (lf 14630469704) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 90169349013516) (lf 5839167571) (lf 5839167571)) (node (lf 3211569) (lf 12752191550) (lf 3211569) (lf 3211569))) (node (node (lf 46732801187861) (lf 981901273039798300) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 954875276826345544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938767) (lf 7231916391796985692180) (lf 52232909938767) (lf 52232909938767)) (lf 3359091)) (node (node (lf 981871590588432522) (lf 9371864818334892130348) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744825) (lf 1144034160576069722) (lf 141300197744825) (lf 141300197744825)) (node (lf 974931) (lf 7305658335394219212826) (lf 974931) (lf 974931)) (lf 98965375221812))) (node (node (node (lf 2483101701) (lf 8043555118842196099096) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 116560447045686) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 936849886690279432) (lf 42336231399437) (lf 42336231399437)) (node (lf 3244301) (lf 7305703377987562766374) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 94564711235612) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 12349177868) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309887) (lf 7674728344649111994430) (lf 3309887) (lf 3309887))) (node (node (lf 30238247673875) (lf 139646433263644) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 139646433263688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589652128) (lf 108861583835156) (lf 140752589652128) (lf 140752589652128)) (lf 3441023)) (node (node (lf 6375596059) (lf 94564845912108) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1103490770423824406) (lf 13356277955) (lf 13356277955)) (node (lf 2007253) (lf 7305793443383040573466) (lf 2007253) (lf 2007253)) (lf 13690830855))) (node (node (node (lf 13221798021) (lf 9371765728147973521432) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 9371864823832450269238) (lf 12416491657) (lf 12416491657)) (node (lf 990904631520952460) (lf 909801897828368392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3326231) (lf 130853024677926) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 963870381587218460) (lf 9731940489) (lf 9731940489)) (node (lf 1450159) (lf 15033221216) (lf 1450159) (lf 1450159)) (node (lf 118211661586583) (lf 7305586274501646270484) (lf 118211661586583) (lf 118211661586583)) (node (lf 3342667) (lf 130855172161606) (lf 3342667) (lf 3342667))) (node (node (lf 7896026205551422750854) (lf 8043600165833586163756) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 1144026463994675276) (lf 12685058221) (lf 12685058221)) (node (lf 65427854647335) (lf 91269531746326) (lf 65427854647335) (lf 65427854647335)) (lf 954846692946640920)) (node (node (lf 53328528777241) (lf 116560312827956) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 16443326538) (lf 117111747289283) (lf 117111747289283)) (node (lf 139654554370230) (lf 828759099197227040) (lf 139654554370230) (lf 139654554370230)) (lf 983047))) (node (node (node (lf 9731907717) (lf 918817891968155672) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 100063612010550) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7453160222693544607756) (lf 13893198023) (lf 13893198023)) (node (lf 3244321) (lf 936849889374634032) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 963875879145439260) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 918839885153534016) (lf 12148170899) (lf 12148170899)) (node (lf 990912328639266970) (lf 7453205263087864905748) (lf 990912328639266970) (lf 990912328639266970)) (lf 3318163)) (node (node (lf 101715094446217) (lf 7527136367765052981292) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551833775) (lf 1144030862041186388) (lf 140200551833775) (lf 140200551833775)) (node (lf 1648378493358686254) (lf 7674755344256643710998) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 117656804573212)) (node (node (lf 1008894837821472912) (lf 1008905279020531764) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 7305577260705321746440) (lf 56630687948871) (lf 56630687948871)) (node (lf 1720444884563509310) (lf 107762877497376) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 963886877550231636)))) (node (node (node (node (lf 1204359) (lf 83567715778584) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 981883681524891700) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175202411205714526218) (lf 87970057289736) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3449251) (lf 12349374500) (lf 3449251) (lf 3449251))) (node (node (lf 918828891648401546) (lf 1008889886260592664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846773498580074636) (lf 983112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 828755799320117260) (lf 14430150867) (lf 14430150867)) (node (lf 3375413) (lf 107764488323140) (lf 3375413) (lf 3375413))) (node (node (lf 117110136283283) (lf 1144030862041055260) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1144026463994478664) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424395685918) (lf 8781442893991406600212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375481)) (node (node (lf 18143888187405) (lf 954857685714108460) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 123153356193888) (lf 106115288670369) (lf 106115288670369)) (node (lf 679987) (lf 93468823470106) (lf 679987) (lf 679987)) (lf 98962757812231))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 12214632502) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 7231979435594699227144) (lf 114912724082885) (lf 114912724082885)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 12080021532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 104463000387596) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408193) (lf 111063425695806) (lf 3408193) (lf 3408193))) (node (node (lf 84023517438318590189256710) (lf 810742495758942252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 954875279242330188) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 9932881940) (lf 1859683) (lf 1859683)) (lf 100064618266635)) (node (node (lf 10805829787) (lf 1144008871808647212) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 16443015204) (lf 13624729795) (lf 13624729795)) (node (lf 8121147495) (lf 108861986488346) (lf 8121147495) (lf 8121147495)) (lf 14227767307))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 954863184614424630) (lf 1450121) (lf 1450121)) (node (lf 5436465223) (lf 5534689831825006821388) (lf 5436465223) (lf 5436465223)) (node (lf 3162395) (lf 909828291207708714) (lf 3162395) (lf 3162395))) (node (node (lf 10805715081) (lf 12885426204) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 983140) (lf 12953460909) (lf 12953460909)) (node (lf 135254360342678) (lf 6493947549655459119124) (lf 135254360342678) (lf 135254360342678)) (lf 3391829)) (node (node (lf 18143619768329) (lf 9371765739143089799212) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211743) (lf 8265105231896812109908) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040878283) (lf 7453277321781414592534) (lf 16040878283) (lf 16040878283)) (lf 83571944226840)) (node (node (lf 53330676293657) (lf 12080414772) (lf 53330676293657) (lf 53330676293657)) (node (lf 112163408068740) (lf 5460866824533992112136) (lf 112163408068740) (lf 112163408068740)) (node (lf 3080313) (lf 96767761055776) (lf 3080313) (lf 3080313)) (lf 17046683655))) (node (node (node (lf 221195) (lf 7822338305145354944536) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 112163071557696) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 7010456379322219577356) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162407) (lf 104465416306736) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 105559961894940) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8265096213702441074752) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 828752501322055700) (lf 14832853197) (lf 14832853197)) (lf 3440993)) (node (node (lf 828746454143238280) (lf 864785694508711980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019871287656606) (lf 9371927891819419615318) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1958095) (lf 114359276273686) (lf 1958095) (lf 1958095)) (lf 11543085063)) (node (node (lf 1008911880453030032) (lf 8043699249423435006004) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 118211393151171) (lf 828744803935240200) (lf 118211393151171) (lf 118211393151171)) (node (lf 140754603131070) (lf 111061412429856) (lf 140754603131070) (lf 140754603131070)) (lf 117657073123414)))) (node (node (node (node (lf 1335435) (lf 83569594826776) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1008905279289163828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698520779) (lf 90169080578056) (lf 14698520779) (lf 14698520779)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 810742494416699420) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 119860458373196) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 7305703363693911605260) (lf 14698602707) (lf 14698602707)) (node (lf 3522869) (lf 1071965575314260038) (lf 3522869) (lf 3522869))) (node (node (lf 117110136283269) (lf 119853479051292) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503480342) (lf 1008923970718318664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556818464) (lf 936849887495585812) (lf 193520556818464) (lf 193520556818464)) (lf 3473785)) (node (node (lf 1279039888305586188) (lf 963864884968865836) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933595480224) (lf 139646433427556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007251) (lf 855785094605422618) (lf 2007251) (lf 2007251)) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 810731502521712664) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 7822284278442500816950) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849485) (lf 104462731952136) (lf 121509793849485) (lf 121509793849485)) (node (lf 3326223) (lf 7305793449980110340134) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 981883680853491740) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 14362280022) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 108861046964236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 8264952087519248678956) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 9371909871923351961676) (lf 12416639129) (lf 12416639129)) (node (lf 6778806309) (lf 84672461881366) (lf 6778806309) (lf 6778806309)) (lf 9060679691)) (node (node (lf 12819095707) (lf 7527091336166825705524) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1103492970789290026) (lf 15235375299) (lf 15235375299)) (node (lf 8523800663) (lf 828752502127362080) (lf 8523800663) (lf 8523800663)) (lf 15033171975))) (node (node (node (lf 1237127) (lf 10201366552) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 963870382661222454) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 828743704692031500) (lf 6375989323) (lf 6375989323)) (node (lf 3293467) (lf 7453376411968333201450) (lf 3293467) (lf 3293467))) (node (node (lf 14027202705) (lf 14362001436) (lf 14027202705) (lf 14027202705)) (node (lf 1450129) (lf 17046683768) (lf 1450129) (lf 1450129)) (node (lf 1794139) (lf 7453178241490100633620) (lf 1794139) (lf 1794139)) (lf 3359063)) (node (node (lf 88520954929301) (lf 116559775957036) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719620923834398) (lf 8265123246295321624660) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15973564586) (lf 101165136855062) (lf 15973564586) (lf 15973564586)) (lf 98965375057948)) (node (node (lf 106113677910169) (lf 864790089333997620) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 2007261) (lf 909828290536620064) (lf 2007261) (lf 2007261)) (lf 963875882433953856))) (node (node (node (lf 1269899) (lf 8043735262827291246616) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 84671790792716) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3309863) (lf 108863462883376) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 116553870278684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 8043744292016778559552) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008927827197329612) (lf 7231871355800711905300) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3391845)) (node (node (lf 50029859676187) (lf 1144008871808401452) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581121) (lf 117655798054998) (lf 1581121) (lf 1581121)) (node (lf 17114718415) (lf 828750302701420570) (lf 17114718415) (lf 17114718415)) (lf 94567328940076)) (node (node (lf 2886000675) (lf 9371864822732938641460) (lf 2886000675) (lf 2886000675)) (node (lf 117661570228358) (lf 7674521149379438624776) (lf 117661570228358) (lf 117661570228358)) (node (lf 17249067233) (lf 7453232293481722200100) (lf 17249067233) (lf 17249067233)) (lf 123154362826848))))) (node (node (node (node (node (lf 286739) (lf 9328967780) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 954862083894837300) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 84671522357256) (lf 44535120437257) (lf 44535120437257)) (node (lf 3162371) (lf 93469494558756) (lf 3162371) (lf 3162371))) (node (node (lf 81000833945388945089052676) (lf 8043744270026546003992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 13690830920) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206673) (lf 7674566187574735667212) (lf 15101206673) (lf 15101206673)) (node (lf 3260715) (lf 130853695766576) (lf 3260715) (lf 3260715))) (node (node (lf 29139004497941) (lf 112156897542172) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 9371954901322555981888) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 7231889370199221420052) (lf 69825498701911) (lf 69825498701911)) (lf 3309935)) (node (node (lf 86871821664394) (lf 918828888695078956) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421881) (lf 1008926170144309338) (lf 106115691421881) (lf 106115691421881)) (node (lf 2105521) (lf 87971265249306) (lf 2105521) (lf 2105521)) (lf 12080701492))) (node (node (node (lf 7158066364012550996100) (lf 94568200896536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 105565330604086) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 882806691161735176) (lf 1679437) (lf 1679437)) (node (lf 3326217) (lf 11006623780) (lf 3326217) (lf 3326217))) (node (node (lf 1433739) (lf 954857684640038940) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 139651667968076) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 891813890684928012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162431) (lf 1507422) (lf 3162431) (lf 3162431))) (node (node (lf 954862087049461892) (lf 1144037459110920220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 123153356161096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345375905) (lf 107762072190996) (lf 141302345375905) (lf 141302345375905)) (lf 3416479)) (node (node (lf 6375612447) (lf 1008900881242652716) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 16442818572) (lf 5033730115) (lf 5033730115)) (node (lf 1859763) (lf 7453340374375221149722) (lf 1859763) (lf 1859763)) (lf 1105992))) (node (node (node (lf 13221601413) (lf 7084369463003828371480) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 8043699250522946633782) (lf 1515687) (lf 1515687)) (node (lf 990906280989769924) (lf 108860778528776) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3227927) (lf 111061815083046) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 12214255644) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381430800) (lf 14630715482) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12618104422856248672326) (lf 6124994653782087483412) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490121) (lf 130855037943876) (lf 3490121) (lf 3490121))) (node (node (lf 6715326495144419672198) (lf 7084369473998944649260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 1008918474770874444) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 56631493189671) (lf 7305649325995941199894) (lf 56631493189671) (lf 56631493189671)) (lf 10200743943)) (node (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505183301) (lf 1103490773510832196) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114783959) (lf 7453232291282698944544) (lf 17114783959) (lf 17114783959)) (lf 1138788))) (node (node (node (lf 9739988966106397196292) (lf 864774698050256920) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452195) (lf 1008906378800791606) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 81373255860236) (lf 14027448523) (lf 14027448523)) (node (lf 3522845) (lf 11409276970) (lf 3522845) (lf 3522845))) (node (node (lf 1812127763) (lf 983068) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 1144019866924679232) (lf 3557187603) (lf 3557187603)) (node (lf 120960977617098) (lf 7010483405318030360596) (lf 120960977617098) (lf 120960977617098)) (lf 3440987)) (node (node (lf 101715094462601) (lf 11543707692) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200686117047) (lf 1008922872817385556) (lf 140200686117047) (lf 140200686117047)) (node (lf 1957999) (lf 107762206408726) (lf 1957999) (lf 1957999)) (lf 9328721948)) (node (node (lf 123708011454617) (lf 918833285130944564) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 5903624711100845686792) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438225983) (lf 104464342564896) (lf 69826438225983) (lf 69826438225983)) (lf 139646433034247)))) (node (node (node (node (lf 1204357) (lf 139647037456504) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 963869283015376948) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 7305631303900850290696) (lf 1663051) (lf 1663051)) (node (lf 3260675) (lf 96768029491236) (lf 3260675) (lf 3260675))) (node (node (lf 774698310208405636) (lf 8265123213309972791320) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 15033172040) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 7305658327697637818380) (lf 6107603027) (lf 6107603027)) (node (lf 3244337) (lf 891820490707484740) (lf 3244337) (lf 3244337))) (node (node (lf 83418980732527781374738436) (lf 116554944118812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1008918473160097864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 7305703368091958116372) (lf 69825364451415) (lf 69825364451415)) (lf 3391859)) (node (node (lf 18143888236565) (lf 7896161321232462676012) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 1144034160576086106) (lf 106115691323553) (lf 106115691323553)) (node (lf 974899) (lf 7453232287984164061210) (lf 974899) (lf 974899)) (lf 954862086109429812))) (node (node (node (lf 4630585349) (lf 774702705502683160) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 12349145096) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260685) (lf 7453277330577507614758) (lf 3260685) (lf 3260685))) (node (node (lf 1433759) (lf 94566053412892) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 14227898452) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 101164465766412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326271) (lf 107764890763326) (lf 3326271) (lf 3326271))) (node (node (lf 30238650343447) (lf 6715425585324827770924) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 139646433280072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214430625952) (lf 111060607123476) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3506559)) (node (node (lf 4228112407) (lf 94566053871660) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 16442900502) (lf 13624713411) (lf 13624713411)) (node (lf 2007221) (lf 107762474844186) (lf 2007221) (lf 2007221)) (lf 13690830859))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515685) (lf 8043735279319965663286) (lf 1515685) (lf 1515685)) (node (lf 990906280989720716) (lf 114358336749576) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3408153) (lf 828759099868315690) (lf 3408153) (lf 3408153))) (node (node (lf 10805715085) (lf 981884780365135900) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 15033368672) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 7453160227091591118868) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178833) (lf 13556760650) (lf 3178833) (lf 3178833))) (node (node (lf 1253401) (lf 8264961094718503436332) (lf 1253401) (lf 1253401)) (node (lf 105565801316524) (lf 1144026463994691660) (lf 105565801316524) (lf 105565801316524)) (node (lf 13208400242012121219142) (lf 7453250300183650320406) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 954846693215076376)) (node (node (lf 35736342732817) (lf 117659824472116) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289221) (lf 16443375696) (lf 117111747289221) (lf 117111747289221)) (node (lf 25233924214) (lf 7010555469509138186272) (lf 25233924214) (lf 25233924214)) (lf 1106040))) (node (node (node (lf 10268778629) (lf 954846689523990552) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 1144014369366769718) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 82472767504396) (lf 16040714443) (lf 16040714443)) (node (lf 3277089) (lf 12349472816) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 981890277923356700) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9371864829330008408128) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 7674566191972782178324) (lf 120410617757850) (lf 120410617757850)) (lf 3342687)) (node (node (lf 101715631349897) (lf 7822284272944942678060) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551833759) (lf 981902373222563926) (lf 140200551833759) (lf 140200551833759)) (node (lf 1648386740299874350) (lf 111060741341206) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 119856096296988)) (node (node (lf 1008911880453079192) (lf 98962757976116) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98530627489893313900199942) (lf 7453151213295266594824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140204310388927) (lf 7453376406470775062560) (lf 140204310388927) (lf 140204310388927)) (lf 1008922873824018516)))) (node (node (node (node (lf 1335431) (lf 963853888912588824) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 981883681659109428) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 828752500516749320) (lf 13893214411) (lf 13893214411)) (node (lf 3514795) (lf 7305766427282834440228) (lf 3514795) (lf 3514795))) (node (node (lf 918828891447050372) (lf 1008889887468552216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 17046683720) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 7453250294686092181516) (lf 14698586323) (lf 14698586323)) (node (lf 3391797) (lf 936857586492899398) (lf 3391797) (lf 3391797))) (node (node (lf 99516071190661) (lf 981902372551442460) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579116744491030) (lf 116556286296136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 855785094202769428) (lf 1843297) (lf 1843297)) (lf 3408249)) (node (node (lf 1279039888305635348) (lf 954857687056285740) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197695649) (lf 1144037459110953056) (lf 141300197695649) (lf 141300197695649)) (node (lf 1666396739890462770) (lf 7305703371390492999706) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965107032116))) (node (node (node (lf 2483200005) (lf 810731500642664472) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 12214648886) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301387) (lf 7305766411889671651336) (lf 121510062301387) (lf 121510062301387)) (node (lf 3244303) (lf 12349390886) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 98960878764060) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364932) (lf 7305793435686459179020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3440961) (lf 114361960628286) (lf 3440961) (lf 3440961))) (node (node (lf 84023517546408279848181766) (lf 7527082324569524437036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 8043744298613848326220) (lf 101717107974297) (lf 101717107974297)) (node (lf 6913040483) (lf 7010456384819777716246) (lf 6913040483) (lf 6913040483)) (lf 112159246352395)) (node (node (lf 10805829783) (lf 1144008871808794668) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1103490771497566246) (lf 14161600707) (lf 14161600707)) (node (lf 8121147479) (lf 111061009776666) (lf 8121147479) (lf 8121147479)) (lf 14362001419))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 9371900852629469298742) (lf 1515657) (lf 1515657)) (node (lf 6376005711) (lf 5903624713299868942348) (lf 6376005711) (lf 6376005711)) (node (lf 3195163) (lf 12349423658) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 589852) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 17046683748) (lf 11879686289) (lf 11879686289)) (node (lf 1108003719927611542) (lf 828747003763834900) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424597)) (node (node (lf 18143619751945) (lf 105564659515436) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 963886875201421396) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040681643) (lf 96767089967126) (lf 16040681643) (lf 16040681643)) (lf 83571944243224)) (node (node (lf 87045020344130017658339344) (lf 12080431156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 116561454579844) (lf 5682227753418909384712) (lf 116561454579844) (lf 116561454579844)) (node (lf 2105589) (lf 855785095008075808) (lf 2105589) (lf 2105589)) (lf 17046683659))) (node (node (node (lf 352267) (lf 8043699234030272217112) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395977) (lf 7305604284502109274124) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211559) (lf 7305793455477668479024) (lf 3211559) (lf 3211559))) (node (node (lf 12013723795) (lf 105561169854492) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 954868680830386240) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305045) (lf 7305649324896429572116) (lf 15101305045) (lf 15101305045)) (lf 3490145)) (node (node (lf 828750302635278472) (lf 9371810775139363586092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019871287591070) (lf 1008923970986836054) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1958063) (lf 10067099670) (lf 1958063) (lf 1958063)) (lf 11543085067)) (node (node (lf 1335331) (lf 8265060178308352278580) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 7231799291609604079624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 140754603065534) (lf 114359947362336) (lf 140754603065534) (lf 140754603065534)) (lf 117656804704342)))) (node (node (node (node (lf 1597579) (lf 83569729044504) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 98962892423220) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 7453232278088559411208) (lf 13893198019) (lf 13893198019)) (node (lf 3211529) (lf 7674755351953225105444) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 819749693805658140) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 7453277316283856453644) (lf 14430134467) (lf 14430134467)) (node (lf 3359031) (lf 13557497930) (lf 3359031) (lf 3359031))) (node (node (lf 810731505810817156) (lf 119854821228572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 1144031961552699464) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457250336) (lf 12349243412) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506553)) (node (node (lf 1302559) (lf 9371909854331165917228) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 139646433427558) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023651) (lf 891813891624452122) (lf 2023651) (lf 2023651)) (lf 954863185621057590))) (node (node (node (lf 11074084997) (lf 810731502655930392) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 7896071254737473241142) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 7453367386077380771848) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195157) (lf 107763280150566) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 98962757812252) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 139652339056726) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098999269653250196) (lf 111060070252556) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211591) (lf 8781541999571487998020) (lf 3211591) (lf 3211591))) (node (node (lf 118208171548823) (lf 810742497637990444) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 981896875664425036) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 693636812295585814) (lf 6778560549) (lf 6778560549)) (lf 83571943637016)) (node (node (lf 12819095703) (lf 7822239241346715402292) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1103490772168654896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523800631) (lf 7305649331493499338784) (lf 8523800631) (lf 8523800631)) (lf 15033171979))) (node (node (node (lf 1368199) (lf 10201530392) (lf 1368199) (lf 1368199)) (node (lf 1342097980676988938) (lf 963870383869182006) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7449731147) (lf 7010429357724455305228) (lf 7449731147) (lf 7449731147)) (node (lf 3326235) (lf 7674755355251759988778) (lf 3326235) (lf 3326235))) (node (node (lf 7674638256168252833928) (lf 14630469660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 918839882200711232) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 7674539170375017906196) (lf 52232909840411) (lf 52232909840411)) (lf 3424599)) (node (node (lf 84122774184073) (lf 117659287601196) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251527134608588390430) (lf 981901273710936148) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15168258218) (lf 104463671476246) (lf 15168258218) (lf 15168258218)) (lf 100064618266652)) (node (node (lf 123705863954585) (lf 7527136372163099492404) (lf 123705863954585) (lf 123705863954585)) (node (lf 47833655337027) (lf 7453115184498247565320) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007229) (lf 936849888300892192) (lf 2007229) (lf 2007229)) (lf 105562445217856))) (node (node (node (lf 1400971) (lf 954846690597830680) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 12885721152) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448525) (lf 828750301761896460) (lf 14027448525) (lf 14027448525)) (node (lf 3326247) (lf 111062486171696) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 123151745351708) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 963875880085143616) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7305658332095684329492) (lf 53332690034775) (lf 53332690034775)) (lf 3359079)) (node (node (lf 10404098780955983101962) (lf 7822338316140471222316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 1144031961552814166) (lf 35738356162593) (lf 35738356162593)) (node (lf 2105583) (lf 7010483408616565243930) (lf 2105583) (lf 2105583)) (lf 94567329103916)) (node (node (lf 3422871587) (lf 7896161325630509187124) (lf 3422871587) (lf 3422871587)) (node (lf 963883583311200390) (lf 82472499068936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17249067201) (lf 91270471270436) (lf 17249067201) (lf 17249067201)) (lf 123154631262304))))))
set_option maxRecDepth 524288 in
private def p25156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ea71ccc391f5a30e46d38e4687ff01841ff4da7854a015c03a8e6103fa32ce13086850e2619e47b14c399c7239cc6d38e59187232cc14d80751f753eb66c78d9918f2364c02b82a500e63eb281fc183207b196c1304fad9ec609bc7d6825e9fd315cc2fd85f68cb73fa432d503b80ea0a9418a8d5517f6353c6368fbb818607f41378fba8d5b1bb4356439f8bb217841cd4399873e176c1cc50398a0e266a366c6b10d9919563918654a06f038c0a88132a06b06dc05a5033827603f2778c0411de13d8613a80bd1ec101c602d8070a063053c038423380ae08ca817c0cb08ae0262816c24d051918e631c8098a057059c038502989be237a7d1cfa30111409e463835711a940960fc8230a0470c547b1447b813211ec31942cd859a02d2810c16503d5407e0f5852c8c13014c304501d84d60b0280dc507156d40661508f6285af0b5c05a4f8981323e2409a5017862a000a003c261000e05fa80ac2450b15404e0148088a0233f0c342500d88a6014c1d4900ca01f014c806c40507e13dae7b580988c7b18f404c500b8bce0d82802c09f014a4012804c63301313d9e7b382329fcb05ac09046ab8d560262387c7270e1e165a33ecfe50cf9400e0299002a00f3f0c347500588820242801c02d00cd40060aa80c10536000a7cac0c31ee30dfc163400380a63e54376867d0462001c0018f709f2b014c312864b1f290d7e2f3835e8d5718e438286aa9fff3e2c32c4f77801202647bb860a9ffb1bb43444ffb837e0ca27fcc0ed1f991b0635886c09f473e8c04c4ff78c6a02627facfc503ad01a602980b9010a01a47f9cfc30c593fc607381329fdf124427f84e29fdb13fc5cb4feb855a0dda12dc07704b53fa638286869fcf02143448fe58dda18c27f1c7190d6d3f862478f5c8c2f185c36c4f119e421472372c7270dc91c6638d87188c7718ec04c46d58e4e1b52340c6811e220b027efc23b06513f767a782f89fb7120c2c54fd98b7a141c2f64675837a0dea304cf630c1219d27ebc2db07353f561238330831301f40de81889fa7033c7c347298e561ca47a94fd188d602d27e7c0cd1f3d3b9e04f80a51dcd3f3602e81bf063e051a7e5c16f071603540f54fc98e461a027e3c7130cf13f163368fc38e2618827dbc0571f6d3f0602a80991f1204e2304c6090d160b1a7dfc33906f53ef6058837a9f233d3c2e8462b9f2218aa7ddc25d1f731a0c7c8cf9105853c1e01e8f069f6f00ac0334f519ea217427dac0c71f2d3ece392862a9f630a7c7cb4faf80ee015c0fe8f9b04ba3eb633b8fab8e4a1a0a7d4c0571f353e9e03d80d3011d3e960d081910132021c7d1c6330e4618a27d0c0bd04ea0b0a7cfc07b0076023a31bc63701313e7630982c29f3707f41194f99871607aa7cbc0990c66182434582c29f2b019c00081329f2718ac7c8c7250d193e3e040846701693e367c480988d271a4c04c4f8b8e26191a7c4c6470e2618da349c639040a04ca309c6130d253e1e03d8ee68c871c8c3214f8580aa00b406081551f07019c7afc0991ebe18727c0c37d058d3dfe382865a9efb06a40994f7b8e4619d27bcc7250cad3dde39286349ed73dac31d4f7581da051a7b9c6490e0a19ea7b8c13300ce3dbe32187230c3918fe392863e9edb0b6c1d04f6b84623da6309867c9ecf19f404c86130c753d9603e81889ec707f41184f61858202643458f5f8e4618ca773c043011d1a9604f80a106f5063603e818c86eb16cc773437386ea02bc1b9461989f612da105c6190d490826104820b0b553d762568f5b8db2174c30bc6170e3d186e30d87289eb3073428e4f5782820cb27aac5b50b9d3d4e2d985ec9ea30bec7a7c7170d2f1c9c34b4f498b5e3d2236ec6dd0c37186c38a85d288f71824367847a9e9b036c0f84f4b8b820f9c2634f4985d20c2a7a3c0ff05f53d162ca82fa9e8716cc2e94f418406009a36bc51d091a1bd436b84ac9e7f1bdc30b86b907053cf62df85ec9e7707541c1469f8e561a7a79cc6d50e4e1bca34cc1d10705185634c83830c2a1ada79bc2e305f53cd627a85e29e670f9c7664f31890a162a36bc71b0dad194e30b86528dc71cac3714f2f890e14ca796c72b0db9198e3318f2b8e361a622e2c5c502621322794c2b304d13c9e27a841d088d3c962e78f238a363c8638c871b0de93c7e24684aa9e3b003c01183d2997332e413a8e789e37080414082689e2f17642f084f71e2d3c662ec85e109f23c5e0f781ed03720e6a26cc3b509b13c56076811e9e270b0c33a8f118e461a2a1aec29d058a0d7434586a78e461a9a787c5ff1e1b0d2c2f14f0b814602c40f64f0980c20fe2783c05b01aa05a403842058e0a1922101c203040a16aa236c06108da0fe21fbc06108da0fda782c0d5036e058c0f544a781e6129a781c59f0b4a135228fc5030a3d3c0606a81b702c607b277fc15d1dfb03b40904efb89f2113a77cc09d03eb02a40f841ef83ea027c0f74ef7815e07c226cc08108da1092269c4d90b42134a293c5270a4a178a77acef509a53bbe04083af1ddd3bd62348ef380c20eb41fc4ef180b6035c0384eef886a119c2124eed88d20fda775c20704d11bf639386fc9dd313e42f14ee78ba217ac772c7151dc71cac3944ee18b6e174a76fc5b90ba53b7624c849b004d3b6e10382b104713b6627f8ed78922138276ac3e70811) (q (ReplayFast.packedGroup 6 0x5221fec5ad097d0fee2d684ba87f316b425b43f78b5a12f2185c5af06150c462d78310861316bc184418780fa061a0c5c07d03150fa603083fa86c301841fe421b82c23fe2080c3b507ed038602f8eda81330aec7e840079d6a0d8410d80071cfe0a7404c80e11b1e31e46c98d8300e609bc0fe8c8a81c303840808e6084bb3fd4033410180ea0a740fe82610d061c943468101018632fc13782c282030a746088c3917bd038603a829d1c56307c6e38c9101860644014826f0c91026673082c5036e0a7402e8077013233746c78c0518f200ac02b81fd018609bc12e86850d061a2438987250dda188433c868d0c621ab47b182c1010a053c0808355028e008c340409980ee0b140db829d00ba06ac30c81fd04c21a143898099028e053c0b28bb881330a7403b81fd04c21a0c39286350d0a1c4c33c860d00ae06ac01180e10cf6192c06180991f36114432b8193005600241f483f91975195e2288c65005200241f483f91a55192e5f7819317bd186603b8c911a0209bc072819304be196c0bf42c5836e01740ae8f74800f0d840038d991c5e394403a81ab054a07f413086890dda197473582c51ba613346888161099a3444076805d0c96051a266c07501ca063c0bf42c580ba06dc0b28656800f001c730428b8a72009a003c21b06c20a2c2668007058a30146c1861919ba05846d042c583fa01dc14e805d193e098434187250d1a1aac0b082c51bb91aae67682c584e20b12003c29d183e363c6e380c303560dfc0038d0102c238d2266c05d1c8e13346028d830c32337407681471b4203b4325c043023e3b9c182830305191866061829d02ae192c7db44cd83fa015c03b829d00ba098434187250c6a1a3464f86ab01da051c0a584cd018618641bf8df48c330a7416344cd813e03b402181ab053a01ec5d08c11189a031c81780991892118462284cd024202448028618993f0a7403b81fd04c21a0c39286350d0a1c4c33c86210c1a06ac02b80e50cf6063c60880c3005602647cd800900d611441d183e107f237ba355c29d00ee07f413086830e4a1a345f78f9519d9001e0ab818f000e075a145c077053a086c1b0828b03fa1aac0a7816502ba2ee4389868504c12ee63108c2b1a361ab60618fb68d5706dc02e8657828e003c32b468183fa015c03b86850d061c4c392860d0c4219e431a800900d63e6c04c83e108a20fe46d84647819e01ec04781eb0c8e0d2c1464657819e01ec048808f03da07ac30284f90696178c2cd855e8517086c1b08c1f0516059471a428b836e033c02e8147051606dc340428b801e030c5dc80cf051607ec6fe8647819e01ec048808f03da07ac14486051dd10a2e0078077053a01ec13086830e4a023c346901c84370d8410d8d991c5e394403a81ab054a07f413086890dda19741458c9f0c8e195c6e980bb03221ab41398e0d049a39aa32bc05d036e058c0a3464780ea0384076817f03263442145c6571cd5086e1b086470436095c72a421b853a01dc0fe828b0d56086c63c8d8304de322e12e86830e4a1a34162421b83fa0a7410d8ca91bba30e605e826f03221ab210dc1fd043609bc136824d1915086e0b3829d00ee098434187250d1a1a143898673058a321405e86ad0326086c01e8cec8d5b01dc13086890dda18c433d800101090b1614e82c4843732140c98ced01da047c17a83051b8200cc10d46ab83fa01dc14e8261019a3e7c13586570d061c94346829d1bba0b1606382c48caf00ec066805d20550a2e0fe8077053a017406a81b702c6051c07080ed0cae0a2c63c80bd04de097434187250d1a0b04340c37d03d50a2e0b181fd00ee0a7433d82610d063c14392868d051632a40c98d1a85170df41268393067e0a2c34086a984de09b464546818582209c49880bd020e319233dc077035640f40bf465781aa3c147808f9f0c0a0d2c816839a8c8f0a747158d8f0c8e371c1bf80c7053a19ec71a400780ee19bc33587050e4a1a1c32b80068cf701dc1268dfd03f609b434082608c8f01dc02e81b702c6051c00d800f01da34043238c91017a09bc01881930c933f9c12f464781aa2ee47828f011f3e0244302834b1dd10d86355836104ae3a2a1b0c6491b3238bc7288d5500ea06ac0738057054a07f418a82610d5a1a1434187130e4a191c354813906c2143c7404649853a192433d8c391a9e325c18a8c6d1c0a093472a4c6d817a015c0fc82751e2608c261cc29d00ee07f461c8c6d04c21a0c392868d04de02f41614c39862a07f403b8057053a32ca33dc29d1c56363c6a58c9100ee06ac073826f04be1a24376865d02fe06440c98dc71e0e3402324ce471ab2364c6a7864900b6033401d90308c930c5461c86490e0a19ec14e8e5500ae09348128e049ab307f403b8057053a098434287130cf2408c12b8d58987306ac02b83151fe10b161bf82c48d571aac75a46cf804a08a2319d02f08ae146431987230d9e11f2356c075207d1aae61c8e468c971884389868f1ee114463558fc10272144432586ad06c11aae287850d0d560d8261ccc3900ae0a946d383151a7635545fd8d4f00ea06ac0fe82610d061c9431a8d710186026481784651ada16046b94da7854a015c6d38c051b32364c69d80c300ee07f40d790011ec6000c6c1867902a61c4c66e86851fa609ac12e4c39987238e472383152076) (ReplayFast.packedGroup 6 0x2de18f80cf1c8e095c003838d016e30140eb8cdd043634ec0aa8c45049e36220ebc1fd0532055c13040b7863e033c1c68e47000e075c05b814f188a093c71040b7816e086c18281551add0c1605b8c450c6a19c413580430342015c14c8077012e109c31983051c4519c631a826b188a387c182c305193d19a601283d4816f2fbc12780b6871b00246c1431f871a391c0fe82570ce2031c18f8c050cd233740218cf8863f0e34338814f1c8e075c18f8043008a02da338c14f1c8e095c0048c051b0631140b58d8919160114318438d9c8e095c00386710d0e2ec4602866919ba086c69d81550dda3114189838d1b1119a60fe829902ae1ab4622861d1b123f2402286688d0f19c4723800703ae1a1c0078043008a3f3405b815702aa333a18fc1fd063d2fbe0ab8d2e8d0f18c46aa4671800e00246c181b91f31192e22b8e628c6b031c6a541d78012391c00381d70142027c06680d31892031c0d081fd00ae0a6403b86350c763da4309823106263e041b841d7800e391c00481d703fa010c18fc0c719f1075e18f814f0c9603345f7818f03ad192e18f814f018e07f402b829900ee192c5f7818f01ca356460d80450cd206843438fab1efe195c7fb818103b21404626464b829e07f414c803b0c9619a6318825a8c97031c0d08057053201dc3438fab1efe195c7fb8d2f031e03940ec81810a023b3a18fc64b019a312a0ebc09f0142031c0d0831f06e20df433481d68c6b115c626431f86260c7c31a8bfa8cd3027c05082990ce219a43098f811ae5192e063864b1ab2093c60d4d8f82d607aa6b9c1fd1ef608c46b8c31306e130e61378029187135560618d4a991707f414c825b0d0a3f0c64540099c8e0024695c0c304e2352a67cc299011e09ac392438d860a011464f809102520a2427d838d0bc532a62388ef299171ab46974c4581860a641368c8a816f07f414c80b704da33e4130c6ad0c3a3f241304c2b8c221a5205bc0c303fa0a64645825b19f21a147e186ac8013391c00480b68dbf09bc05e8d2a816f02dc05e8bdf04ae32a205bc1fd1ae6363c5ef40098012053c05b8707182102de0048007016e30ac06781b9029e3e6230cc37306e2171c15d85f0816f033c0a7864a8013001c00480bd016e321430c8bde87e30e941f84619817a186465440b7801202dc6fa464b807601c2318c26b011d02de62580b702de3a7a05bc03b016e01c2004ce4703fa35540048d8f19090fb60768146801307f402b829900ee35cc5ef826f0dbe096c3428ffd1f163f1c31882310626192c1628bfb0352039c09a863b09820fb42288c4507fe0e8c1d68009006a30fa325cbdf0c9635c45f74d739ae609340fe8ca91b1f09bc6954d7383fa1aa63548d2a9ae300c40424d559c8e35546088d591b8209346ee4d5983fa0a6413687249aab391c6aa8d589adb0a240474d59819e352c135826d183601140474d559ab2355207bc02101ee0c2c11446358c6a3dcc3104d5984d63f3a6aace471a9707f4695c2990e491b1636285969a37039c0d0862d0c5e3e2c32b813303ae0c4c65dc37d06e132ce7e1806684bb06840c7802b04b9024e06984410125327e021811f004208a2648cf9d0c490e361c68346991707ec0168c3984b640440334c1f81b607b25dcc4f903e10ec61d983b10b552e860338f6f0c41191e0b586468e5717f4393c5c70be11c967dc825a8e471b1c28d471b81b61222389cf5f0d591c3638681488e2302f4197470b8c3e3ecc13c8084865f18ac04240079c8e001c189870b065e3982323c0430c8d0cbe723832f000d1c362e58328865f0c4c0fe829b065d1c2e7398e51054607f4197c2610d0a3f1c1184327864e168c197470984d6109c0494707807603340384633819618ca288c1b30a211b3e00986ce8e0b01cc7b0470380e63e8a380c0571ecd1bfe05d8fa48c130a6c30446f983463e12236c3b508d91bde14e8f7080d301cc03446ef834640da376c1a320011bae22a900e8dc301cc80946df85423eba035c05300d5019e029806682ff01d40bf423180ae08c2044c0730111060603a8180830701d40c143f180b20fc2042c0730109105603c841487df01641f743f380b20fca09cc055027104d602a8134826f015409b413380aa04ca209c0790825021e039808684c301dc130425f80ee097a36cc71b0dbd1b0e38d86c28d471c6c35146518e361942330c7270cc11836389860c8ce71c4c33946418e261902368c7232011181e39186068d931c8c38146bd8e461b2235dc6bd0d751a7635e869c8ccf1af433346c78df21bda362c6f90dc11ac637c86d88d571be436346658df21992344c70b0e011a0e38586c48c231cac30846818e561bfa33dc6b10e1119e635886ee8cdf1ac4368465d8dda1c1a32dc7050dd5195e382866e8c171c9430545978e22165a308c70d0b2d002630880088c1f183c004460d8c1a0022305c60b0011181e303800884bb0304029825c8c93014c0d080c302ae00ac0c7825c8c6b015c80c462181ce01547be44cd8342133230cc1b91f9512fe03f8f28897b01fc78d44bb80c23bb2212c0810849025e03d8096812701ec049430d8b5e0c32187c5af061d08e602f823884d301fc13444b980fe3baa25bc5ad0971051e02e8146829b01740a6409180f60242047c07b011d025603d8094829701740a5414980ba))) (q (ReplayFast.packedGroup 6 0x120c225476b8ac61faa3aec48f09591d3e040807d09e637d23a2c75d0ed61d14086874e8ed7042408387908ebb1d043ae810b0ed53fe624684ac9feb020403e84ea9fe3123c0858fe7895a3f4617d869d0db53f2e03d807f052137d624b84ec9b3b01ec03f8292994b0d346524ce7869601ec03f8ce69aff020403f864699cf0b3c1484ca584460a4a62fcc5f1949082e2dc820a990334840c98cb498bf317c6738193190132966528d7e98f717fc2fa420b8636174c105872098eb16bc6fa44e38a06138a325c64b0ec91a860ca818f18f5192e32586a118e9345e1a58e8099b317841d04c7580f601f46d28cad03223782351c5730b151a86325807b00fa0b147e2464b8fa633643c5879d05c6006c05281470256029c03d807d0b720d141b887a50c960c6c35086a30d2e1adc17d8383031e31d266cc01b014a0d0c0a34ca599b231d60ca8c7498bf063c0c88c5e9913064c644464b8f4a02940538371003605343ce83570fb2192c3e081d1194a051c0b0816500fa361c03d8c89032633c23ddc5030f7532963d2879d003602940a680a706e2020403e8ca51f9612742774ca58f4a1e74052801b029a029c1b8809b00f601f416281f10c961f641ab8d9d194a064c68b4fcb80f63f2c7f38fd10f753f9e65281911bad3f467e5808106ae1f6432587c103a2377426f8de29f9701f46be8d9d03a20d5c3e0864b0fb13f262e385f49f8b347c6d2819319593eee7b781329f7305047dbc49509a93ebe34b827b05f90836106820f0b553eb603b82990c753e9602b81f90c0d3e8e0738f609f3f13d41ed4f9d80f211743684f9b822e0c427ccc0d91f2b06e405a4f8d9d26101c7504f8988e20d8213ec2ab04fa080610082689f0f06e47ba4f8583720ab41c78370807f00fc03849b38ac626ca394c7290e293e062fe8528863b017418e4f7d9a963b7a18ec06109a50c5e18b858f0639341614d829f1a0905fe0d480e702fd3dd615683709ee332cc3164f6d9fe602127b5ce311c9a030c22f8f609ecf01fc15980b49ec7030c0334f6180aa3e22795c1a902fe3ffc09a4f29809a009a78dc5fd0be10e961d383a51cf504de0d18f8d026d3bb60de82b306e13bae79586b69dcf0ab41bd4edb9dc617a2768c51d1d171b1c3974e81859e0e82739c223061139ae08d83410615399627b85e29cc713dc1fc4e5f8b663f821edc49d09d104a60778186824704a4007812287a30f4400983da9cbb140c28e4e5989e6125c25b4e55892e0fda728c5810ab138e61a083109c6b050426dc5cb09b538be2e5832a9c570b6c1cc4e23892a0fea70fc5070a39383630285289c0b13dc6fec495096d37d61a485e29ba70ba41864dcb86920c2a6e3c5cb02820caa6e0c6010bc536ae27a8da7883a139a6d0c6f30a3536662e5814109a9364e3018f6c9b130acc1bb4d838c06178a6b9c6f30dea1b5438c84ad0b1a174a6b0c2fb0b1e174a6acc49709cd0b5e16582d69aab070c2964d4f8af602d26a5cfe3070534fe2418528833704340cd4d3b86a20e0a69bc5730be134ae167839a9a1307440cc4cf99fde337637387190ba519d61598674994301e422f86d0993f01ec06780b4992f17842234c8b89ea13b2642c047012131e664281a918f132166428d37036236aa642c1af035606cc69f4c79835a06ac6b046bf9f661afa626c0c50172030c6504c458c8618a261cce7d1847100c73c4c119846304405c8c849847030405d8bde807700ec0484c1b802a0632602c1bb01ea061a298c5310bb214aa197c085065e0762150c1af062a04ca0fec0c3054207f461c4bfb81de06d40c34035817e00d4217808881f7061c7b280fb09cd2fbe03a8057054a06ac7b5400797de001a145c53b05152fbe1298e9e977b02bc0f54bb18b9217c2392c3b9076e16aa389c03d00e11c2e27c84468dbf11a478446a98bfa15f2343c2e9061119c60688f868cd701740df80b48c97171c2fe85f48afb15f42f846478ae6157231ac05d206918ce05c802900cd1146059848887df13ec2f143eb824204a40788308871b0e941f740098aea02d2003c007001239aa04cc1bf00ba0262197cfb30cd5002600380091ca90c7e1d883d6843719043164009800e00246d041d79f8a076205bced108ca3b3a004ce4703ae0022003ce7f016e001c723831f0436031c6c981fd053631e4137872484370cbc6958c97071a055c0aa8d090436353a1c6c0290322031c3858066865f031c1c68c9718460644126832f00663812197c29b049a381413a832e871b0e3462543a389f612da1c6c1fd018e0934354431f9c8e02dc18f8d9318f207f436f431f8012398205bc0b71cfd0c16234848884e316142f140b784ae001c05b8e2b177a364c611829b00ea030c1388d090436353c0d480e7060a372c18f824f1c090c7e0aa805703f2400c01686f90c3a187c30584510c863dec1d18135046613041f583ff1cb90c160dc864684e3364c1388dcb02ae1ab430e8655099909c61828e5f01a6364c06180750536015c03d81b904e2353c0d481530d5a1874368831f1cca1194731431f88a20aec05a80611cba118473143058186364c03a829b00ae0c146e581a102ae1ab430e864b0da10c160618d9300ea0a6c02b864b04e2353c0d481530e2509c61c580cf03724082130c0d30886024205bc0b701a60c7a0ebc2710c69) (q (ReplayFast.packedGroup 6 0xe1e1c3837099ab31847534bd997b241ca669c4031b82333e3fe8bc8998f172c7dc4c8f8186018402f8dfb191e00b413a8f710dc12e860148ba098d33a9c1298e8498cb06bc80b47298e523d0a630c16b002a002c181811e98b7006400584b518b313e41e94c5780b630ba62ac2751f2d312604e800b01212f8614d81f904ea1c0c04483e50c5a3f1c1194bd9890604da407c5b910033e4479b47fd8032002c2d683d6885b31242168be08fdf377c2028dda8a9b37a42028dea826f30ac09b87ef0ffa10143918801015a027402f83e70a9a1fcc7249055091210d42c088058b3e15623fec7ef185604dc02f805b184220042a6c80307ce15342a587f30b9e2f6438a8edb10091fbe09b805b0fde203c5f387fd1885203e09b88031856100c3f7880f0ba91c8e201840500be38fc39185428ffb0f243fe4c2b80c23b2a608c06100be390a407c7170daa12c2406c44101211e662028d328e7b06446c047238a962002355c5cf0c221c5209bc517026d18ee2d2859f09ad151e00a800b024104de09b8d40825b1aac38f40e9853601447fb863b209a182c7b4854d0a8e03a407582310c2204b438a85cf0eb104de82d907b026d1a3602f805d1c6239e47438d571c1e10d423182a71cfe01e437c42a5854a405a2a4c2531d0504de60884030d1a41fc82d8019001620341f381370ff2150c1eb8bd920aa203c2d887230bd1150e76185811d8d04de23185670e7a100c056809d00be0f9c2a585430a922eec7248e3f091216142c4843f086a178c7188e4706060a7c3cc81370eb21cbc82b413780be38c4061805d1a9a01440a7816b1b92068c09b8f6b05c603ac61582fa982341fc346905b015202740308ec90b0216247668e7d20f6304483b8df29823018402f8e4301860a9c02e8d6b015602a40aa81a30dda1d6480b8313068a0dc47594ba98686049a404c16b0e5d1b0e34b82fc8d1b41fc82d868d0d851bfe27d8dfc8d871bfc83d88090a361bd4361853f08111bfe0308cf68d1b416c201868d03fa34ca346c019001616b41eb8ba883fb02b404e84890b0207f402f8cfd1a52152c1538463084e1a3483e8d228d1b017c67e85891a1a030c69482a7084e02ac00b8437087209c463080730d1a09a4683826f1f5219f437041fd884e162421a8441087e09c462c8d2f0156005c03c845b0d1a09a4608872f029e344c63381fd1a151a36054809d00a20054135834b030e07c43468ce318b6345466a8029054e1bfa346c05d00a2030c14d8f9705861a347d986e118ae068c62a4c598152027402f805d00a2005467d8cc71a0231640618d0508b600a4632826b06961c0c0c381f10352068c6bd4c658156005c134855c982301740288c1119a634546798d3118d2030c14d8155034601e422d80291f05304602e805b00a2118c8408c1119da333c6888c6502aa068c0398029207942062a582a708c641f281ec0671f8640f283fd05b015a0274030805f1c6e3a6475084030912160474984271d5210d423182a70a963a7c83ec3a90d9541ee79185d4a0f3100c7484cf7849e33da6c0c0291ee2021a10dc195043531de63b8d810326320a63bc195031e31da83bc16b03d941d62fd85e2a0e7006400583d4a0e316542c784c6a0df0554668506d80c201746a1815319d541ae2d985e8a0d310742ac506780b601846235065871607ca831c1f920993e8e78885d4983706a47d14c018152306a5f3c01900160f5a5f2c2530b152f662e3905497af1a5c17c4bd597ae2f9c5ea819117c92f5e5eb8bd9032630025ebc195031e2f5a10dc0870436043a614ce8f185141861f38d18a0bf13d463a4bed97da10045f5412d825e04b47bb4e8f880a101c747505d880a3a6a82dc06100b631442028ecaa0b3018402e84051ad605546f94c5380c2016c629854b188d415e02f805d00b630846a681551b914156030805d20a7125426b4d4180b631425fac15117e933266a0815502ae33226a0cce502a63502828c0ad013a3cd4244504f82aa378a397c0a9013a07b2391c7230e5d1cc635d87308eb71a5c17d47438eb61d0a034c02f080601a2362c5c10d8a3d2a826c29b0e01412e2d285a9042141260fc9047854e08ca822c0130032007c0128edd07f5410e2388f08a08317ec2be503f875e109281ec29f017a18da365c4150ada1974365500b83660aa480541398352039c09c503b80aa06c431d5037819e023a1dec3bd0b5505760ae8148a06b0754818cd4b0ba921fe818887f103a042c487487f820e043443f5031907a22fc0848a048f1f017402d81e702e51d0e39f874d021a1d0a3adc78f0eb6042c3b4478f8212041c3c7502f892a40b62e585aaa05718147864fe78b9613522c6c58d0b1e3f9a63dc5c906ce31ea5fdc49709d22fec72c502583723d9a811c41d089940862e584d0a03b140c270501986ae0e0a809c77900f601fc1678223051d3ff611183108ef33ff43bc44c99e5a1322808c77f0ac6202a807c3490611325613a8c948f2313e43c8500983ce0e82802cee30bd5335e040807b003e003480245978b2e1ac4255476b8aca1daa62ecce519ae064462e477d89e23fd23bdc77d0ef540161eb844c8efb15843be500186963f2a6fac2e3020e0bea3cec7d31bea1e727fec5630f8d37d61a2833f0e961e2c1718765020e1fae17d869d0e423b7a3c8c08100f6) (ReplayFast.packedGroup 6 0x17461c8d6b1c86054c07186ad0c3a190c1508eb30fee36d46b8862087873af42038ec8834302a404e8bb8821f01840d08ddb021e094c6e8421b835e0a92087c00300c206846ed90670152005408787550006419c0d0806101fe41b402f8dc50d5a1894309829b0186075e04e800b0c61043e030805d1a86038c07f906d00be3714356861d0c3e18fc7d980c30056043c25481d71be2086c6f483c50786021c641824f1b7e3e9403c8737087237ba10dc0610032002c1e984270882021c64141d780c200640058473080e0f5c2a641a180c201740d0821b03ae068c6b541d780c23b24833800302ae03040158bbf03ad086e0d080030152018400a818f0436061c6d9421b802a02a40019067080e061c10d43a589ea112a10dc18f02ae0304030809d00be0174028800b18ee36346cf8d391b5a02440d1843b1b62094c03c84531b2e1ab414d8f5e83b31b7426341a18152018402e801503b2068c0d081871a710766833800302ae030401580ad01520274030801503b2122421383a518221bdc10d827109f613d421f818d18ee1da43a680ab0152018402e8cb71ac636b45db80e31a3618b47558f8b0541086e030805d0ffa2eb45e38ba501c6065410d874d87921dc237bc0ad013a12240308443179609c2336c44304e10e96056809d03b2122421390670006055c030805f074a16243368e331c5a093c647466d8b12055c060802b015602a4030805d00a2019c30e861f0c4a190c7d98613176e31ac64e86ef0dee0a6c1638313197632c21d2c0ad013a076424490670006055c060802b0016110421c80670c3a18943098d6d013a002c1d282d3011d0e96060802b00c2017c0288581074a19b47208e45053e3282336c0c1013a002c14d86318c620b0a1d2c0611cf601e4030805f00ba38b46a98e771c16038c1d28fa483b3419c0018157018200ac0ec8cb30cd9076628b90670006055c06080a900c200540ec874d0eab061c63b474d82ae018404e800b0122110475e809d0016024422084f901fe017402d817307fa1d341e48754977f146482d4bb7832a02ec04343318b960cc25d4c4d30ea1202618e87f88c83043c32086588fef02a400a81868e7b006400584f718b104b62e7812d08151cee6068c130802303a37cc40117f9075e0eb80668ddb09d4044468d8c0214ba2a4cccb02aa33a22a3c5130cf21932295c29b1f2d0f860fc823083fb185c2ea41378db61a7417e40e997d234642028d1c8007000c3fb80e88007000c00c8015001604dc27c84f707a607f40938343024104de0748003015a0274244843f026e07f6030805b17e634b42018d26826f000c07480ad013a12242ec85dd0bc24144600844309f610fc2138473026e0c7402e805b002a002c4048547024e053c1a081fd07c213145ff84031acd0f863f987ed0eda1fe43ee8d7303a2148a0fec06100b6311c6f98cbd1b6a030439e40e9800604dc03080150016315c66a80e9101207f48338ec91be6101c82c85191d7a1d4c25a8ba883fb03a4404831d00be01745ec84051c9235d46fb815500021522074c015001614c427b8fe4800704dc18e805f00ba016c62d800318ae3354074906708c230946278bff1842032c14d84c50e72093c81d8c1d1ed207e41188313062a30f40fe8387870e14a20fec0a9013a2f640b5906481d3315c0748061182201747648e7d1ad6115c14d824f1c3a07f44048df30a321cec37c41fd81520274294852b0c0a363a074cc57063a017c02e8461080a39246ba8e83049e06c426280c30002389439c814f00ca07e482683e101d1000e62d813700ba314c3fb81fd0006100c66786ed0d1a3342376c1370006316c62987f703fa100c3768ccf063a02a404e8bb71a2600040a7815519c607ac6784bb78806333c34646ed999e017c3468d02800704dc62d8c530fee07f4030805f000633fc5db868c800704dc62d8c530fee07f4030805d00062eb43468ccc800704dc62d8c530fee07f403080031a1e2efc346cced04e1000e09b8c5b18a61fdc0fe8061000605546968bcb1be633b429340038536314c06181370362316c3fb81fd0006405c18980611a5a2f2c7598ced0bc60e1e05580a90c0a17f41bc41fd815602a4030805f00ba07f46968e7d179635ac72180c3053609c40d88c611be60554376901706260e1c75941fd8b0202b404e8489002a002c2018ccf04e207f463083030d1a33dc6798be099ef118418e805f00ba35347268dc9098a093c14f87390df237fa5f0c0c30806109c18e805d00a200046a28d67034e093c2208d4918de00b45f0400188c201440d884c50e720002346c4031baa093c346400181860a6c3688f610c3a00040334cf3829e047a3fbc1370b020c74030805f00ba3a646ad8e371d5213142a587f698a704dc18e806100ba016c6238bff098a016c02f8c210b02314c3fb4ced8bb631842964ce38c0a178c1c9852c99ab018466a87998f3234b266ac05b17e5316e129858918af018462b8e99185710147504bd9863a017402d8c15189e2ffc28c84c50fe504de69a81371a8230ac202840318b62f642c482531d41334e1298e9298b7316c7624bd99a8230ac2028d35026e18046698bd91d4231842994bd99a6a04dc6a08c2b19a6100c05580a900be017466a8bd91bda3a4c6b38e3f184603040aa81a30dda0a6c80b83131d5e)))) (q (q (ReplayFast.packedGroup 6 0x1cfe086873d826e12c239cc1d1032d1cde0da81f085a30b4414a47359e8a12b2399c5b30b722712365c7191e85117e22f86ca865f02ec19740f781da03da397c49d1b311c8e06582c68c13030c30446ed80661bb237dc4f520451bde27b8bfa8ddf16b481746e1855a3e6236ec5fd0a591b260738f2a84bb055c12e425b8546096a349c031176d19f63018d168ce713e466b415d836e057231fc3491cd518c61ab8f3c8c5b034c048462b80aa1bba30dc0b90dc112f615984bc84c3010c13044b9856212e230bc3af07ed181e1ea83f88ae30ad405a454d8c2e3b822a1ccdd1db114562d4832c87c7034c04a43978092049a150cc811b5108ce0d08c891b0d087627b84b682e717042db85bd173d0276014809c8077033401d4133807a03b40af8120821f125c27441058b6604ca056c3ad097502a6301858a813b02e47b6806680b70ddc5d8837080a314e420d8558808300ac7b14019808e023a00bc04100e1002e0f6902b03d5000e2a59046800302b404e805f00ba000c00b810f000204140158403080a35346b38d750c62094c6378d570172002c2448581084e35e42a5824f1a921bb433e90488017017400080170006043c6bb805d020a100c6b3805b080a35d43188c6f01fe002c0b98d45032a055c39f400b820a01742018d670e7a2ebc67180a9013a07ac02e805f020a35342018d67049e35240fc831d080a35d41298d57053618c463780b901fe00646b783a908b601e40158051029e1ab430e86d1001606b472c8c011a79041602e805b17fd005631686730439002e0288f7b04660f9c00a87390c0e0d0c082800a83eb13ec1fb41d7891e12aa099c61b0bd102ae31586ec802b1fb41f387f080171e4c1f387968003000c071810f002e017c005840502a6000472482531d061ab430e864301563b4a000c0030016054c00b80e301fe017402d800102e6005409941a1832a063c63e4133802e100c00180ff1d8a006431881d6802b131400a4001802e002c001815301c603fc18e8001003218c40998751098a075a000c31d0006002c0a980170806017c71f8ec519a600046114133800603fc099878f063a070c28b80170016054c0718051003218c40eb81b108c2131405581a10e721f7432686790baa144c28a87210d760e0c1c2835706b2030c28841d7802e000c015810f00be392c6618ecf18d201cc1d486ad0c3a3e941278e26834313143fc4133802e04cc0d084c51011068600b81331006002c0018153080a038c08780ff00be017402d875902e6070c29086fb0d76075c0d08e49068a1f841298e830d5a187432182a1070506862018ccf015a0274244827100be068421f838b067638fc75783150f41075e054809d03ad04ce00b800b0806333c0018153021e03fc05680a9013a017402d81f5091204cc3a9872302e610fc13881d7872607c2099c1f50006002c0a98017080a100c071805f0b1204cc6118e3f0a861ab414d84630a96187432186c901560a8439485708267005c00585d50e3e1b1c056809d03ea1224213800302a6101407f805f00a218c421f8be71bfa075c1ef84c507c6392c66181330a410e1e0e1852283eb0c7400b800b080a075c2628ed283af000c0058153002e101407f805d00b61fcc3a885d502e61c7c0e186c70a450056030805d1751002e001801701fe017402d81d7001605cc00a83e50ead00560eb805b000603fc02e800b02e61ccc60a810f002e068c02f805b1842038c1298c250536031c7b084c51a81002e0eb810f002e000c02d800b189e100422a8c4303ea00541cb838701c6016c028869300e601e45f18c4b087631221c3c05b03521fdc603401580b6005c0058c4f0802310c00a873d00be30841898315070e30f200ac10f002e002c00180e303ae016c6278455002a3be20fac05f00b6308414d81f4872f016c06581f584a6309200ac05f00b6308402883950716309461e829b01960c540d786930e660cec39a400b83ae016c5d1805f1842043c00b8003015a02740058489002a180c1c58393187a1cbc2f1831506760d0427d879f0ebe04343c24015813a000c00b81d703ea002e07180a9013a016c00a800b0a2e0c7462881b108c21314055864d0cf21db428984dd031a301c0c984df17c6312c21c809083af016c0878017000602a404e814f02a230540eb8c430802313c0f580ff0e5e14941fe854c83af016c0018151182a053c054809d03da000c087805b02a230545d1873d03ae0e5c116c3930bc5075e02d8003029e054460a80a9013a07aa087c00300b6043c0eb8153185d075e02e8d5a826700c403980e303462edc05d862d0c523e2c30686d1045a04ca087c05d1ab6016c00b800301fe01740ba831d1d4e13143a840ab8362131409a401780c23a6403082531cfa02ac0019067018618fc0a9801718220a6c35686250c26075a00cc019001610d47778e5907a5005e31f8153018600ac0308c110d5a187430f86431f66093c65e80190016005c21383d4802f018400b80890dda09ac137810f097e380a31fc06100ba35aa318c09d001620321e1c1b10265043e030805d1a8e385c07182a08157043c833800300c202ac1e1454d83ce0cfc3a140ab80c22f2c12980ab07160e4c03080a9013a149c0f6814f1872030c030805f00ba35ac7218eb308a70a6c63240ab84a6018405580a900be) (q (ReplayFast.packedGroup 6 0x1542884c1b80ea306a7b1c4f70a653d862fe84f10a5d3d7e11182949ce70d347394f5d869a178a1e9c04b07a53d6e0a68f5785da0c2a7a7c1e91e453d1e6a585d09a9f041c7a845798af2353a7a2c24f05293cf61568bfa9e5715ec2fb4f2386d60da405a4f219a3e30bc0a98d5a9b23140c79e42a5980e36a46c882a51a793be603d808108993bae23686df088d3b2e0a184d49ca7050c19647e19c161f82727c13b065938a60a08d999b3216a47174e0f8b42168c07e46598cb23e2c09c4e078b4e167c1954d31846a0842664c46709112e2670c8eeb1c51222667e888917112fd61ab89b8944b172c698417382e62892155c5770556162a5f4ccc918162fd45f44e0187ce2e0a651c4731da925c60eb8970855f0abc7574c959c9e32547004c999cae39bc1378cac991b0204765426d84da394c65182731c1d09b6646826d04ea3262646cc8d04de381a4a2c35712893bae2f38e26855f3b142f38ec685570aac157855a9db70aac1344d41813e3502768ce15195a09d473741bb83760522767c1bb01ea051a765c3af004d35161d78c0f08491abe6a28cf120de2fca2b7c56f0cf61aba6d7c0e3026935166d78bff02ae35126d7c15102a63052324cded188639e469386491b5d3a1e281810487770eec2124e7b865a0ca40df81489cef366c1bf8d869cd7131460d4e4d85d240b2304cc511cce3a143048e4a8e1b1c3419347ef8fde302a6cbce8d1d4e179c7544c8f9b2e323c5b04def9bde2a0a722cacf0a0e2af2720c3ad1c2d38ce19680f90b5538c6050809f06ed1f862e587e09c5b157c2bb82689343075c4d04e1785d60bb40134e0b85de382a049c0470125382e17880269c070cb4701832896e711dc29148898a0e2dca3f9c7f31111380e15981bf06ed37fe2e584a105e216aa6fdc4910a1e3d2a2f4c5e90bd628cc2818a309be3172c7ab4b5d82820c9a04ecc2f013a32b25aad0210b9628be2d4832891230d5c517488f9d1a39bc1bf8de091132d542878b5c910f221c447850f1111223644884ff111937be1ab8a389bd7051426d4b019602140c5824de981e203cc2d54d6583720dda6b1c2e3146528962da8b80895f17447a18a2485ef0bdc2574bf79aca2fdc2028d6286f3028404f83789bab08d41964dd19316085c4fd4dc9875a0fa26c9c33f1b2537163028c749b6b14f43554db39af60c226d8c35707012bf6247848d15f936861e58da09b5b08fc1964da187922c4a4c7c48f131d365e247849116b126962b189a49b1f15844fa498d8ac226326c6c3cd07ed0326064847a9b03180c7eb46cb8d963f62264c4c90e2935ee1108227004d35e61a28d929a53172c6944d7181963ec2355c5b90d5535b631c865b0a2535ae76885ec9acf140c81c48878a06141c4434d538792075a6a6cf3b1dd60bea327c6970c9d351e27f851c9a870b8c7f84cf98b6e33e26a0c0b1091134fe2ff85f69a7303e40a54d31893e16aa2e2c49109fe1712696c3c51e3d34a619e8f569a470f147ad81d68663050419844e3891e138a18cc2e30b720c6268ec2c51de928962da8a249a3712142254d198b6616e42da8a708edb1db437a4d159bce3adc28c8eb89a2316e42db8a3e9a1f0d442fa4b7989fe2de476c4d05891616546824d0d8a1e41aa685c47107fd341e28381049a0b3d1c1fb4d0384ee3122373c5071eb11b6626386d90dcd2f1e5e382fc9a03140c67fc1d10a392ede2818bb699fb143c2818b7a99f711dc28d4cf783a21e4a679c50f16ed33b6279849707f2396466ec3af19ab012c1ea4cd3892e13cc1fc4b4f8b6616d45a74ccf8086113a65dc0c720c532de0e89018996701241fb4b5396a6162a4c7c491131d32c62b382bd0b1532867918f42993b15844f94c8f891a2dca644c3c909551aae17186aa9907042c2c6461583a21852421c1091085320627c8d3e98d73f442584c6587ce31942e94c698d021c52632c71d0d12153a2e1c2e30b86184240ac10b10292ff65fe8ede98c30f242584c5b8106067262cc2db0151315e241852e859b0b741664c5388e6159c2c54045808a025a624c2e305f10ef61dd83bc987311bc05a4c23821a1632608c04501211cd61718c108b1b163439a461586ae1852609c10d0b1a1faa608c21305f1303e233846f0b153036041829498033d1425746d78a0e1b5a5fec2e31fb92fee15d858a97cf16042f84be185f60b8c51a4bd983a2072c449475f86961d7a3f5c7eb0ba52f1e7a785d48c2f0204013811f0c2d1d0e3a188f2977f02c41bc4bb98a3a3c842e74bb78a0e2dba5d8c3af07f12ebe19c8326975b07445d4c3571ef92e960de837696f31b946d041258046004c0924b53857a1e4a4e2c2d3052917ae2df83570bd5203624186010fd920262ff85f08e5b13e43008d3e8d971b2c39648038b4a167c26847358ba61c5c34b86d50e691ff67ee85d48c2b185479b47f98e2e17523fbc1d103391fce281850716a51fc6086810b10451fb6169858a8fd71b0c38b47e1894216aa09bc137095d1f762878b788f4301341eb479f9e6e3bac1c247978a061ca23c9c3851fc617423acc48d0eb11bc67c68c2e8dc71b8c378478f82123f823c2c5230ee33c842ea476d8db2131a3b4c3c91e3d1d7e16782948eb304343abc5b71eb91d56171810d0fd51d4e0e88f7c8ea30b54054474d809a0a523a1c1cd10cd) (ReplayFast.packedGroup 6 0x20fe025831e903f207c4408109021a20fa440c881020e281a1f9c461098a0fca877c467084943b6029829b1f0537c604d80a503e12ebe11a8df08487090c5d74b5d867a08dc1b18b5c9d0318041a6834103ce3a02875c34b1ed92dce0e68b728c5b010c31650e9819e439e02180908c9f041c0ac864f1e6d439639283e8a1c721ac0f78de0a1c315942b089a28dc7147437184e0a1bf22245cd50dd804a09a415a80508c8f107432350db8bf615cc20e8804a1b3180477450d78c0239924e2c225138943562b985f2a1a7072c7be40098aee00220fac3cf03e938e61a48e389fb30d247eb80491fb143461748337022e0c326e3c2e9066e371a867c1cb206143362ed85e12105432e17483371be143261a682230d0d3f7e14782950bc2155c225433386920ba47eb83331fbe0e6a562c5b51589431e0118013023d243661c890d020e280261cc109021622f25c3c08100be0ae461c4b7196e2141c5c350c58b4216a419550b79886101c6235065a0ca37827cac2e31a9d3dfe27a8f5d8b5e3d72422c56115951b3620e855e8cbf169c2cf83288c5f115c0d986d088270aec7ca4181818e42da043c84510c20d5c427400588ae02fc21584df0302197c7bf86cd0c5e104c0028086a1870d247ec406b880a01aa860c061016a007c78450b7853e18da1f8c45508020fc27ffc33d07313ca615b8238900b20142f8438d88020e320a6c1bf0299036606c86348487090c1cc4ec38576410c238801f01691c261d88f2880d70314035447d8196116423e8709058505fe09c8fff02fd317682080b49887317462184051d8531762008403189d21e62b089fc905320a4417856510f126362b1898c9053158c2b0882890233174408509785a6425a634cf5518d242da62ec56310fd1dfe3bf8c5ca16711b485950bf928a42fc2b18ad6a17f158c85eca7f21770d5c51a4a3795020d5c51b494592ae25144b44def9bde2b7285ccedf14dd42de29b8552910b15844c548258fe22212408c811104a229c085889c904b041c0848938902320ac408810d104942d62fd8fc8a16711c42af83b91e11423e3228fab04b531d68478bce922331d414948c183be14c2421c5250e35207e40f8911021623023f8c7f1108623124b8c563079225c2858c357146542be06b87129d170d5c51449798ac615844bc451f9d16147a856c10d033932962478109095931ce03d807f194908ce1198c72a153006c006811e98eb003400e90a88e63180c63a46318e6218c2855c74f0036003409050a985a608a2853c08100f6112a63bc07b00fe176c149423d847a0a3a405cc7710154296040807f0abd428e2d485a309a14286169828ea13f0d2c695479d86721e7284ec46d0dbe112a179c02500460bca84dc4a309cd426614980d10121425e1a682230519040e173810305f542562ee85d70a653fce7f9861aa127035401f509199ce1de2847c40517952f5e37e8bd70b2615020ffc1f903fe0be2846c4411909422e29b85c2835f06bc6d7508983ce35e2841c1df0a590e46129825502e90176841805d0b3216741c880b4a10f16642eb85f0a10b21bc4f4810711f92c4e2b08b12a10716642ce81b709a94206489810b118541fe2b08a4a913315844fd405d8b32167402e806109ad22362b08b7c910f221c4468898a0fb0cfc6c0507b8b5a0ca419681bf1c661bbc0a443678bfe0d2c1b38d2a8cd3004433450038186400a83bc0d503d91f863f08026a0e712741dd506f85ca0bea31cc05301860a6431c506b892a38d27b6c5ad1ed91a4e281906a810b065401880bb010a159434950679c0a13dc3cdc04b07f11dfe833877f0f3509d613a80bd1e2541b607780f309d11a1e19a86868e17120c3855067832a1e6a517c5a1145d336e23483608e631cc480c4c638a52036c296480b9016318a639cc6719c20644678480b99d6064466d479b98fe063c639477f832635f2348c80b0efe085c3cd4015806609d400a86ec8caf195c3485065985e05546ad50638042047a82dc01f07a904d60738134a0b308341344f15837a03ea638c3391c552c1e10684be9247003c491492780ee01d4638492380460f5247ac02500460bcc1d841f39246207c0ea88f4837703540db81f281eb03d40dd48ed807a3c52432c507102f21940ea81d1102d219643281cd11d921ae4938b0710d6073447c4927a0ae249c0e58898a0af07540e88822a0ab0d2c167828ca0a31c1c12c460d9f1618342498daea09f0d2c1a28d8099171074645504d89e213a2823c0ed029540f60a08176a073046c1884c9181863244035454d8a9a3c7a817c04d045140b670b802702220c2a811c5a90b46135280bcc0f0aea15627fbc5e1096d3fc60ee8fe586ca0e627ebc3491fad3f862b387509fbb158c4554fd986663d227ebc3330d0d183e1a582d50c060e721d3c04d19190e4623484d080730e9c01c860e856301fc15880b4841f09a4107855887130e441c485e28873034c23384390122004c2124fd18ae6156a087c4f3021d0c5671b83151d192e8605c8ba09f733cdc33181969abb35748278c309f6311cc62c4fa9821a3cda264c4c91dc13e9627d83f89f333c447aa4f8d821a12c27b8c5a70b3e0cb23f2c0010fc93db627985e29ed7024414a4f69869a0ba419b830a8e470a7c3914d938692364a376c0bd0dd90576076815c8a23))) (q (q (ReplayFast.packedGroup 6 0x14b4631817b0a2e0d2c2ef805f0132408c2698f0300ee11a411e90250c32289409a8377056e001a09ad0430e5502660a0864b01321cac1b94077863a053c26084d308d240940ed81351aee06b422e81b50cb601dc16041358982053c18e84d308d240940ed829904d604d43228fab04bd076e7338d5100d306b412d405f801617842ed852d029e145c1ed84c1069609ac02f843905060a2403481ab03b6081422981fb1cce096c6a844539c4e352412dc4df08ba151c09a41fb829e13040fd825b0d0a3f0c7c59003026a0b065ff816f1ab508167308e211ade07ec847813483b713040b281631d3e0a740d58c2f00a6030c753807509be11746b640699d723ad472d81ad09be117428986e90cb63e2c03b8135187a3c146af405f8016176c2f0852d029e145c260805f1d7206b40348d5f09a604d411e864d1d6a19e40dac4df08ba144a034c1651d19017e00585db0bc2420c2968c6302f6053c1ed84c1036a02f402f8e2900d2076c6ad82c51d4e3f1481441db853a306c22e8ea680d3176c005805f0bc214b40bd814f07b609ac10282c502c63a7c77781db185e3a4c7e280691d31086e10f8225004d081626981db847a3a7a02fc0bd053a06ac00585db0bc2420c2968c63029e145c260816502de134c234805f040a076c10d823d876a1b7a10dcd6f1896086c72342059aee31442298e4a80bf0af402f823c83b701d426f845d1ada306c0298bfe836b0a740a784c1198632b40b5816502de319c6378be3026a030c1028c1b0c46117423286ad197e33145c38c92833f031c160865703b5060e00585db0e49002e0058e05069a2c6c08f80ed0bc2176c72f852882ff243443e810d107500e669a900d1069002e1a681230eca002c1ed84c1069617842ef85db036a14a4296817f016206dc0dc81830cb201d40cf8d5f05420154073813508720a0c1448701040a3ad472d8e191d5e07ec01c419f8bbe0d2c3b281b50bb61784296817f016206dc1a683db0016060c781902309a617940cf46599e06408c26985e51b52067e0438a251e11060e09181831a6a33820c1c5e10bb614b40bf81b709a606e40cf85290246130469a8d2119a234bc0738a7b03060d5c32c4d35820e04244e64d2f9a6a137c69784d9083610e484e476580160d2c2f085db0eca14a4296817f036e06e47e48861020e397c55a858d15b9358624a8e628ecb0d341a585e10bb614b40bf81b90ec33f244ed400b869a002c45a417f98c6407a005c5db0bbe17841a5834d0ec206d42948c630a5a002c0db81b91cbe130409188d5201a33446908ce106ae05fa3b0c76511d21d846b04e5f892a3bd47314d618b8e17c42fa8f810c721b726a5c3830d6a1adc34b87191ac131a60e58d4a9083042472f41b58bc2177c2ed8c630a5a06d4005433186624204084810714110cc64418821021a2102104c209066131162da8c68811331140445067943a22fc0e889e4a09323a455a8c2315b941060ea81cb11c1403680688db0216204a806c10d020e21527f8caaf1f52238a79cc3c508ee148c79c8f8c9f072db4611892c9ef742f456b43db893a17841ed84e7180a11b42694f4182f613a274bc9d5155e238c6118ad4977b2ef42764e6b8922143c26341d98b6e124427f81d89c9b16e42d98a60972322245c84e3382260464013472589ee1c9231cc0db22050d7e0d9835e8833106484d407780ee18e26c6c59b21c935c630190ea871b11541c64d598bf64352476c4fb1b190d9e0af88ec85630ce41b341bb82c606ea02fc05f0561319619d8ff0964b13cc6ac4b218b8e4102493c073124d2c6e24a90668e03034c84646eb88c239aa360c2f11c65116622c8d708cff16dc63240f7801e03da33bc5af1c9905ce2d98172876f0eb41db83f68cdf2c6c59285071641189e08080ad089515c62ac855f08e215c223ec0cf19090fce067809087e301247a041a9823e048c0258cd2826b06a409a41c980ae07241f9822f1f050726360862700cd03360e480cd195907260fc80031ef61874153803300d630bc13a82551cdd03360fc80030cfe1b042a583f11d2603348248e9e819b07e4001867f0d82152c1f88e93008e42dc7e3868f0cde19dc153846300b20ea480686eb185e39bc066870701961c8c23e8e970e0207246f050b78a961f22824c047075e10ec1ea4e979e0e058c68f8d5b006e038c30546eb8a96412433f86c10dd609546174c55817a31521afc2a906bd14562d085149887310c85b8ebc985330a474b50e58b3e169c8725109823637f23b8c7711eb1441e09d81709e233c44770510583a218c2881c46b08251c966638e05092a1c9473150d78b5a435a880c60118af13e462b50fd8a6e153a85bd0b71d9134ae1a586031a550cde19b902d022e3d2257dc1a7034a1ca247ccafb021a23e22fcd0fd09d6139c0de85a10bf143fe07d90fd8bb2201207dc0fb09d543ee20e84e7094a048402580430df5347619e833502451c962948d1d0a590bce1798724826304c432750f99e52096287bc18f0eb943d62818f58a1e7078c85a4c8b893a36aa17bc6d505ee1c3a366c6cd0b4a322a878c28b0abd42d616c83a08eaf12343ab4da7892e369a720c4750a123282620cf23216930fe302834680c301847204bbd89ce062a215cc41085630fa137c08304de3252503c01100420482440c0a11779) (ReplayFast.packedGroup 6 0x128e03a86ea88a738cc1fd441189222bca1f7c5ab07b71294251802687231114642438d890e162a1b7c05b0bed0db611a8258865f14ec132855a863b0d347fe4035871a1afc01a42e7a04e23a2172ccf3172d0b2628184ff163d0ade29c853b1c6509062d683ee83b73b7c77285ea81830c84794402b805603040ab8066819b3aa470a8ea11d32033471b40198896006422341ab83562d2c2b289ae8357158c442419784ca14ec698417d892213fc362407785e240ca016c53b0421001e03b88e7000e01dc56783db00ee05f459183db00ee05f40d5802d021a0adc0e881db032e3ce45a041db84261cf41e48b8a832f00b40be81ab021a0adc0e8807707b6176c1698b8b07923e3436d86d50cce1bcc0ce8523010611cc142417d835600b408684a9056e074403b834b0bb605f436d86d50d3a1bcc79b8a390b963974164904906da0dbc2b9805a82fb00b40d58139821a1d72016c077005a2aca032c5bb0a0617b2019c561168100b61ed8077158e0adc0d584c10bb609ac0ed885f00ca165417182e505ce28e42e5810703a2090417e8033005a1ae2019c10703a2090417e87cd0fa23cec1c28351053a0b2437986f50cc219440cb819d02b205f405e803302723f0428886450dc6104430542c983a239742fa8adc805b194c33286c70059090634d86970d8e090472e8adc80cb041c3e681d105f6353434d86970ca6199436386b5032e06741c2817d017a0a7454a8b7319fe056c28080650e050b0656a85611549076e03b81ab03b60b8c6638a3883b717846fe80ff092a0fe403b87d30f9e0adc0e881ab198e0bec51c869b0c2a1e7c3328add057a06742e3808303b50ade03b834b15050a3e29b83c90b2d06d60b281ee83570d3403b89d88113232c2b088d080ef001c0448acb0ac201dc54f40c5833a0a7404ec6ed1f263e8203bc09d092a001c04487e50f8201dc0da85e11bfa0fe41e783cd018a358c2e5825f01da1352062cf510b6a2b3204ec007036a01dc044858d1559022603b81b5011202742c681ab11b502760448077036a0d2c2c68a76811301dc0da834b051e02244078a26811306d403b85e106960a3c3d287a311aa13041358313150216d43f585d31ea21c5c38f809d0cc2194c363802d109e14ec152402d839a056c0ac8197033a148c062802d027210c404442a5892a37f48358e33075a0fe214cca750ac229fa147c3db000e01dc0da85db051e0a62151c8d90ac2238a14cc8df0532410440982a30e2e1a5c17d82e3198e231a151c5d30b6a239214ccd4b06a20a8c7a885b10b660a62151c58f05c6174c463871f0b961b1c72e82998bea23a2147c077036a06ae0e881ab070a1e4c35a858f0eb506ae0e88d4b053a0af42ed826b0baa2f1c38b871f042619843638197033a33fc29181ab010600cc05e847308ae10c438187ad050b3f7c2c5420990a6158442e41fb9d162a5a0edc113069a177c47a83f11c6608341474077836a001c1ed834d069617842ef85db050a076c4e989c713a207ec4e684951bfa0fe40e880771efa331c4dc40778f161e1c1a8807713720d5c3b041fb83a21d746b98e5d0db6276c35d85c703f501de08c84950b9641ac03b83ad0b4e082471941db869a20d41a6834b000e0f6c2ed89d3138e274482081db0d6e1bd41c18e5d06a21d820edc34d0696271c38c8edf03b50a161a688b484bf382c013853b0ddd096e006905a84831ad46878f3a83fb07f4644423d9a1e40c20dac0ff0bc237f40da420591ae041c42841db869a0f6c00389d31372274441a85cb069a275c1a688b503a2176c7cc81db206907ee69d85f4836b0d340da8e9683b7140c1a885f513b506d61a681b5139a0f6c4e8848f13923224358871f1eaa275a0dac1b507b6043446f848f11ae07f41a68c891d2d06d62f0834b069a06d400385db155a236c0e881db05a6162c239878483b7001c55683db15560d342b385731d0e017a0dac0ff11aa271c0868dfd14ed06be2378424834b072c1c1419f80f60a3a0c1cf3d06ed05be1c1816d9fc63d0a09ac7f1104a24540838a0a824f008c00981268177050c07e40b980be0bf204ec2e105c61bbc51340779bfe1bbc08f80771c1502665628f5080ef0eb4835400ba18a0adc28a4007800e002a034c9b9118e0434516405f93b623a40868ab48017176c2f08528800f0f6c00590cd1eca001c6d2800b067a0f6c00590cd1eca001c02f828718fa0a146c58033029e145c1a585db04d618646d480691b0e069419780bb046605840b68241054901a6003800b07b643347b2805f04fe36546d482a3050e249c63e814f098205ac0b2816f1b76338469e84d318f2301c0d78055047a02e47c580691b6d017e1ed800b219a3d94003805f067a369202fc00b07b643347b280071b36053c28b84c10696176c30c8da9053a369402f8e7702d605940b78dbb09a631e46708d3d180e08f46d78055018636dc7c5807900d3117431b405f898209ac14e814f00be361c0b5816502de338469e8c0700823dbc0d7405f834a067a003c00b0bc2176c296800700be059473785db00161784296805f02ca058c0a082c502f6053c143826b1f8a027202fc0070016176c2f0908318c6060c0a7851709820d34269823d00be0b242698469063a02d4006801b024e0e4202fce851cfe01a46ab40078016176c2f09083063a)) (q (ReplayFast.packedGroup 6 0x15845264a6b8b7216d45354c938022087c7b54b718696324c82a4adb824621fc68f4a37946e2b6a52ec5b514b91f765b885030fb933be2d484d0928b158c4a24a5d8b6e16e452e4c6b821a31aa670c0cf0521334670290c717b911d6291847908ea3e5a662c4fb1a35330e24a84fb098a27346fe4ba999260a320edcedf0e421aec0ed8465175236c40d38fb4997f37a40904cb189422252652c7fd139a087264fc487090219aa5d0d065110e330c6288d77174236ea119c0f5046522562e58eca83e707cc0e581d11129326e6a08f4c992730441484c91985e347c0ab8de09623121423f80b483e3028c05881f08f471e8c5884c8d936215945a64c89920e15944564b33932a159459946798ba61c8435d871f0d8e07547ac85230cf21e4a643c4f10bc531f649f8c2313290b961728b8498f30094134420f841e1572637c49709e613b65de80ef09d9318e3cd802698bb00f41fb4c5780860a525c3c11d170d312e27d8c4b096e0fe41e689cc989713ec24c87fd139a0f3c1fe4c41890202d260dc1d111791e6e3cd84b697bf16cc2818f2497bb2c6c1ea8d60978f03bc0c54bb9853a32440ad4bad83ca104a5c3c115004d0b660f4833905b20e625b9c2f11c9d08ce07682328d831b0473d4b2d86ca02d2595c22721a12c8e2838f10964317ac6588db0945307a485a47a581de04823a9c34515c1194654a83cb8ea628a43d283cb1e861c7c36387151dc62a443288a8f0ac625646b88a8d1b2239741a88b1f8386183a328c4f70b5a180c2b18f0d12b10f2e3a98a290f4a235c7a1871f0d8e1c5c37286d50d2e180c5488a891f5227242b1895907962a3c3288a8720be2a34271c4e321ee39721e5c6031d0221440848ca509622a341e58f7f150d2c761a4907c894b079c2524a738c0235540b747a5866e2a5a3a9c33703f628a43d2875314e6235c5d68a8e8ea7240c573875316511e96514833703f62c7454887a514e52c763008337165a2b9c7be81c30ac2315c58a4b178cde140c2878b1c8f4b2ea40e191010f492c4e27b902a95c3181480446f589f23d720fdc1fb14e50b7e6ac836906d615cc2fd88f505be3cc219bca910ac6256437a83368e33243440246238ae6171c4044337952a29cc31185fb066e2a4438c8ae10e4a25e2570c5610bf6235c5478a8703a2436c1208a8d000e1f3c5454725869e0902311ca91066e188c2fd8f5d09f61e9238cc7251522158438c8a868e4b2a443928978826307340984a93868a427a540c491211506a683681a8885b028477b405b8bee06e402d442b814602c40f54429885610b4214842f17bd28963bc88e4924f13fc5dc481599da2c92260c7e1102903465908926812b034404a40018002130226bc00109ad0fbe00083ee87b700041ed44a9800212a2229c00108a50ade00082b6854b0004152425f8002097a1f8c00107e1086e000821a939b00047194571800215c231cc0010c710b3600082cc935f0004878400980020022493c001188124560008ec2921b00047c7470980021c221d3c001074d104e000841291eb000462e48e580023c8a46ac0011e9d232e000902c8af300042bc48858002323243ec0011c2d21b60008e0a908b00046bd46178002185a41dc001204920de0008f668dc3000437042d780020b5a412c001193d02d600080b4804f000401347fd80023b723f8cb1316551fae125858a8fcb158443647e1821a042441b47cf89fe3c42323c573083a191c834820f0b3e0acc6ac47a78ae617ec7f485f10b42167c2e484e91dda3f423d1c56512f51b162b98f1b0d8a3fa42d085c91fa23bb48264337866e1e8c54847a58ac22a1a3d1c56121b62a1a19bc3370eb51e7e2d185a705d61e1e6ac84bf1fa11e160f391008eb7188c5484337866e1bd637a86eb8002339c16a85730eb602a4787848508fe10dc79186eb0ab10cde19b8a888ecb14fc3fe47618b8e1bb23adc573210d1cf61a685fb0b5e15cc169858b0cda3d7a392c4f9090617ec2b9858b0ae617ec2978fe90be217247c34719890617ec2b987ec8e07070c29943378dea2a4454a8a730c462a343818a8f066e272461188d6866f00043d5834d11ae074438c88510ae60cbc0288337145219947be47198f1e16d45494703890613e47c046f58ca22a1a379c5c90ddb17ec69b46eb8b3e35622bec5a10afa0eea374c34b07411b8e27a841d1e2a13aa36fcb171b422caa362c4f10b4a167c27385551e350a2e000828a8d7f00046d946b987962b82252c3450731061e27a841d1b5613ac25281868d6f3cfc29144c5879a3e9201ac4c500691ad60768148885710ac5ee46b189f23712356c5a904391a762798e548d0b17642c546798706115c065829d03663e5c2b2847a8ccb0d447f44315862a356a32dc6011eb919662d4830a800300043d3463f89ee14a21a0d0690b4a36aa0a6c34521e50186809811b1c7218fc2d483fb009a01841a082ed0b460d247a4814c856b15642af82b520b105366c0825102ea13440a646578ac22d1a328c56115211936550856512c918de2b189668c47158c4ac46198ac217b62b1895a8a8f211454f41918a8e064c0c88cee8a8f319c0c78c86817f02fc65580cb193502fe05e80bf1cd9144e00382948a2302941bb44d78b96135c31d85a9095114062db8e4c89bf13dc1fe44c19dba0fda254ca250fc1) (ReplayFast.packedGroup 6 0x27c39d4779828e414a39dc30905d616bc2d485a70b460ad41d78c290912309a136c1ef04da223c4b6856112e51cc61da82b48df3108c63744a3883213d47fa802687733fb45c643b1a14a12a21cdc41b0abd0dee11d8ea6869315845a8433f8fba2e3c27f8b8086671f745cc423b9112437c5c884ff170500fe01f8071007a0c4201ac33f1b2600d41a48f0704a20c420abc3c7079225fa01ac157067e00d41a4837b1fae08ec57085af21b2172c17483331b7636b2199cd6107622f7211dc03506f6172c0ab860504760e3c199423b86f6055c302833f006a0d242d78e65207a172c1748fd7069236ec11d832c86f70d2419f815705b62b8430283a103c216bc60f834902ae0cfc30283a103d2078439d803501a20e6c5fd837a82af00d41dc82e91fb2430c7eb8157067e0d243018d9304823bfc37c43b98692180c19f82db0742055c39883b9094611b43bc8f190e760e6c0dc8d2f1a6224540284779890a033c224473b86923f2c3bc43b9867e00d41a483b91b2517361f580131e12173426a415785b6055a1dcc3b921460c2a1dcc2c509a5055e01a815707723f5c11f90ca87730d24301833f0742055c0f1839b037200d484880d106f637a415d871b0b15055e1a48603067e0e6c1d081b903da026c01a85af02ae3f5c8618fd905d2172c37c8eff02860c8424a907b07e20ee481046f98b9636b20abc0350692180c19f839b074206e458b837b02ae36bc2e38fb709fa1cc20abc2c51eae051a0aacbf719810016072800482a73adc2038eae80c3054c0308403080e3ac20a9cead186a101475541518df2054c39d81511045054e0a9815502ad208e5f68bf09037206c410881917be208a0abcce9080633aa0aac15702aa332c2018ccc8b9b02c41f644a38e6210fc654858a8803008c1eb42ff984a3a0c2028e7c806b0cfc01a4061986e100461d4035806a01841a482ff185203546c942ff806a01841a4837d0b5e180c2f182411b260b6c58e90d71eda3c5c71281b91e161c6c04d80cf044e088462c8d3b0cde08fc2b98f89004614e40a4818d09463c8417f84b50b560efc62185cd0aae0b241898608980f06e41bd43af9a7a02041d7866e97ef101465e46f997ee35a437c4bf9984e194237cc6f917f12ffe02683d48d632c5c1cc466f90fa36da32cc65907f513be27d844c806b0d242d7833f006a13bc80783110b46169c01e8f071af232fa277c251006903be040841b1a6100d619f83490b5e2ffc33782db0c06178c6c98b1d1c4a06e411382210446307c60380a90aea15dc7c4882518861ac43f28f21024203bc079801b001228a427e84ef0aae00d2358c5af1b260b6c5ff833f1c4a088c58e82270442301c1a481b9183e02a47c48c430ae61ac47938e20980f0f441eb83af00a214e47164bff9b2607741a48603029a422416d8d2f067e37fc08890131a6200241458c5900a2405c38d44a39c4230846268c4f180e311c5f18c2517fe314405e829b0945313e2028e98989b3a0c6278d751d9236e4769829b189a128a712cfd70c060d242d7900f0736169c0dc8c1f01520aac2b9837a98573a646158c2e9c430b247534e1d8ab61574040828a8097012c65f4c1d983a38942028e1c90e3012c1eb47e58fca21c270bc1e90af1307e2938c1e999310dc6644e119c2210147094dff9e9237fa6e5cdcb1bbd30866108e43080a3922033c0c3058e401c0334e0b9f120efa6ffcf5b02e9352e0118013024132661f58310962f028405781ec806b32646ad8ea7195a3a6475080351d2519be1a48d4b05d236ea164cb170cde0b245944d69880e100c6b44c2da1f20e6a614c03f00e204741884a298c0a28a2613cc29184e41e46164db7970e0c2a48dcdb71d251a0634086d29117222c5bd81cd1235309e7478401184d37a60598fbc9b97101c6ec4dc5a0ba3a8a6ddc3090616012477e4db7985e100c74c4d4d9a9a0c42688ca9b09fe2a7a51fc33713e1232651e8d111192173c08687170daa28f47fc8a3e9b6709e41c246dd89e21b726d7c49d0b8e13526d4c8e303a22b2a6d3c4fb2211368624a8fa4922301fc03d891105211ae61e386b89b3711f40bc4afda2023f4c47647399e821ce20c0c2cd0b1503ae075818088232bf42084d958c5a0a52261c71f0d8e1c74341851b098610226c5c4791eed196e278865a9b0f17ec7ae4bd985a62f626bdc0e104b135de2fd858a89831f8426088b69ae70cdc58c4bd9851a0a540709050903b0d3486b4743903a2f643a18b029adf17f4297438d8c020e326b6c5bd1cd523b62418efa883313d420c460d893223b20e4c461039103ae075860c84eb0a6c13a4d5f89ea43ea6acc0c321d9355e2dc8f9484df0af413742438672090a6a8c4f51b4d00160d6800480bb036c02e481d91e620740ea89209a9b012c1f54d4ba08e052c1768dca9a5b02344e24b6f878a34b40eb8b6e85a3022c16841298252043a43ac3c9078e21d26a4c5a909361264422830c98ab0f241e38a988a2301cc62a40a7814e144269ec22700960c42578cb87108a0c42208c41115e134c61a1887d1a6134ee19f83490b52126c24c86be95ff2bfc7fc8af69a6b1d745b74d319196008435f4d2f844e045c71c4d21821a3fe268dc34b059e1d4a687c5b70b72296a388c29b0e212ede1b981ef03812dd63ae8ff916e90b965db82e499e7))))) (q (q (q (ReplayFast.packedGroup 6 0x88c169877b03b637bc22d80871ef6066422c845b03aa09ac3eb87d5147616e41a983551dbe1e4c38f86c705ce075423a867888b3075404183571e86158451587170e3e198436382e71cba34243738a3102f63e7c19f419988b6021c542808305ce3d0c38f86c70e2e19840e681990dce39740bd833f14f63e7c14c41db88b22b3c22c8ad1006a052c22c8a7d04d61ca41ba8f430e421aec1c0829f14661ef43df81da88b300fc3ec814b05a600d41b9834315062b7413581ef10be28e43e887cd11ce07542df910507061adc6e7850b0d661164802481b8ac22bb23ecc03f006a0d0c3ec829910362084420ccf314dd208682b8f7c90373d0c39086bb0706075410447d98fb2206c435903090371ca41ba8f430ace1c841a086bb0706075428c81d110351f66542872906ea140c2b3834114f5116e56890b114f90c062b18984829700fc01a8343029606ac30c8840829700d41b9803f06861944078814b1bde0c0422d824704ae1f6207bc0f70fba075449247d993663acc71d86f90a96160475d445b99161f62180c035029618dc41f414b81e200fc1a18035108e0c04181814b083a07bc1b990bf1bce38647598eb504a6091c4358afb00f2116c73a8e3b06ea152c65d414b904217840f782570295211e42484f501e200d401f865106e616bc85f8846909300d401f86510686208442080f1006a251427d803506e600fc2d7884784ae09c437c48418e863dec51a8f7d14fd208668c865103de0dcc85f85d31bce1c5c3a186d50ac620848208826907f2e545368b9d161624ac5c58503220920ce41981c10ac615840eb8982906707040eb90e1167d208e3a18523112624845cb8b6510822e1215ac5d10e2e1b5415a81c09043158c4b8896e8d0b1a1422347dd90d203dc47b47d98e862e545368b9d16162df428386308f770b946b3856113091e8e2b383408a9b112419f854d1bdd1dee1a6829480db01b4410418b9bda37dc2038c14829737f425b8e590936062c0a586ae82ab05545f140f188da03c401284a28ef324641f389288ed7352c438403f806a00fc1b9834d217e3a323a0c31f0e820f423a5ca2b06ae29d23a0c3d70b3e0e6a39dc0af07ed062e1b9818a8e633f3c857844e8d5b19c412c431598160c546ec466f90921584425465981662efa325c5631065173636a8f7b089215843ae8a9c89fb14e41cdd0dd07350cfe19f8abe88670944621433f912229e2199c33f06650ebe6218096863b2da45ad8b7916c50ad63ae8ff921c22cda0e0cb330ac2158c4bf4169984e025e4bc87a280c34264146403f80c20c7401f8e7305d60ebc2198097178e425c11182d3075e31cc69882d11ce60bac18e803506e601441318009047209640b4815f038109ee13d82b516d510ce030822305a6425c14a803b1af5018603085af21b200d41b984331ef63a32219c0350ca200fc030843307a20dcc85f856302ae3a22251c539083d112655a8a7706ae28b2219c11b0d590ebe1138f9a812f128c20c801b1195018604b822704420ebc01f85af00c203bc20f85a70b3e14e4185883f119601fc03d855d0b021122030c035012e089c11083af06e600fc85f843307a2194411382210b5e107c852846d1a62108c27e827104a20182219c53911960f1e3b5877a862315844ad409786120bac2d385a30b5200fc18881170222025a15ac3c507922d2a13dc3c707922cd204bc03506e6107c15a8885012e42fc70c8cb51d5e09ec219853f130d0ad62d780ef05690ebe01f811b2072088418585a70b4616a42d78659075e0ad2176c74f07d62bc20f5c563104d03de0e681cb160902be2d290a50ff901b644b81d110d100fe057803f00da19bc1288c98815f02bc01a80a5013607ac32590650e9502be07b8035015e0c44185822710fa0884337837305da3c843a042ed86160bb42e6814a815f19bc6a58871015e16bc3988527006a0dcc39d90650e83021c746473b8cde352c39880af090236ec82385a90b463c242684731806a19443378d4b18861cc42158f088e6314c405746ad8d5a0c2a37cceb7187a1014759466f815e13dc2d78dc0862b100c6ed40af806a07bc057809b014e00fc18a90ab0c9607bc3a58d5d0f821eec3ec43158c9601ec03e8be9010e317c3a040af81ee02ba0a9c153187903de1118bd881e33c24821846d0166083a057c0f1044e02bc07b803503de0dcc1289065049608fc18a45cd804614e4090830b0b46107c1da8cee81ef16bc6dd80f70b52168c2d3887d02961cc467740af81e2094405743bf8afe156206fcdcb181502be0788221044e19bc29c803503de1944057841f075e106c04b82210a72107c1da841b006a194401182270ffa0efc05082dd04d2037c2c08e1c877f0dcc8328087077d107e7168558877f14e41df8061083e1222057c5390046051c057809f016209a41cd855f08da12241d78c42862b223c18a884687d7008c279826d88462ef20c5c087031503c601a81ef0b5e0c4418485a90b46169c1b980f107d6353401e82b50ca209b4823810120ca021c7578c3d08063aca136c5cd09a1062e4438eb881e30c2418880f105d62e1c37c818b023a169c2d185a9006a16bc15a841f08361cec8238bb7059a09b405085771852156c25c825884db025c1b9826904d91cee2d783090b52169c2d182b509b20c4407886510ef2) (q (ReplayFast.packedGroup 6 0xb060e08833012e0f141e48aa0837b3d242f0873a827b04cc113822105d60754160813d06120bac09981d501df089c1108035047e06f4183811101de108c20f80a70cbd06f67a485e108b2108c09d8b731c1e0c9c2cf8e31037a12fc004855a827b0bac09982270442075409e82c182360ad605783bc855f0f54491888509450a6617480351b8e432c0a08343046e04442508ba501f904f60998227044204f40d280f104a2097e2c083ae834b3c741ec83a7094505a611f8132827b0bac0ea8133044e08fc09e8e1d0ab6167c5b9413d826607541848221097e365c186413386120bac17481d50b5e374c34385e1027a04cc0b485cb0096047408a829904be01fc0c1c07b010238742c0844a8097172c17486871ba616bc50383030582060c2c08a070b9617840d280810aaa12a40258cce830708dc2ad855d0736121448680f1028a18ea0b4c133027a0bac34385e10bb60ba40ea8dd3061200d40b4811d022a0fbc0788423051608d4108818304cf155c2c1858104b23f3c225418389de16240664169826604f417586870bc20ba40ea8dd3061200d42d78a07058205a4181859f0ab616043b587310d5a113a0b4ca070582178411b81690b3e060c2aa8581034b17842258c9700860c7a0c1cd5f02e603fc2ae839b081e02042398b1109063bbc85781ef0b9e1c5c38f86d50d8e0c744118563034a41940df8b890a7e0aba0b4cd4b1abe129c50382c1083e156c2d5810106460c942c0876b15fa113c0f78fcf0ce241944478c4310c504ce17581d51ba60ba415a8133023a045437783c7051504ce17582b50b9604f434385db05d207546e98309006a281c6a582c10606099c24e85bf0b0215d42d28d4b140e0b040c18e2f02663c246a583d302d1060e0c190b31bd516fe2ae90ef0735127633b841f0ab615d4839430385d20cb47fd830284cf178424e8237061613a4717410f9ba6045408e828b0d0e17841748035092e0fac5c382350422099c08742b585d607546e982b5022a047401a8309027a0fbc14582e90d0e17842df8025046a41ec2d08606821f0c2c1938c05021d16fe17581d51ba60ad408a811d006a0c2409e83ef05161a1c2f080af004e2ec420f44ed861a041417285630f750c364c68c8c856b04f417586870bc20ba40ea8dd3061200d45038d4b05820f4c15a800f007a13b411b830d0b02156c2ae90ef0b4a0c2c70384e9980a13a2276ce7b04b2167c2c1855a861b0e6c68583ae856b07541758dd306120c3415a439b8bb64052186c2eb0d0e17840ea8dd3027a41b4090413d85d61a1c2f081d51ba603fc1748309006a16bc595811b02220b341a18173061a11641458423073608d41088267097211cc5888fa7090604f43a08327089a173c1a8840f0e2e1b5418e87290fe60b9463082c8863b2dd418e44b98972155c1eb8c96897317842ed858b0ce21d042274459803e0f5c77c442385160e6c013434396560ba401a85af1b8e432c0538235051612a2186c30903aa16bc01a82eb05d2374c34385e11656046c08882cd056b03fc0b982b4858312e425f8edb05820c9a166cff505160d0c2d084ed0846108401382350422099c1858327026604f4166825886172e9427443098de60bae22c82eb011200d46bf85fb0ae607543cf830d06121784185811d022a387414584b90ab213bc2c4872702020332277c58b215e0962185c76109dd0bae0448d7f03aa16fc175811b1a921e7c7fb830a8b7f1d8404442eb85d6116604482210bf615cc23a8fd10b3e17c2175c089006a35fc0ea84590042009417586bf061a1784277c0ff0f4e29742e787170daa13bc5578ff91a6913be2b1895d0eae257a22cc0890ae6116418681170222387423ac4bf1fd111662d185a70f0d0fbe05280a7214a052470343bd9fee3d221b7cd890e190c0e1748329006a374c7f5830284db08841ed826d10890d0e1f782351c060842181c32d058304cc12c4299879a0ef42778fa7192d076e1ed8daa83ab07540ed8335011217ec2b980350b5e1b1427b8dc105460c0c37685a10b3e0fdc7e885590cd23b6c6a241db83aa0cd404485fb0ae600d40ed824109f60c0c25b85a10be1076e2fd85730dda167c129858b202e350424480a106dd075601a833501120d0c12782c103b61d8452e861903de1d0c0ea8dc30f2609dc4b241db866a02241a1864708b20a620eac1db03a91166323876114ba158c450882712c21e3c4ae43538bf61c9a160c035066a02242fd857306861b1439582a30ca20b045508a5d0ba61c5c0e086d516dd0b0652e81c10ac2236454e878f10a50a8e2418be48533217451a8aaf11c62b0c2dc878e83b723cc57b810910cd07565228edf0e2e1b543b08afe834b20b43ae882a829707540e589248113069401a8089029600fc6f782e70686021c300865b103a1bd422481090b9a1fe20d2c035217e02260a585af011206941a690d90581069604481998c6e2b52044c1990296180401f834303b61bd4044886105322102044c2a30cde3d0c39080890d760692151c2091efa072c15141db833200fc1a181db06a6213453888d318d23d521a9c8610533434c47441db807e0d0c0a5819903b60a640b781c3039644042b088d88533238c0e5816e83b7209c2b1885c833300d40a5860103321bd414c4199806a29fc2b18956829700fc01a83430296) (ReplayFast.packedGroup 6 0xa2a1c3c227007e0c3c1a283d9143a288c4fc89ef1e8611dc2b2871f127e1b1c1c3867c87b300fc19643af84c6301a187c3db061e0ce4113803f07b20eba1edc30f06720f6c01f8ada87b700fc11384af0e2e19842b089f7107227cc45c839d0212073462d875e861f0c3c01f83db10fe203c2c68a5287b715841ed430f807e0c3a1ecc75f07624152187c733044e174438b871f0cc21b1c1968a1d107a27e445f887f039a0c3c2914227844e0f6432682270c320f6619c860519ce41541a5909f0cfa28a41b2883b001212043a843af902216340e0439d8ac6158449b4329859e0d2c3af828b992600ec616422785b60f4c67390550ebe089c194828b0b0214c2194cce70c0a0fac3a84227844e159c68c8d1b0696339c2e7832906a2183c13dc1e104f50ca638b8697007e0dd419483d921ae04d479b8a3a844f346c383834b19ce0b6c01f8751071a120431687010122004c78480e10c0a0df486b8227073a0acc33a8c9f0ca219243578875075e20f2113c52717a62eac5dd82271795107e25b879b07f2248c08f43f7871a02a42408a2487df281479b8a5287d70e3424088e50bed072624c84c4836306c40e443e385aa2dc20f9c37d03e50b7e6bf82de87b7214c6418a98835313cc0d48e5887b300fc43c4329913624b45118df514dd0c96194832487a7186432643c788062f221dec3af1ae2238c099c85d159604cc56143b18cfa34ac78580cf10750ebe47183a798462aba1b7c5ad16250d0e4fa83358d26314c5ef432d8ac2272a194cf430e2e1a5c0e08565120e27e47d48a48864b265449f88ad1f522542191c93f0aca27e218fc49508a50c7666382ec861f10c40ce430983ae3c7c5068c23122d0c1e30081c303f22d4a0bfc4b103ae30e40bf8818818303040ba43038afa1562174c2db05d10bae24a8dfd0f360baa176ce0516361254175c895023d0ba60f38ffe859b3a9c74c8ea1185e101416442c186960a5423e83a0856b2b040eb8aac855f26844c942998782328a145c1e11c2d09ee0f4800884eb08345838edb073109b62358e0c84cf291c4fa8d5710ed092e7f98632844f152c40f41fb86e63a3474c833f03f60f9c51b41f983be07940044015802a39ba001c1f904ea000a111c605190d08862b08563129104ce2818770824325442b28a48823b008c010841f0ab643bc1558268822f160462141158b6e1322088c46b0bed03be12f8e92814f15cc054409581420b2c1598ba90522110c2c5408f972a24ac0e88b0a811302541f1858a809707443328382807f04cc044808f007e0cd486481210532029c025408f807e04cc04483352192048404785af022a044418390d901de357c1bd4111822a00fc09080350266022486482e9066a023c2d786870bc204740888117059a1164211828b004a08d410884b9090621c411d8ec515aa14fc713411d807e04cc044811521920cd4090808f1abe0dec3b58afc822b00fc090813301120cd40478f491ba61784110822708b21cb40ed837a81fb0f9c439403f8446047408a8121007e369c09980890b9643241748335011e16bc808824a807f04cc04490c9024213ec1748335011e00d41118115023a046c01f83ef01fa0a2c0128221046a084435f85db10be099c27785890c7e07bc11d80f71bf1088e0998089066a374c1108227056906667008b30830317ec2b98d7f16220602099c1210b5e04cc111834d1b0e0b4c14a866d087a11142b9868483130af46064133811e0662087c09b00e100fe01f84970e9e0fac08a8845021d04860998121007e43240c4424b8516092a12fc27b0dbd092e83d85ab046a02ba090c1330312048473942339b5229fa100c46f0be107562d2853907aa0fda0dec5fb17ce1a320d5c1b90be904ce129824f03121dec19a8089026618b40d2c5731aed04ce1278189069a0cd409980888313023c0d5413d8ab6157429c8424811f04f404790c90e7a02220b9cd11153904f604790c901120d34111813d0ae617ec1698d950b1505a62fc90fe827b023c8648089069a088c099c30f0243168c376408f82660c2417581d5011e029e11f80a6811f048409e8133044e088418482eb03aa00d404780af01fa04541de40fd87de108a047c30902e6048409e8133044e0bac17481d5006a03c439680fd060e357c3d28dbb03de0c4c11f8251064e2e84718808e81fb075401a85af044e0ba43a0872d04423d242ed85e104a2092c11f845908460c4c0f785cf0e3e1b1c07e85770b0209a4621844f1e4e0b2404786091c62223a07ec1ef047e1fac2398fa70df6208c2b180fd0466228207ec51501fa06241934121826608841848227024202bc17581d502d2029c09e82e9006a03c415781bd060e045486b82ed012e13b421985671a820dbc70e412183aa0bac184813302d20484053c22704420ba401a85af0b960ec419683290a72050c0538844824304f40ea82eb061204cc0b48221044e06941008307006a094407882e9024236ec136801b064e0cb471884bf0b3e107c2ad84210b02104c62190650fc90806184813302d204f4175824b01e209b40ea8f490bc23fd41108227034a094412f820084db0c347a187170daa0b02100c22103aa3d242f08227034a00d413683db0402156c7a485e105d2167c274832c8403011410084bf11020c9c4478c05046623cc32486b911d5))) (q (ReplayFast.packedGroup 6 0x158c49842a58ac62282146ca0b0ed22842131c72d034508f62b38c588467237c6a988da82ff00fc0bf4221913e253c4a584e31299087644f8c23129505fe110821d02fe068c301834b044e090416a821d1e861c5477187170daa1a5c1198bfd0a7e0ad419a8aab1f52237a119cf430e2a3b8c119833511c2308c5284233949e308c467417f8346180c1a5822704820b547a187151dc605fc5018335140105fe30181a30696090411382d51e861c5477187170daa1bf42f2817f066a354c4f6417f8696285c4f58537079215040bf8213209e35e41d79054844f3cd42ce8daa8443158c301821d03463d0c38a8ee30e2e1a5c2d982db114224c41108bfd05c63ea479b853d0e1e03fc2458dab0746264419a89928443180c4a78c2312960cd46a8894c843b068c3c8848318b209ec880416f83a205ba0d1c03f0345082667387511a5619f42ba81e90825068e2b0832d0112084c5fe8a2a826719a481740a7881e4072044c03f0111025e0e8823c8113025c09981a3014e022453f8209043a08842db85d10e421aec1528ad68443025c55d421d8de624b2104c23315962c8c55d40a7812e068c053815715ad029e0998221051a025c4718abb0412029c39442098a1e205456140a786b20d6c04b87c70b66174438a8f2d0e2e1b9434b8661020a159c053881515861244270840f0ab2169415b821c814f025c3e189d50412029c0e5810720e21e4c0ce82fd08c614420d1c03f044204cc0d18089012e238c1138d0f0ba21c8435d8263054b012c56542639ef61a645cb4227a17608cc0b741a3851a08840998097034628d404480970c02343c2e8871715ae1b142b986971a1e27545618abb17c20b8c24880ff0e1e087429a8302834713dc85d8a72826700fc11082a50602172c3768221051a098c04b82a50602089c3268ad7000e025c04485b31e86244438b8661159608cc67b82bd034613cc663813286031d8404b8089060229bc5cb892d03a23dec7be4301812e02247a187210d76238c5658f7b0d310a9614680890382435a146c22704c6025c1d34263812e2752113c09711c50886044809714fd0706003834e834315cc39540ab87ce3af204bc03f0156025c3798561154d02ae05581a10ac2025c0448f4311b21c7c36385ed139607042798a75153e340454e41c18f623d0c38b86610b6629d454f81d119ee0af40d18b231535068e003828d052a099404182a5033a041c10440ab8156158404b8157154d02ae2b081a111b2158c27b85ad011217b453a8dc1000e272c54d84f70c0235547a187151dc61c5c34b86610b6605bc3c98359057a068c07f82fd033a086405e80aa8347180427b8e59043a0ff454e85a51a8a34342b38558834300fc2b088d91396308c54c4173866e2c520abc5c90bfa34da075c10d05fa14fc6004097811203ac2b0803f02ae158c51585b90ba21c5c38e86970d06312404b8173154e28ac46c85b90ba21c8435d804b153d05ce044896d15de0b4c2b985fb0b162bac2398adf0a7e3b543b08ae882af277c4de89f7117216e40e885d11efa1c841ab86bb009627f2075c089012e158455385730d8a1cac52e803f0ba21c544e58a2b15462a745408a9a812f022401f8097029e15844e5874b06ea1ca42328f430e421aec38a869f0e2e1a5c2d98a2b154629d43d787ad05c6312418d88010a6e170c6d8816f043208540d180ea812f02242f28373007e0d1c2b0874b06ea159c6cb4089812e31ec04b808902e6055c326417386960702044c08918f6025a044c227012e055c04482cf02e503060608a1c811329ac04440a793aa21746a788e2811300fc19185cf0e2e1c7c34b86c701822f8401f887f01fe0b6c2ff8573014e396404484731a823d9429181a1191107062ff814d068a0ca20abc157059e025c1138173a0aa1d7c2ff8573014e098c0698d410e3105a6210816882af070404b82db02e631ec19b85610ac608844c480a70c4617545fe853708e6260429f84c30d55030644989211bea299a04bc15715ae025c0ab822701822d141e98d71167e0b062818ca1020a11cc7f0428b9f5e0672060c28b044e0b041a280c085833d0c38a8ee320aa025c6b8875f05b6180c1138157007e0ec419c82c1066a0ef450a42c19126248450e8d5714cd0a2e1138157012e3d0c2b2871f134e1b1c4bd8cfb0a0620544d14207868a192a060c75f0076415416d867d1a560ec412c90e9040e03020e0c561044e0c020b9c03f0739055e0ab8173038215841458345044e2d24167834b012e180c3af8d711af20b045a181c321d2388c5a7892716790a2e113890b059e0d2c43d8d57149a1d7c146826786720ec20e0c30d02e70b6c3018f430e2a3b8c04b82270ac61584188834b0ebe35c40e08345152635e4160835121d2388c0b9872883831d7c82a82db0c0600fc11383b106722a7c19a82671209055e04b803f044e21e401f8f430e2a15841ce8ee30c060b6c4fb8d710685025e187834505b6055c1c3828b07b2025c18681c11e8603c438b86d5191204347c684ad1ff20f14245902116710a2e187834505b6055c301803f05160c347a187170d2e0c921ecc75f209e19f401d90e904b20c840ba4157861e0e1c1a28561169e173c38b86610daa055c3af867d0106070c46c90ad1531055e2b18561012e070445281571f190a2e1a5875f029a) (q (ReplayFast.packedGroup 6 0x20c40e688ae857b02d40048c0f041d065e1778196841b00fc176402d85de08d4101820d00590ad62d285a90d810abe1d183d507f5098e24685c10b2d092e0808627089901861068060832f087c0cb419983322e7a119c18f1fdd01260248228844f0bbc5d74045808a022205dc4a10175013e037804e82e307847f2413b827601dc39b8170809f023408c83cf009d08861e680510836382a10ec377218908562d484a8833f01fc0cf41fb849632b20d8c24f1a55068e1e38bca830b0dac1b4860311ca23d42cf901682ff180c1a5822682df1e8c1ba4067807e019a081c3c10a81019e0d1816f21b6040c0bf876114ba06140d885d10e421aec03381fb05c62ff402585d10e2e237c29e870f092223720fdc1a321b629740d885d10e421aec02588c680cf019c0d190db0ec229742b985fb0ba21c5c34b821d09f6289c1718bfd0a7a1c3c1698d050d4610d440241b194ba174438a8a3315822ae45408acc830b019c0b781a302fe1d8452e89d3138e174439088b50d76012a0bfc5fb2202120c7f48f850d4505be0d18067020606140d8816f03f613ec0bf8a3b0b72203c5fe82e30ba203fc29e87170e1e2b246fe8491157d05fe033826b034616cc7a187150e3e3b8c363821502fe17a42b3832f055e0b9c39486cb206a140c48b88190ede330a0bfcf430e2e16cc0d18067144e203c5fe82e301fe14f40bf870e842b3d0c39086bb00ce116c394837508ca29f41c08383018e0a7c0d382c30d161efc3de86d082df1ccc2e887151dc6271c4e989db04662fd40b741fb830a06c40fd822104c6019c1b98215056a0b7c15e8eb685bf112461182e6857b3d0c39086bb0e5214641c142159e861c5c34b8067042a0af416f850318460b9c39442df94863ea447842bd88921e5c57a422193b606c40c2873300ce174438b89c70e2a3b8c2f4871f0d8e1b541e5822104660abe0b785e719fd08ce17388b31b2222f20fdc1b100ce061423981fb04660b7c2ea880f0e420af447488f90d76112434c8b6884670f2c7a187170d2e1b541578f430e3e1b1c38b86d5056a148c0e88232856b3d0c38b86d51ac61d9415a42af80ce08546a98bdf15e907ee1e580670e66174438b871f0daa1b1c4e382210a4607ec0e888c48443284c6a98a0283f72f7c60d85228363068c20e8b250346019c08181851916107468c85d10e2a1a7c771871d0d061c5c36a841909ea0f2c1f4822103f60d1c169814f04c606c42398f27089602341eb426385be017c40741b18442068c20e81b104c60a363d185ea84c7019c13187691459098e52c833f02de23320d8c06706e623244078bfd05c600dc29f853d0a9a102420686ab04163ad473a872906320eac061807903610886033828d139e1da42248a0313c205bc45d41858346061408180670c02346424185d10442068c0338d190ba21c5477186010482001c04583cb04c620342b382af05ee2ff455f84911b690bde5308a710a6e19fa157cd0d067e0dd2131cd190ba21c8435d87151dc6068c241860100ce28c453d8b211591088639086bb0e2a3b8c4e389b91642276a0c2cd19030908762e887150e2e019c208826311922ff429f853d05ed061610e8067034618042418103011617440c287210d761c5438b86d509f20f2c1108d5308922aa424882630e060e0a131caf9211628f2110c5d10e421aec38a8ee30e2e1a5c033821514622c8415e8b62843b019c0d186010906040c04585d1030a0f2c30081a300ce120c081800721b20b4c2c585670ba21c5c36a808b0f2208746a9844906ea2ad210ec5d10e2a3b8c38b8697042a28c440785eb026a0c1c84a421595e629047d488ee830b1c8435d87151dc61c5c36a8185042a354c4f889bb1642277210ac7210d761c547718a0b13c22c844df41858e421aec38a8ee31436270459089e281171e44241860109f210741138f270896011c04582870506162c36689af030a0022081c1a300ce040c2fd87250346040c86d83370ac6175438b86d5042a08745fe83370baa1c5c36a82150ae614fc29e86ab06a60c244c78990842b24e46a9893a8207019c0d1830104c6174438b871f0e421a5c36386bb044213ec1578563135622c44bb894312aa1e043c18cf70d320744081880f17fa0b8c14e835501fe00dc29e82151bfa1c3c4be899f19fe148c24985051b150abe0d182210602098c2b18d5100ce174439086bb055e1c7c363871503460c344078bfd05c603fc29e8302861b253c44f89471a022532157c92f113a24cc65b893c844308842b189991162308c4a1422180ce0c0413185d10e421aec38f86c70e2e1b9436a8563061a0884157896f132632dc45342af855e24d461188a2855f0abc1ab8970855f0f246a98971055e05bc454430d834613d420e830d1e4e112c023841907ad0c3603381a30b0a0d3c11343018b6616e418043038c2205fe24583a280cf00fc0bf85ad00ce068c103c4fb0696360a0bfc067040e068c375817e85bf234c6118a5682ff05fc55a82bd984623a2103c067034605fc37589da80cf0a9415e81a300ce0b7c2b985a10b3e156462c84351f49019e0d184fd09f605fc1be83010b720b8c2b188b11a9e17445fe880f0e3a14fc29e821901fe1a0c16d82071bfa0f2c4da83e9133e0f9c33f840b1cd20a7c03342a5854a0af42b18c2312b90c062b18954857b) (ReplayFast.packedGroup 6 0x162a1afc1c918c50d5666182ec822f045c68f4149837241da07cc6b5029203e41fd418f89f20222072c0e5031e19042664353887e122427b83d081e7048c08f80f307f1021630f8fb301090cc601f8a048623008c491869d08490ba62609084857b1e645f9418983a21aec333838503121fda0f2c4fb0001073624b8322833b041c6fa81cd0339054e19c8d16824f159c7d840b788ba02da08bc87f00ce0cc2067cdef00ce3dea029c03f0c0218fc396853100a602240678127022e04dc0a98c671a4e34cc21789e7161a308c47d41538a6218043968053011218fc09183971182079400d8008826f1cb4300863f07a1049e300872d0c7e0f4439680530112094412786f0822f180431f81170f1a1f8c0868766822f180431f8531022e22dc4f481f90fc1045e08b88fd020e07e4437411783f21302029c0530426180429484f10c7e1cb412f8137024e24245a081171669049e2b08126826f049c3968898824f2884300863f00a6084c29484f10e5a097c4958b8b16d6045e247810d026d014e2c1872d0c0218fc1e882bd0a521784298825f0fe2045c70d8053188600ec783829519720c4469340538c0218fc396825f07a239e40658e1b0a5213c43f88531208611c426c82e9003e049c760806300a6349c03c8331029e23040f28bad200643040a9861d052e18ba08bc7f104be0f441a981172086007c0938d2503f20cc21a9c2571d210ba639685312086004c1f986010a52410c009801f09e21cb426c863f04be0f442f0829505d210a460c8dd116950ba629880d503f201c215ec6010c7e1cb41e8825f1d8900460089062848737cc60a84051bed08367528c33080a3a7208ec02710da375203fc2db023a01fc1b28363067208341a5820914523102106c339023a01fc1b283630c0a0af4514848703d21784299411d807e007400682db200208a43c880890fa501fe08e82e9067200fc014807f0036020405281491c0e157a08ec3390c0a427c121820d0239090e19c814103ce090c0bb420d807e007419c8605213e0034114801b041a1d1408f867319ea0224348431186222502199c2a908ca402c2f3856e864b1b5434b80ea821f003408743219dde14a2180c71b1086338c48d42e58ba23d0c2da8b2e81c7038c1e140cf819e304216cc29b07c10b362bf85e284bb09741728b7e85930d1468b42c78202336c6e4844684db1bfc642425d85ca0ee20f9c4370bc506a66f68df3080630520cac00f08010286050845083232f540c884051015052e05a86350372431207ecf21036e0524007802301f20abc1eb40f582e20fa202ccc031b4610146cf4041994e2f6c2028caa8063010471b80f50062172419b8c2f0bf606a2018c0fd00822f0c02c8029006103d6189870704aa09446568e6f1c2a02fe14d8c6c806338dc02b81ef21c6378457d8031218e0fa474c80f50e0e42bc12a8251195a3a8405f8e6f1da201cc22a852a81eb431c1f4812301ea107c66a84f31236388207ad0c707d236ac0a540319bc2347c07a870704aa09446568e6f1da200c40ca871081eb347c6f08313185e00ac30e86430caa18ac6ad80f5099a3692020c249185e01042e485fb066e06a60f98e99080a2f9c750404181fa0924122802903de438c6f08afb0082048c86383e90352052e74c81ef1bc2438c75382c9066621941f38ab8808337847378c2f1a3e010407a83211b4a223c12e40fd805203f42e485fb029607ce7c485f081fb00a40f980fd218e0fa474c41f386f63964136414b9d3203f60f78de10fba222c0a580fd03e503b60769064856b3714618426d8662347a035cf1700a901662d082b480ab176466c40419ab630bc1898f211a3e01040718fba805331ec02a802900b20ce4302836506c60b6c1d085e11e5e0c9202cc05506ca0d8c01481e9016a0ce42408209005201541b2836303d218141c782bc80ab0ce4715802903c20b6419c805500e2003c0a48249064d015601481e105b6181419c909f05b20e7c02a832704b20524010800f0451015611b80b504da120462c4029867200a402a836520ee37843838cad06fa0b6c33e8ea7034e39bc0788e9900b2118412482511c6e385414d870480ab0ce43838cad05b639bc1cc80bd1e020b1c02a8d5a80530ce41be8c2f00a6180c16d8e6f01860b1c1a8836306ca00a468b8ea701e201ac0d4830102460f446488d1f12361304437406b8592221c166891b20ca2c444918148805330bc78581ed06c2209406d8e99195a3a841668029035201ac09186251a3e184c19881350e460dd2163ce6f06fa0c4c7468399053a3c2c16383611d4e1a2c3098e9903661a9c7ce846106be3a7c7d68ea90aae395a1a1c071002e317219fd107004d06460c88d8503221a8466f432f8bc20a24226432d90da12a2194c33106ea04d210ed0c72089080e6708ba880c3080c030400b80160872183c5cb060d02ee17880ba864b02d4240868c864713d420e8bbc844308844e6431b845240bc659419d8cc60672188c997021a22ba187c33715cd0c3627a80fa8613148c28d886510d505c686383b6823b03c416d81710c0a0b6400482bd0b1608dc2418327145e197c5aa8c050292413408e430785e2394a0a2c145218a136a181c88316ce07344894301883a13d46d584eb0b4216a407a86e306550bde04f801885db431c30642df9352)))) (q (q (ReplayFast.packedGroup 6 0x5dc48d84cf05e5010e5488067164e24040e88ae4800b381401d876101ee388c72c8923000a063402384d3009a010a023ce231246396424a80f700763814002818d096e1d840a3806103e2013440180470ca207c4051816701b233242358558809b19640f883ad08d20f5402680891bde317c68a892480c3388c491849501ee00ec7028e59000a051c0c6866904b612dc3b0806102ce06d406e83ad07aa0b5c10e40dd800e194406c835301ba3d1206cc37303220b9c37c40619c463964491849501ee00ec7028005028e19a412d8047193610b40dd80d9043a018415740479c46248c72c818d0ec203dc003877f03b20b9c74640058162350481f8043027e3b3c11981b7022a1dfc6728ddf1bc631fc6be80051bb9010e77984d2807700ec07b804721d2439c316809f02c2010c1f6818b1ac208cc06f86508317335483283ad18562142021c04702c218b401d80f700863354030c3ad18561942021c0f7008e046c0b090e9007605dc089862d008601ec00384950b5a062c268806105e6009a0c5c4cf17f105863b080f721ce0de431690e9007605846b086510316093c0448def011e345432b416181ee04540b0808799aa0eb42694047807601ec3b080f7010e04547118203003619a4380804706f2009c1d686510df2093c0448dee810f381401d876101ee021c6cd8e22810f00ec0f780870466194406f831501a60c12043c1ef007601ec49186690e02011c6428027013e0de41d6814717d2214404386f8846701b40338742843b001c009874d063d080e1368e2283d70b54101867c835f009429d8265035d07663528de91dce321441b8290823f001c01f891081ef331c01f80f705e2076408f81d9008607aa0ecc1d9043a011c71141af8ab606bc2af421d83b207ae00389c483b303dc2d390a5198e03dc17782f1004e00fc24a821d075a4082061c0c305363c4c16c40f781ee1bbc29c853b007e172c00385ad1c4607640a181eb1b3a009c02389c483d7244438441d99e061bba07bc5cb007e1bbc29d853901ee0b4c00384950b5a3f2c4e68fcb218e0fc462b811e81ef125444a406d81ee01b20a4c39f0292015201ec3fd007a03ca0b8c3d7008e0a5200dc01b124505764e1810d11a1052e1a585e1000e176c7ae842b026e05c41ff4137869607bc0a5815d0e16120c09b415d8696176c0f7863f029616042ed85e11eba15642d2841e829707642ab827f04ca057404081eb048e176c1a58881085607bc2f08f5d04720e34406814b083d07ae1a581ef0856155c14181eb04fe09641518ced0aae176c1a5842b03de17847ae82a30776107a0f5c5e101aa0d0c00b849711da0eea0ecc1d90696176c2f0852903dd07660ae834b03de1bdc21c90a082bb02041a585db110210ac0f785e11eba001c1409093043e08943fe8617049e057437b8eef01e5057611f8c2b15160cdc3288d650cbe0c9c2ad815d0ace0c4420e8376835717f40d58d6e832b15e405a85f3055a162a010c2431de6062a00dc0210036312c0ca417f8466351a08ac03f068d039e42e81eb022a21741cb807f022a0b54301885d03b21c5477180e710c2217c08c833510b205fc1c1411583b21c7c363811510ae039c430884f073a04642838cff10250e7642e81d90e2a3b8c08a885701ce218442f8563104e0e0c04588591a1a159c406439780ce217a08ac11510b9076607388611e86217a08ac03f01ce218442f8f430e3e1b1c38b88350ac6209c003881300ce0c9442a85ad070613ec18e8d830232322c42781d11cba2162073c76110ba217c01f883502ae046403388571dc21c5c33083970b5a1d243a38563104e039c42c849709e6396407f8f0f109e1ce440940e786263b8438b86e50d2e3b6427f8cf90f9e12440ec81150752188407386451ef2133417e906f0432182a0abc15700cd0e5e42b85b710aa174c38b86d51a42204a079c0f307f903262db85cf0e3e1b1c70f8d070a0e2bec2b585690192146a1c7c5b70a8505160dc814481d316d40744227867a089a04ac2bb01290a8e30082a28313062436d43599662240c6118b18847b308c54442218672427a100ce11182d056e1098088823300fc56789d311c20464095cc23155904660ad8acb0a8e2b3c0338a8f0256216c27d8563023237f43068ab9067a2b341f49060823304ac42d811915962b3c03387c112c6175438b8201032e1ff2100c12b10b61f0415b896302b600fc56589d30a8e2b3c033869705f60b8437781970441056e565803f13a6151c56780670256216c470810d155a158c4b187c102b3065c625412b959600fc4e98acf00ce080453e85d50e2e1c7c3298697029e056c56885c911c241040f78107219e056417d8351025637841708fd482b72a3c565803f13a62b3c1008a7d0baa1c8435d871f0ca61c7434485630f7a1efc2d988e120822b3408390cf070a056c1ad835901863e5c2b483e521f9080656582010ac6258a100cacb159e019c19c85470c061f041588d17213e2b440dc835106c62c4411e837481f71b143be85fd01f61b740f088d503d23cac05a40fb89e202c41008f6108ce03ea100c5fd016213c407d846f040217dc2cc8388870f109c04443838ac2214a131c2e304c5064e1e2873e81d316ec2e08b8280b3010402c819301d10dde54a82e50e2a3b8c54b8d0d15190dae300852500a6) (q (ReplayFast.packedGroup 6 0x3b62e3803716fa158459d84f90bfa15cc24182a30b160cdc163825518550396536826316f901e634a8c48808f2acc2e48067155d00de2e485c70b62011c0338079155a174c38b87150e3e1a5c3728f2d0d8e03b45298b571e6e312401b80fd01f22d7c2e28d4701ca3fba07ec04700f216c42e987170d2e1724076806714a6056c62440ed808e01e42e48067066101e62e4804700ce01e402a85b1007e274c4f285d30e421aec02588be80f3011c2e4806700f216c461185d30e2e1a5c055c0890e6a234203cc5c9008e019c02a803f0b8e16c42cf8079091e174c38b87150e421b54372869f0d7612b42b98559081e139427081ad1fd20d4405589d31726299c3fd8b7716062ff418c8f7d0a1a0e0411780c704ee021a055ced9141e296c6a1810d05c61b24105407981f200fc03c8a14808f011c07c80ed15b2171c2cf85730ab204041e8833704be02aa076c5c7111a2cea023c0fd0b8e323c0768ad90b9216c42cf85731fa20cdc2ac80e1081e040408b83e7008e390c7668a6902222e5208bca5f16fa0b8c147404787ce011c7998e4317162994088c54507920b8c2cb40fd81da2b642e485c7155a2d6452a8b6116d60b8c29b817d066d03e62d08daa81db00fc4ec40db81b603b41c5879d0bfe03e40f085790bed03e607c80db81da0e5406d81a481db00fc07e80ec821f2b5410b89d881fb078c0f380f98bfe15cc62c80f902221c6a07ccd7f18f63e140c240df89ee0c8473140dd8f4205c202ac0dd01f2037c63d803f00aa019c4ea8119158628d44718ad31eaa203c5fe8c230e2e1c7c1098aaf0dca1b1c04484fb02fe37f455d40f9807e03bc19c806713aa019c53585cf0e2e03c634b885d146a37d447140ef807e03b600680e681bf0b6c3a98d1b03ce12942f083f70bde06f206ecc7b00ce00fc53580ff0b9e1c5c34b8be113a9015602a8573101101562d085990b3e36ac04480fb0ae63fa47e8816904fa12f40d28d830e36093c02a40d99e1620940d8875e80cb147c03240d783e6162a064c10513a6140c4e840b98baa1c5c34b80b913b5025e2e48096818717ec5f340b386d215ec69f404d809a0322052c04d1ab1026e026903a8133013423d408f809a18f2043c04d1f2d021619c800c810302140408c831511020686b8081010a086410b833705ca1c8435d871f0ca601fc043818f029e00fc044831d01ea023c09b9100811f25ac45181070396433c5dc8384810f084c040c085066e0b940408716810b00fc4e44081829e0814361407d879e1ff203dc10d013101d646f8075155501e6611891c80eb043417e8ac51f2101ce64a826f04e63822015c085005501ae08a8c3f045901862848569020901660e3850b0a3901363e8804d0e2e0182026c06b00e601643e2804d00f6020413584fb0fa21c743418067062603dc3db85b700ea0f043d487c9058e0f9c76a8c45025a11cc169806301860bfa03ac4fb0dca1a5c03a80791aa2341403e40818dca1a5c03a807905f216546a8807d89ca1ee203dc7af0ac21f12026c04d0f6901ce01f8788809b00fc026406b8fa201867aa87c880b301643e2404d8f12198403a8073009901662b18776809b066c3b140498ac62a42023c4ff1db212442e083e70db1010e01f89d2805b3d0c38f86c70a0e33ec38a8f2d1a0e1ca41548d6d071e37ec00ec3df08bd00468218150801b0b6c006801d0902120c24380111a5619f441d83e2803b4244301858b04f601542974011801a01fc328814f0906121c00882511de21c4c04484df01dd004616d800d01e21604240848300220964099891a802301fc12480e10ab604f42cd853b1e520e6418086f707a10036016814f0022011c3018bc31e1a03c416d80590086013403e801d001a01ec040810f0452012202cc3630d610136008814f008e180c5e18f0d00520bac0264049841e160454a8059040222bc46182171255010e023860317863c34021804c805b053c00880470c062f0c786804d008600440a78049005a00a40878c90805b01240a78011008e180c5e18f0d009a172c24a8275005a0c6c04481f500c2060c211406182860c1c1248be88093053c00880470c062f0c786804d01e20b6c7858b170092172c24a8145005a07b4412831b0136036c044858b03ea18346628555065901260a78029021e0122026c1231022347a023cc7b05b6180c2f085dd00aa0e7c1a881b903da307c04d858b0052159c00b81230652347a00bc0f7092a03c48104011829e0b6c026801100aa0e7c03580db034a1a92008c14f0ca2013416d80171786180c78680f100c2424425b841f008e0044076835e80c3053c24a8d39123612cc79040178292018400b803c80c3035c06a81a50d4a0e62026c123022d01260a7802901fa029407c8f20808f19441c482db0c06360469585df0022431c0248259047202cc15c8b171e120e6c7ed8cd50601010e85482eb005100ee1b18b2c800b03dc002803b058a021c002803b1e0e03fc3b080f71ac2326c0f7811b02d6334c02180670de22a42021c83f0692195c02185031602247c53286151431010e83f881b009a18c201dc0430076001c1698f448087010c0028cd50766337425a80070b5a0efc2f140439bc2001407b8d610466010c023808f009b15844848aed03a22d1a023ccd3023603dc00385ad011206bc4888251139a) (ReplayFast.packedGroup 6 0x135a060c02321b102de011902a815b008c77440ab804609c2052c0230bc500e601c88db021622d204ec02320e9021601185a50429020619a84f5006501a6033806900ae28d2034c05500ce0204034871681033d0c85c40698102019c078809d00d2125c6d5808480d3020405285b9006a019c2e787170d2e01a440740a5806a019c0408a530236163204ec05500ce020404e80a51f0602ac019850317be049c08240a58f0a021204ec0850f0a021427d8081013a37f407f8067101e28d204ec05500ce02042808a3504ba00cc024880f0ba61c5c38a871f0dca3cb43638abb0922131c3bc809b82fe0462042c0890426019c04280ed010102160408049010a0274044821300aa019c04d80890426019c7a187170d2e02946098c4914ce292452984771ae22f7c01940a58112084c5fe88d0813b01540338085010200d405280ad1e86027438b8697018102b6537892d1aae226a04ec2c100660d2c6b8805500ce21fc7c18f430e2e1a5c36a83ef0eba027401940a5804602141a5808100ce01541678345014a3e0c2d980ab0c0619f469581c303ba0d446b583750a06159c01980d7061902ae0338a6712421d5455640a58046081a04ec02309ea360a04dcbfd14dd0216011860506960204033805500920dbc2f1822309f2063c0198213010a16cc04d890f1a46241a04dc0230c0a0d2c2f1818f04260dbc040806718262ff45294085925a2db40c98b4c810300d403389d4806700cc563407587920122019c03300ea237c56185d501021c5a019c03f00662b0c2ea8717010a02241098d8f011f1a5c37e86c305f203fc2c9810309bd0216396803281030c945554033806629ec08c8ac700ea02042ea87210d761c7c36388df1586074461185631556258407b8ab70096387c5644075807e2742019cac30066158454e40338e5a046403a8ac700aa2b2480d8033158e175438f86c700aa2b24394810506a2159c3078751038611cc290403380ea2b1c02a8ac9006602146b3899b0e523c441a881c318e101d603a8961010b158c5614075804602140198ac7069603dc67380750426180c16a85e301120b443af8445087a110c3428575067200ec6c040858a2e00fc0198a150ac624ec19c800d022e20d203dce951862100c74d405d810a039a019c05d006601ec48f8a6517162d841718049079231aa03dc03300ba019c531891d16be0b8c03d4033806602060338ac280672e2c4d2834b0c060904019405d807e28640338a1480af015c189806714fd015e011805701f2017427d83130b72019c2e890750e421aec04084830232012c4714081807e0694169834e80bb0c4c0448213007e019c5fe89d480af015c189806715ad015e2dc835700ba17441ba87291e8e1c543908465034e1a7c35d8381053e031c2b6867b0cba023c04d8057062d0176189805d010205b46d84081807e0d5c18980670b720dd43948f470ad615a40e181a7018e4404044821317fa27e43ca810080bb019c1ab85b90ba21ca438b87150e421a5c77186bb00ba32dc281891d051a02ac01f88be80bb16e42e887210d760d5c1ba85690ad6248480c8381039e07143fd85b90ba21c5c34b80431a06021a017c0cb03a6148a011c02304ae2f0a015c29b0139008e2ee85990bae16b42ce8121174601245e8802309a2068c1e884350882109c24184e717962f345d38461075216042f8825d0ac6186c31486bd0829008e0908cdb010204845d1802b0b022f0c5e98bc9005e2f442348f09076a02dc01185990bae17c42d685af0b3a13541238bbb00ba3f340928bc51756179c09a405d829e059405281a7176500ae0408ba3024217742d683d108820eb4056842719ae21c43d08bb5174e2eac04e802b052e01745d9408181022f02090cba3179e012404085d70b1604b42cc859d080e04845e4412d8102175c2c58f89174631d402441219952134208dc15d14a504062b2808681330a7c04e408184a62f0a026c1011b1a15c2024ca950796012408d8099009a2a442b08a8709061d6c54a8a910102214430087ed0f562a1c088c1f922010136548856112b2235c08c8a950baa1c7c363803f009a07444e4811101ee387c545404d952a175438b803f0fb627741928a7701ee2a2c0268ae281330cdc54a804912fa240c54885d50e2e00fc51f83251ae603dc08d830f0fd21c8435d871f0d8e15840b980990c02020424188511ec607e44064099951616dc3f38b2903a21a6467f8cf70a4606cc282829d0196026208dc03f15220cdc301875b0696046c2b08a3f06b209040b9411b8eb60d2c54a8a9100fe180c2ea8717007e158408d89d311fe2c3c19282411559046e54a875b02362a2c365850706a22c7c788411b8eb601fc07b8117007e048c17483391a3d045e16a8ce70c060cec6328d2b0cfa0d8c0f1803b0012405c62c85a516220c1471a4111847a235a07ec9d30256248207cc0470dd901a67f8806881cb13e42fe857309063f6c0d582dd0329011e2e4804701ca019c01f89d481cb00fc0238a21008e00fc44c80370bfa167c27c86730ae6120c2ac8fdb082e35bc3708fe8808f039402385c90b8e03e4033875911c503e60338aba81db2ff409040e5806e17f4640803701f6171c2cf85730ab204042e48fd101c203b46478ad9008e0cdc12f83d107ce38f478f8ebf0a8a1b4c2e1907f01c9))) (q (q (ReplayFast.packedGroup 6 0xb1c1214081890611cc2ea800101021c7c36380290e86148c08c4081807a01640e4806901ee12ec0278701078211cc2ea871d0d060124213826b029e0cf40fd840c809f01640e4804900d213ec01f8ef91f4a0ff407985a109360cf408e815f123500f602c806700d203dc02484fb005200fc000804f079e023401e844f089a092c076814b035214b43a1407b9df21fd48538299100d019e02c8067079e176c08d8c7700d203dc27d82c700f601c419e8c4b046a02ac2bf80cc80f7016427d806901ee0b1c024807b067a02ac615407b80b213ec03480f7058e012401480010156435c3a181ef048501ae19e802904b208d409d802680cf176c63b8069032e01647d28d2d0ff9015621a8e50808b125c019401d8baa0124000801d167100a6022803300b2354401f80690672003416d802900b220a463281291cb101160338069067200a402a803f01023f3c30182db001a011426e85d50e2a3b8c02c800109f601240358cc704ba0b1c15a809300f50206014800112ca00fc0348339001a0b6c30184dd00ce175438a8ee300aa0164000806b198e09747388279195d01ae0008893066a226a033c07f00d100a603480291a360464014805901ee01540008abb15ae1b2c1a8904e805300043e3805901ee00fc014406187a23a4a02cc05900c2000461188e280c300fc02e405f8b4a408202ec00113a901660008aae80a30a04044402f8a0600ca016c5d50e2a3cb438e868906260f9c7a5854f0aa6132c15382311ee6038a000c56100ce000404482130baa1c5c38f86c70dca00b401780f700a229d46b88033007e272c46c8a9b0d860dbc04d405180b2055c028405980a2000403381190bf6025c46c405180a2000455340519e861c5c0168001005e014486b834d0112272c109808e80a304641be8001005a00bc0028a9b1e861c7c363850719fe2362016c0490baa1c5c36a86fd000200fc044821318aa15040168591095500b65eb8c9c800300bc03385d50e2e014401682130d8603fc5eb83c1032e089400080f905a601241e4869705ea1c54771826b05f2163c02e88db00be01840608059155a1764040406184260cbc1448281083a23b404540598f66175439086bb0e3e1b1c06080d7155a29dc67b81d10d32018402c829d010e148a000c4fb1df2000202ecab10f960792016c02f05a6067c016805d0222203202ec067005a00bc169819f00d6014402e80a70492019c028806b005e0b4c0cf802d0baa1c74341805d014e018c024833d062609ac71b8e6f1c2a0a6c16c8fc70a7e1a3c20680cb0585029e024833d0baa1c8435d871f0d8e1c7434487170d2e0c4c12c822b046e029c07f817901fa07c41b081751856121431a40a782320bec2c688db156229dc2c9858f19fe1544199869880bb0b4c0cf8158805b00b401782d3033e01ac02882f500ce1cb402e80f7006100b612b872d00ce00bc16986f300d6012402882f50baa1c7c363805d1aa203dc27d803301ea00b4053847306120462053c2950bb60a12016c4fb03de0234079870104860464435802d102d01ae0178067069601ac67382d50ebe035c82a82d108860214133408b81f200cc17a85d50e2a3b8c38b86e50d2e046405c869305f2159c2ca80a70ab902160548c650011017602882f500ba00e601c80e680bb01442ea8717084e1b0c073858d14ee031446d4051807e019c2ea871f0d8e00bc0cb878b0de6014420e808b1916274c0ed800f011a073419183a50092122c23981fd0a36282c28389fe80a3019c017803f0f161bcc0cb80eb000e34b40428051180a3f9a028c02f00ce00fc3c586f301d6001c69680c113a603dc0cb810b019201742b3835100a2172c013886d0176050c68e832a8217175438b80330daa02e455a853f03ad03ae01f85d50e2a3cb402489db0066275c6fd89ce80bb0dd43cb8567021500be01780670baa048403f82db067200fc301871f0d8e1c54771805d0c3203ac19a803309ea10740b783510732070c291847305ee061a02ec619005e019c090856300fe0b6c024805d18ca331c0c38033024a046202ec02f00ce00fc02e4125805a257a090c563005e01544b4411f89ce00ca017c03f005d021e23c8086805f0a941a7802f0bf6090430c402f80ce175439086bb023e158c4ab88a10d3207441c2829d0eea0a9438f86c712d2387c1ad895f0092331c72080e7005e021a08fc119007e0d3c0608618818b175439086bb0e2e1984062401d8e2a3cb477187170dca3434287801d05523d4a062d0cf039603141c2401d892235b47a5801d1dad045e2278fcf184d002e03480fd022e079c19e81df0282002c7f3411b85a2022207ec11701fa01a42168d6502820cf46cc40fd80d2089c07e811b044a0b3c044808d0a25046e0348cb100d2046c013849f03ba078c5ae80b507ea38d208dc11f01fb00fc08d811700d2175438b8661038603f43978033024a0484093850313a62ab4490810d0515049e7c18a22824b175438b86d50ac603ac28188b1128604e44cc40eb8ac6175438b86d50d2e274c55680eb115503f60e1811b01f9048663e88ac81fb3e8c4e9812b1fba03f208dccc700d1045e0348cc701f1042e1a08032820b093c00641038dfe0012080c213031103161bf80c480d713e405b4023804601aa078c023059903b601181f281af008c6c140c78046) (ReplayFast.packedGroup 6 0x124000837d00d60f2427a803d155a00c4037800300663cdc7dc864f025e33c40ce869b02f60e2c04180bd0d8e0a8487a835c80230d2c67382d50c062a4c164814d03720044004858a802300441a2807b0c062a4c16481b9069605340078ce70c72029404a80b5162211a40f5806b07a2038475e8e3f0a963b1a008c6030696003c1a28ce718f600440a082271526053401d82c903720b540098d2d08fe162c48a80c68027180c1a5800f068a339c63d80111526053401d82d5010a405c182805e802301cc05284f500d60182007c03500920d2c67382d50c0635c4019800f01ee0dbc1588069067208840a9800d06a20d940e1807b01ce053402680851d3611cc03b83e700ca0172007c34b21ae006c1a58603001e0b240088751014a090442180db1bd100460078603059207740f18ce70011003e00d803500920d2c67382d50c06039c006838b011a0acc045875f0e0e003c2c580d7048215cc2ba86a50cd60e4404890e700260042007c01b006a039c006808b0ebe1c1c1c5834b0c06034c052824104c23504048800f028e1aba045c035020a039a00dc60f1a56006c1a28b17011502361279054811734ac307834501b1006e30781dd01ce027c6b8803319ce00d402081190036002c0988df500c61a6c06886c721ea00aa044c02506a9021e2b0800180022b52040c001021d01f60008e4480db0004036407b80022b6203bc001033101ce000837a80e3000416f406f80020c0a035c00104bd01a6000823a80cf000467e406380022af202ec00116f501660008a8280af000452540518002262a027c00113f5012e0008b3a8087000445740418002276201ec001141100c60008a54805f00044ba402d800226da015c00115b900a60008b82804f00045cd402180022a9200ec00112cd006e0008a388033000455940158002254a005c00111cd000e489800180b200b4044806909f60074014803f00320cf4001800104b2161c1a780a4800301640168089002a0f3c1e68003001601a400c833d0baa1c74341804909f6000411a8cc700f6273419f401580b200b40448069003213ec77c8015046a312a00ac059003200b40448da1000601a419e804909f6007412c8589058e045a001c019003a3f3c0058059005a0224034833d070e00048808003189607dc70a80151959000e00c800b000600a400087730fbe07443ff400b80b200b4044806900320cf427d8029001600841e683cf004e3c1c0b1801b096e168408e87911be1009e02c802d011213ec00c800b003a00841e79037049601a419e8049004e09642c48c2a804f0164016808900d2006419e84fb0016007401083cf206e092c1e685d50e3a1a0c0248029007e000411a8237048a01ec4e68ca500fa009c0358077013e121402082b5069e09a47b2809d01e201cc185820d1362179c37c402180b200b404484fb00420b1c034833d12360122010c02d0112016427d801d1f9e01bc125804e80070164016808900d20cf402484fb003a36f466382c71bb6008408b83150b0216247e782491bca373463f80031c6d00860168dbd00920e1c00e802b0fde3f3c1248255004100ae0168dbd070e00742c08589012637946e6809918fd00660148001005e1d0c0f780191bc1008663f8dcd005638da00cc059005a022401f82ed09f600647758019005200bc0f780010e86012412b81a8803300a401781ef00021d0c01680890092006421a846d04ae090a00cc059005a0224014802f03de00043a1804909f6007401f8257069e02ac00c80a3004100be01680890c020074014803f069e02b2016c02d00d200fc02c831d003a1b3c1f48251049e0124615891b09062ffa016c0690426093c11f80490002238c2ea87170e421aec0188e370d2e000402c802f05f207fc08385930b2a0b842c78043007a2e4c4498cc7005a2dda021c01d000226b4417802d1a52267201ec1070baa1c5c34b81ff0e421aec38f86c70cc200a402b8059000200f45848867198e00b453c403d8d3233dc0e88cff04f20afc291845717de3422017c5d50e421aec0148001003a016401f89e5127e419c0218a1f0aca3e6402589f91446354401740318d2e19840148001003a00fc17e88bf13ca24fc83380431b661fda00ec069003a172416980c30349007602c8031102a00c404480590baa1c5c34b8225043e084c01f80af003a13dc01e81d501fe0bf402e401d80b217540148001006200cc38f86c70092001412e811919f600745a6403d8062016486b860100a2037c2af403180b201a407b8031007a018c02484fb00ce094416384831855019e127803080c70004014874303de093c6f0403d80b200c410f80010f8e312a018c05909f60204853806901ee109c00080630106092c01e8031067a312c70a81f7002b095400a403d80d20c4c0248c2b183a091c1298c21017e0bfa018c05909f60204853803d00ce01a407b803f00e2035429982570061018e040803d00b2175438e8683009213ec01f8063011603cc1e0840b07ba021c0aa82571959021e38380868117018c02c8069007a072427d8081214e21b4033803f067a312c6568c2f046a0904141904b04220e8c1b38f7080c7016427d8081214e019c03480f700c609040458287010e0cf41b68c4a811701241258154810f016427d808100ce01a407b804900520004294874303de)) (q (ReplayFast.packedGroup 5 0x18a001c025008a0082000c0110012000400180c1007a001c03d880d0032018c29b80e90062159c03a8f1f0d02153a001c0010ac6007400480010006016400c811900ea00fc020800b0046003439f8f8d000e0402006c063005616f402c8019023201f40e88d6b00361b5c06780130081001601e8003008e00f4003800d001e00140818da71b420f3408989110435003e006803d043e0b3c0038fcb189600a2006c029007e00ec00681c10dfe03fc0008009002e030408c8563001e0052006c00d007600140038d9d0206368401b8cc2801f158c020802f005a1854021400d808e003401f80470006003c2398001009200a462c804b04ae007c2b18070803f000c00f9043007230240198dbe8097180c1c98240809303bc023c03f002e045400480cf06e6070402481ef008d01260608cd0801f00fc007404780da375a007c03b0052003c27d81c1015500ee0008003007500de6ce8265056e0a4c21d855e801f002400b800f019e0dcc75b400f806e00fc1a28e13001e00e201bc037001e00f6000803b8ac6007201cc081003900de00b81151d41008e005810d00310036011807f0019008e00183d2801b13e4073803f001a008c880402987a6003c00240218042047a013c067004e13fc01440358a0e33fa019c405009100c61f38048804b1074019402189e600ca00fc01f0111003601f800c8037043436b401381fe04247b480e680131bb42e480130012191c1e94009802615cc2fd80090dda167c7e88559003611d401290ef084a162c7f480b11ee9006e62c80b318f243ba004c0130ae6002400d8c590166083c3768eef0b423e9401b401b802600242fd803f0dda1c9401b40138012000c16981a500261bb42d0859f006e01547d240138012350405083711fd100262fd85730012000c0088fdb22020b2c02d4011810e0082004c1a1010e03ec0198001007e0024027804b0de601442488057042e01ec84580788013002427b85730bf6120c008859f0ab20aac20b81811ade06e42fb40119afe1aa407240099afe011c35480e507a5000e30182d50006002424180531fb5002600182d50012183c1b580b68013000c16a86030022002404f81e90dd20b54301858b057606947df400985aa180c008858b001e0f440358003006a339c13d8009041206fc68d825701ce00e4091854917d50046001834b19ce0b54240848717520acc41d8c9f05aa0d2c001848717521204008800f006a346c12b80e702461aba008cd2b107619f2001c0350022039c0068339001e01241a582d50c0609ac01c81231a2602940018d2707a2111406e83ad087e1d7c12682bc800700d4091803901ce) (ReplayFast.packedGroup 1 0x44003800b0012003c00080050e5a000c013800d092200ac2de81190eda00d2007c03b00b1000e0018000801b00040028063006201ea003c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25156 : (runProg 6 (evenMask 217) (s25156,get4 s25156 0) p25156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25156 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4654 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z6764,Z1819,Z1819⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4863 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R (R (R Z5516 u29 29) u93 93) u115 115),Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z6937,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3517,(R Z7720 u111 111),Z3517,Z3517⟩⟩,⟨⟨Z441,(R (R (R Z5000 u78 78) u100 100) u124 124),Z441,Z441⟩,⟨Z1325,(R Z5630 u124 124),Z1325,Z1325⟩,⟨Z2403,Z7101,Z2403,Z2403⟩,Z3789⟩,⟨⟨Z621,Z5259,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5810 u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7300,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4249⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4749 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R (R Z5406 u114 114) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1911 117),(R (R Z6814 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3353,(R (R Z7553 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4923 u29 29) u78 78) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5536 u29 29) u93 93) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6987,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3574,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5036 u78 78) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R Z5680 u100 100),Z1384,Z1384⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7141 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3864⟩,⟨⟨(R u7 Z707 7),Z5285,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,Z6006,Z1658,Z1658⟩,⟨(R u121 Z2956 121),(R Z7356 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4797 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5435,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z6858,Z1963,Z1963⟩,⟨Z3415,Z7612,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4947 u78 78) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5559 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,(R (R Z7027 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3651,(R (R Z7804 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z529,(R Z5206 u124 124),Z529,Z529⟩,⟨Z1432,(R Z5730 u124 124),Z1432,Z1432⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7192 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z3976 u78 78)⟩,⟨⟨(R Z754 u111 111),Z5319,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,(R (R Z6518 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u57 Z3032 57),Z7405,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4825 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5480,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1995 7),Z6893,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3452,(R (R Z7674 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z387,(R (R (R Z4972 u29 29) u78 78) u93 93),Z387,Z387⟩,⟨Z1235,(R Z5588 u100 100),Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7064 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3722⟩,⟨⟨Z575,(R (R Z5227 u29 29) u93 93),Z575,Z575⟩,⟨(R Z1579 u29 29),(R Z5766 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7262 u111 111),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R (R Z4066 u29 29) u78 78) u93 93)⟩,⟨⟨Z794,Z5342,Z794,Z794⟩,⟨Z1768,Z6726,Z1768,Z1768⟩,⟨(R u126 Z3209 126),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4686 u114 114) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5380 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6779,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3318,(R Z7512 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z270,Z4869,Z270,Z270⟩,⟨Z1119,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1119,Z1119⟩,⟨(R Z2078 u100 100),(R (R Z6942 u44 44) u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3524,(R Z7733 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z453,(R (R Z5010 u78 78) u124 124),Z453,Z453⟩,⟨Z1336,(R (R Z5638 u114 114) u115 115),Z1336,Z1336⟩,⟨Z2409,Z7112,Z2409,Z2409⟩,Z3825⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5263 u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1635,(R Z5821 u124 124),Z1635,Z1635⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7314,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4259 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u114 114),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,(R Z6841 u28 28),Z1925,Z1925⟩,⟨Z3372,(R (R Z7563 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R Z4929 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5542 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,(R Z6995 u28 28),Z2136,Z2136⟩,⟨Z3608,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z5042 u78 78) u114 114) u115 115),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1389,(R Z5692 u100 100),Z1389,Z1389⟩,⟨(R (R Z2501 u108 108) u111 111),Z7151,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3880⟩,⟨⟨(R u7 Z716 7),(R Z5296 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6138,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2963 121),(R (R Z7366 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4375 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5458 u114 114),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1973 u118 118),Z6869,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3427,(R (R Z7623 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z343 7),(R Z4953 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R (R Z5565 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u44 44),(R Z7043 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3661,(R (R Z7823 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z541,Z5211,Z541,Z541⟩,⟨(R u126 Z1539 126),Z5737,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2630,(R (R Z7211 u44 44) u108 108),Z2630,Z2630⟩,(R (R Z3995 u29 29) u93 93)⟩,⟨⟨Z768,(R (R (R Z5328 u29 29) u93 93) u100 100),Z768,Z768⟩,⟨Z1726,(R (R Z6614 u44 44) u108 108),Z1726,Z1726⟩,⟨(R u121 Z3057 121),(R (R Z7419 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4403 u29 29) u93 93) u115 115)⟩⟩,⟨⟨⟨Z163,(R Z4836 u124 124),Z163,Z163⟩,⟨(R Z1070 u93 93),(R Z5492 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4978 u29 29) u78 78) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5599,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7074,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3753⟩,⟨⟨Z583,(R (R Z5234 u29 29) u93 93),Z583,Z583⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨Z2842,Z7273,Z2842,Z2842⟩,(R Z4082 u78 78)⟩,⟨⟨Z804,(R Z5353 u100 100),Z804,Z804⟩,⟨Z1777,(R Z6738 u28 28),Z1777,Z1777⟩,⟨(R (R Z3232 u61 61) u64 64),Z7461,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4512 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4734 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z5389,Z859,Z859⟩,⟨Z1882,Z6787,Z1882,Z1882⟩,⟨Z3325,(R Z7524 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z295 u78 78),Z4882,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1126 u118 118),(R (R (R (R Z5526 u29 29) u93 93) u100 100) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),Z6965,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3548,(R Z7743 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z469,(R (R Z5016 u78 78) u115 115),Z469,Z469⟩,⟨Z1340,(R (R Z5657 u100 100) u114 114),Z1340,Z1340⟩,⟨Z2415,Z7122,Z2415,Z2415⟩,Z3840⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨Z1642,(R Z5837 u124 124),Z1642,Z1642⟩,⟨(R u57 Z2945 57),(R (R Z7328 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4782 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5423 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u54 Z1940 54),(R (R Z6845 u28 28) u111 111),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3378,(R (R Z7584 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),(R Z4936 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5546 u29 29) u93 93) u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7002,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3613,Z7777,Z3613,Z3613⟩⟩,⟨⟨Z503,(R (R Z5194 u29 29) u93 93),Z503,Z503⟩,⟨Z1393,(R (R Z5707 u100 100) u124 124),Z1393,Z1393⟩,⟨(R (R Z2505 u108 108) u111 111),Z7162,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3886⟩,⟨⟨(R u7 Z723 7),(R Z5302 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z3018,Z7377,Z3018,Z3018⟩,(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4814 u29 29) u93 93) u100 100),Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5466,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1977,(R (R (R Z6878 u44 44) u108 108) u111 111),Z1977,Z1977⟩,⟨Z3434,Z7637,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4960 u78 78) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R Z5571 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7049 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3696,(R (R Z7839 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z547,(R Z5216 u114 114),Z547,Z547⟩,⟨Z1553,(R Z5752 u124 124),Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R (R Z7234 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4014⟩,⟨⟨Z774,(R (R Z5332 u29 29) u93 93),Z774,Z774⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R (R Z6690 u44 44) u108 108) u111 111),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7437,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R (R Z4415 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4843 u100 100) u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u54 Z1080 54),(R Z5502 u115 115),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2022 71),Z6920,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3473,(R (R Z7694 u28 28) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z421 65),(R Z4984 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5608,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),(R (R Z7078 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3758⟩,⟨⟨Z593,Z5239,Z593,Z593⟩,⟨(R Z1600 u93 93),(R Z5791 u115 115),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2850 u56 56),(R Z7280 u111 111),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4098 u78 78) u114 114)⟩,⟨⟨(R Z808 u78 78),(R Z5362 u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,⟨(R (R Z3258 u111 111) u125 125),Z7469,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩,(R Z4570 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4743 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z5395 u124 124),Z884,Z884⟩,⟨Z1902,Z6798,Z1902,Z1902⟩,⟨Z3339,(R (R Z7535 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),Z4888,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5532 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z6978 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3566,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z481,(R (R Z5023 u78 78) u114 114),Z481,Z481⟩,⟨(R Z1363 u28 28),(R Z5671 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,(R Z7130 u28 28),Z2463,Z2463⟩,Z3860⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5276,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1653,(R Z5846 u115 115),Z1653,Z1653⟩,⟨(R u121 Z2949 121),Z7347,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4788,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u115 115),(R (R (R Z5429 u29 29) u93 93) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1954,Z6850,Z1954,Z1954⟩,⟨Z3386,Z7599,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z335 7),(R Z4941 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5552 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u108 108),(R (R Z7012 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3618,(R (R (R Z7791 u44 44) u108 108) u111 111),Z3618,Z3618⟩⟩,⟨⟨Z519,Z5198,Z519,Z519⟩,⟨(R u84 Z1425 84),(R Z5719 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7181,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3939⟩,⟨⟨(R u71 Z739 71),(R (R Z5313 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z6426,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3022 57),(R (R Z7388 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4818 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5474,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),Z6888,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3445,Z7654,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4968 u29 29) u78 78) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7059,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3713⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5223 u29 29) u93 93) u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1562,(R Z5759 u124 124),Z1562,Z1562⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7251 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4042 u124 124)⟩,⟨⟨Z780,(R (R (R Z5338 u29 29) u93 93) u124 124),Z780,Z780⟩,⟨(R Z1763 u114 114),Z6716,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z3202 126),(R Z7445 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R Z4420 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4853 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1092 54),(R (R Z5512 u29 29) u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2048,Z6926,Z2048,Z2048⟩,⟨Z3501,(R (R Z7708 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R Z4990 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5612 u115 115),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z7089,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3763⟩,⟨⟨(R Z598 u108 108),(R Z5247 u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1604,(R Z5797 u115 115),Z1604,Z1604⟩,⟨(R u120 Z2859 120),(R (R Z7289 u44 44) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5367 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6757,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R (R Z7483 u44 44) u108 108) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩,(R Z4614 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4666 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z6769 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7505,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z247,(R Z4866 u124 124),Z247,Z247⟩,⟨Z1110,(R (R (R Z5519 u29 29) u93 93) u124 124),Z1110,Z1110⟩,⟨(R u120 Z2070 120),Z6939,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3519,(R (R Z7723 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z446,(R (R Z5001 u78 78) u100 100),Z446,Z446⟩,⟨Z1326,(R Z5632 u114 114),Z1326,Z1326⟩,⟨Z2404,(R (R Z7103 u44 44) u108 108),Z2404,Z2404⟩,Z3818⟩,⟨⟨(R Z625 u29 29),Z5260,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5816 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7301,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4750 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z5407 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1914 117),Z6823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3355,(R Z7554 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4925 u78 78) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5537 u29 29) u93 93) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3575,(R (R Z7760 u28 28) u111 111),Z3575,Z3575⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z5037 u78 78) u115 115),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1385,(R (R Z5685 u100 100) u124 124),Z1385,Z1385⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7146,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3866⟩,⟨⟨(R u7 Z710 7),(R Z5286 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R (R Z6014 u44 44) u108 108),Z1659,Z1659⟩,⟨(R u121 Z2957 121),(R Z7357 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4370 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4798,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),Z5436,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1965,(R (R Z6859 u44 44) u108 108),Z1965,Z1965⟩,⟨Z3422,(R (R Z7614 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4950 u78 78) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5560 u29 29) u93 93) u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2200,(R (R (R Z7031 u44 44) u108 108) u111 111),Z2200,Z2200⟩,⟨Z3654,(R (R Z7808 u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨Z535,Z5207,Z535,Z535⟩,⟨(R u84 Z1434 84),Z5731,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2625,Z7195,Z2625,Z2625⟩,Z3986⟩,⟨⟨Z758,(R Z5321 u114 114),Z758,Z758⟩,⟨Z1714,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1714,Z1714⟩,⟨(R u57 Z3033 57),(R (R Z7407 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4397 u29 29) u93 93) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4826 u100 100),Z141,Z141⟩,⟨(R u117 Z1053 117),(R Z5482 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z6894,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3454,(R Z7675 u111 111),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4973 u29 29) u78 78) u93 93) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5593 u100 100) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7071,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z577,(R (R Z5228 u29 29) u93 93),Z577,Z577⟩,⟨Z1584,Z5767,Z1584,Z1584⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7265,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R (R Z4067 u29 29) u78 78) u93 93)⟩,⟨⟨Z801,Z5344,Z801,Z801⟩,⟨Z1770,(R (R Z6727 u44 44) u108 108),Z1770,Z1770⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7450 u28 28) u111 111),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4688 u114 114) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5381,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6783 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3319,Z7515,Z3319,Z3319⟩⟩,⟨⟨Z289,(R Z4874 u124 124),Z289,Z289⟩,⟨Z1123,(R (R (R Z5523 u29 29) u93 93) u100 100),Z1123,Z1123⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,⟨Z3545,(R Z7735 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z456,(R Z5011 u78 78),Z456,Z456⟩,⟨Z1337,(R (R Z5641 u114 114) u124 124),Z1337,Z1337⟩,⟨Z2411,(R (R Z7114 u44 44) u108 108),Z2411,Z2411⟩,Z3830⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5266 u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1638,(R (R Z5826 u114 114) u124 124),Z1638,Z1638⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7316 u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5420 u29 29) u93 93),Z917,Z917⟩,⟨Z1928,(R Z6842 u28 28),Z1928,Z1928⟩,⟨Z3373,Z7572,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z4930 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5543 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6996 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3610,Z7769,Z3610,Z3610⟩⟩,⟨⟨Z493,(R (R (R Z5045 u78 78) u114 114) u124 124),Z493,Z493⟩,⟨Z1390,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1390,Z1390⟩,⟨(R (R Z2502 u108 108) u111 111),Z7152,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3881⟩,⟨⟨(R u7 Z719 7),Z5297,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R (R Z6154 u44 44) u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7367 u111 111),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4807 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5462 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1974 u118 118),(R (R Z6870 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3428,(R (R (R Z7627 u44 44) u108 108) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R Z4955 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2213 u44 44),Z7045,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3668,(R (R (R Z7827 u44 44) u108 108) u111 111),Z3668,Z3668⟩⟩,⟨⟨Z543,Z5212,Z543,Z543⟩,⟨(R u126 Z1541 126),(R (R Z5741 u114 114) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z7221,Z2632,Z2632⟩,(R (R Z3996 u29 29) u93 93)⟩,⟨⟨Z770,(R (R Z5329 u29 29) u93 93),Z770,Z770⟩,⟨Z1729,(R (R Z6638 u44 44) u108 108),Z1729,Z1729⟩,⟨(R u121 Z3060 121),Z7428,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4404 u29 29) u93 93) u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4837,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z5494 u114 114) u115 115),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6910,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3470,(R Z7691 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z402 1),(R Z4980 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R Z5603 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7075,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3754⟩,⟨⟨Z584,(R Z5235 u100 100),Z584,Z584⟩,⟨Z1589,(R (R Z5777 u114 114) u124 124),Z1589,Z1589⟩,⟨Z2843,(R (R Z7274 u44 44) u108 108),Z2843,Z2843⟩,(R Z4084 u78 78)⟩,⟨⟨(R Z805 u78 78),(R Z5355 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1779,Z6740,Z1779,Z1779⟩,⟨(R (R Z3233 u61 61) u64 64),Z7463,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4532 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4737 u29 29) u78 78) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5390,Z864,Z864⟩,⟨Z1893,Z6788,Z1893,Z1893⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z296,(R Z4883 u114 114),Z296,Z296⟩,⟨(R Z1127 u118 118),(R (R (R (R Z5527 u29 29) u93 93) u100 100) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2097 57),(R (R Z6967 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3550,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z470,(R (R Z5019 u78 78) u124 124),Z470,Z470⟩,⟨Z1341,(R (R Z5661 u100 100) u124 124),Z1341,Z1341⟩,⟨Z2423,(R (R Z7124 u44 44) u108 108),Z2423,Z2423⟩,Z3854⟩,⟨⟨Z657,Z5270,Z657,Z657⟩,⟨Z1644,(R (R Z5838 u114 114) u115 115),Z1644,Z1644⟩,⟨(R u57 Z2946 57),Z7337,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5424 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1943 54),(R Z6847 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R Z4937 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5549 u29 29) u93 93) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z7003,Z2171,Z2171⟩,⟨Z3614,(R (R Z7778 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z514,Z5195,Z514,Z514⟩,⟨Z1421,(R Z5711 u114 114),Z1421,Z1421⟩,⟨(R Z2506 u108 108),(R (R Z7163 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3895⟩,⟨⟨(R u7 Z725 7),(R (R Z5305 u115 115) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R (R Z6334 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3019 57),Z7378,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4381 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4815 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5467 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1981 7),(R (R Z6880 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3437,(R (R Z7639 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z364 71),(R Z4965 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7052,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3707,(R (R (R Z7843 u44 44) u108 108) u111 111),Z3707,Z3707⟩⟩,⟨⟨Z548,(R Z5220 u124 124),Z548,Z548⟩,⟨Z1558,Z5753,Z1558,Z1558⟩,⟨(R Z2637 u52 52),Z7241,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4022⟩,⟨⟨Z776,(R (R Z5333 u29 29) u93 93),Z776,Z776⟩,⟨(R Z1760 u100 100),(R (R Z6698 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7438,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4416 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4847 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1082,Z1082⟩,⟨Z2030,(R Z6922 u28 28),Z2030,Z2030⟩,⟨Z3491,Z7699,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4985 u78 78) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5609,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2380 126),Z7081,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3759⟩,⟨⟨(R Z594 u108 108),(R Z5241 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1601 u93 93),(R Z5794 u124 124),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7282,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R (R Z4100 u78 78) u114 114)⟩,⟨⟨Z809,Z5363,Z809,Z809⟩,⟨Z1791,(R (R Z6744 u44 44) u108 108),Z1791,Z1791⟩,⟨(R Z3259 u125 125),(R (R Z7470 u44 44) u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4744 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5396,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),Z6800,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3341,(R (R Z7542 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z318 71),(R Z4893 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5533 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6982 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3569,(R (R Z7751 u28 28) u111 111),Z3569,Z3569⟩⟩,⟨⟨Z482,(R (R Z5027 u78 78) u124 124),Z482,Z482⟩,⟨(R Z1364 u28 28),(R Z5672 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7131 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3861⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5277,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1654,(R Z5852 u124 124),Z1654,Z1654⟩,⟨(R u121 Z2951 121),(R (R Z7349 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4791,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R Z5430 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,Z6851,Z1957,Z1957⟩,⟨Z3388,(R (R Z7601 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R Z4942 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5553 u29 29) u93 93) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u108 108),Z7016,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3619,(R (R Z7793 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z522,Z5200,Z522,Z522⟩,⟨Z1426,(R Z5723 u124 124),Z1426,Z1426⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7182,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3947⟩,⟨⟨(R u71 Z742 71),(R Z5315 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z6434 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3029 57),(R (R (R Z7392 u44 44) u108 108) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4819 u29 29) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5475 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3446,(R (R Z7656 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4969 u29 29) u78 78) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5580 u29 29) u93 93) u115 115),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2241 u111 111),Z7061,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3715⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5224 u29 29) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1563,Z5760,Z1563,Z1563⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4058 u78 78)⟩,⟨⟨Z783,(R (R Z5339 u29 29) u93 93),Z783,Z783⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6721 u28 28),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z3203 126),(R Z7446 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4858,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1095 54),(R (R Z5513 u29 29) u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2053 u56 56),Z6927,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3503,Z7712,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4991 u78 78) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5616,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7096,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3764⟩,⟨⟨Z599,(R (R Z5252 u100 100) u114 114),Z599,Z599⟩,⟨(R Z1605 u93 93),(R Z5800 u124 124),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u120 Z2860 120),Z7294,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4212⟩,⟨⟨(R u1 Z817 1),(R Z5371 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6758,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7494,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4649 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5376 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6773,Z1825,Z1825⟩,⟨(R u126 Z3306 126),Z7506,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z268,Z4867,Z268,Z268⟩,⟨Z1113,(R (R Z5520 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u120 Z2072 120),Z6940,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3521,(R (R (R Z7727 u44 44) u108 108) u111 111),Z3521,Z3521⟩⟩,⟨⟨Z450,(R Z5004 u78 78),Z450,Z450⟩,⟨Z1328,(R Z5636 u124 124),Z1328,Z1328⟩,⟨Z2406,Z7106,Z2406,Z2406⟩,Z3823⟩,⟨⟨Z638,Z5261,Z638,Z638⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5817 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7302,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4768,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z5411 u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1919,(R (R Z6835 u44 44) u108 108),Z1919,Z1919⟩,⟨Z3357,(R (R Z7557 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R Z4926 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5540 u29 29) u93 93) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3579,(R Z7762 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z490,(R (R Z5040 u78 78) u124 124),Z490,Z490⟩,⟨Z1387,(R Z5686 u100 100),Z1387,Z1387⟩,⟨Z2495,Z7147,Z2495,Z2495⟩,Z3868⟩,⟨⟨(R u7 Z713 7),(R Z5290 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2961 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4799 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5437 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1968,Z6863,Z1968,Z1968⟩,⟨Z3424,Z7617,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z341 7),(R Z4951 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5561 u29 29) u93 93) u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,(R (R Z7033 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3656,(R (R (R Z7812 u44 44) u108 108) u111 111),Z3656,Z3656⟩⟩,⟨⟨Z538,(R (R Z5208 u29 29) u93 93),Z538,Z538⟩,⟨(R u84 Z1437 84),(R Z5732 u114 114),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2626,(R (R Z7198 u44 44) u108 108),Z2626,Z2626⟩,Z3988⟩,⟨⟨Z761,Z5326,Z761,Z761⟩,⟨Z1723,(R (R Z6586 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u57 Z3034 57),Z7416,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4399 u29 29) u93 93) u114 114)⟩⟩,⟨⟨⟨Z156,Z4829,Z156,Z156⟩,⟨(R u117 Z1056 117),(R Z5486 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),Z6895,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3456,Z7677,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4974 u29 29) u78 78) u93 93) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z5596 u100 100) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3735⟩,⟨⟨Z578,(R (R (R Z5229 u29 29) u93 93) u114 114),Z578,Z578⟩,⟨Z1585,(R Z5768 u114 114),Z1585,Z1585⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7267,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R (R Z4068 u29 29) u78 78) u93 93)⟩,⟨⟨Z802,(R Z5346 u114 114),Z802,Z802⟩,⟨Z1771,Z6732,Z1771,Z1771⟩,⟨Z3211,(R Z7452 u28 28),Z3211,Z3211⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4702 u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5382,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6785,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3321,Z7516,Z3321,Z3321⟩⟩,⟨⟨Z292,Z4875,Z292,Z292⟩,⟨(R Z1124 u118 118),(R (R (R Z5524 u29 29) u93 93) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3546,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z459,(R Z5013 u78 78),Z459,Z459⟩,⟨Z1338,(R Z5653 u100 100),Z1338,Z1338⟩,⟨Z2412,Z7120,Z2412,Z2412⟩,Z3833⟩,⟨⟨(R Z651 u93 93),Z5267,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1639,(R Z5827 u114 114),Z1639,Z1639⟩,⟨(R u57 Z2940 57),Z7325,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R (R Z5421 u29 29) u93 93),Z928,Z928⟩,⟨Z1931,(R Z6843 u28 28),Z1931,Z1931⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4931 u78 78) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5544 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3611,Z7771,Z3611,Z3611⟩⟩,⟨⟨Z496,(R (R Z5046 u78 78) u114 114),Z496,Z496⟩,⟨Z1391,(R (R Z5697 u100 100) u114 114),Z1391,Z1391⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7154 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3883⟩,⟨⟨(R u7 Z720 7),(R (R Z5298 u114 114) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7370,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4377 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4812,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z5463,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1975 u118 118),(R Z6871 u111 111),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3430,(R (R Z7629 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R Z4957 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z5567 u29 29) u93 93) u115 115),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2230,Z7046,Z2230,Z2230⟩,⟨Z3670,(R (R Z7829 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨Z545,Z5214,Z545,Z545⟩,⟨(R u126 Z1544 126),(R Z5742 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2633,(R (R Z7223 u44 44) u108 108),Z2633,Z2633⟩,Z4010⟩,⟨⟨Z771,(R (R Z5330 u29 29) u93 93),Z771,Z771⟩,⟨Z1743,(R (R Z6658 u44 44) u108 108),Z1743,Z1743⟩,⟨(R (R Z3069 u115 115) u124 124),(R Z7434 u28 28),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩,(R (R (R Z4413 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4838 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R (R Z5497 u114 114) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6911,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3471,(R Z7692 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R Z4982 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5606 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u125 125),Z7076,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3756⟩,⟨⟨Z586,Z5236,Z586,Z586⟩,⟨Z1597,(R Z5778 u114 114),Z1597,Z1597⟩,⟨(R (R Z2848 u53 53) u56 56),Z7278,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4086 u78 78)⟩,⟨⟨(R Z806 u78 78),(R Z5356 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1782,Z6741,Z1782,Z1782⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7464 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4739 u78 78) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5391 u114 114),Z873,Z873⟩,⟨(R Z1894 u53 53),(R (R Z6789 u44 44) u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3333,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z297 u78 78),(R Z4884 u115 115),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1128 u118 118),(R (R (R (R Z5530 u29 29) u93 93) u100 100) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2112 121),(R Z6972 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3563,(R (R Z7745 u28 28) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z476,(R Z5020 u78 78),Z476,Z476⟩,⟨Z1358,(R Z5662 u100 100),Z1358,Z1358⟩,⟨Z2426,Z7127,Z2426,Z2426⟩,Z3858⟩,⟨⟨Z663,(R Z5271 u114 114),Z663,Z663⟩,⟨Z1649,(R (R Z5841 u114 114) u124 124),Z1649,Z1649⟩,⟨(R u57 Z2947 57),(R (R Z7339 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4785 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5425 u29 29) u93 93) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z6848,Z1951,Z1951⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4938 u29 29) u78 78) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5550 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R (R Z7005 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3615,(R (R Z7783 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z515,(R Z5196 u100 100),Z515,Z515⟩,⟨(R u84 Z1422 84),(R Z5715 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R (R (R Z7167 u44 44) u108 108) u111 111),Z2507,Z2507⟩,Z3915⟩,⟨⟨(R u71 Z733 71),(R Z5306 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R (R Z6386 u44 44) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3020 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4816 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5471 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1984 7),Z6884,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3441,(R Z7646 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4966 u29 29) u78 78) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1223 120),(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7057,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3708⟩,⟨⟨Z551,Z5221,Z551,Z551⟩,⟨Z1559,Z5754,Z1559,Z1559⟩,⟨(R u117 Z2757 117),Z7242,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4026 u114 114)⟩,⟨⟨Z777,(R (R (R Z5334 u29 29) u93 93) u114 114),Z777,Z777⟩,⟨(R (R Z1761 u100 100) u114 114),Z6713,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7440 u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4417 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4849,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5510 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2035,Z6923,Z2035,Z2035⟩,⟨Z3498,(R (R Z7701 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4986 u78 78) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5610,Z1288,Z1288⟩,⟨(R u126 Z2382 126),(R Z7085 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3760⟩,⟨⟨(R Z596 u108 108),(R Z5245 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1602 u93 93),Z5795,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7283 u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R Z810 u78 78),Z5365,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1802,(R Z6754 u28 28),Z1802,Z1802⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7475 u44 44) u108 108),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4745 u78 78) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R Z5397 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1905 117),(R (R Z6802 u44 44) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3351,(R (R Z7548 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4921 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5534 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6985,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3570,(R Z7753 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z486,(R (R Z5030 u78 78) u114 114),Z486,Z486⟩,⟨(R Z1366 u28 28),(R Z5673 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7132 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3862⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5279 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1656,(R (R Z5862 u114 114) u124 124),Z1656,Z1656⟩,⟨(R u121 Z2952 121),(R Z7353 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4793 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),Z5433,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1959,(R (R Z6852 u44 44) u108 108),Z1959,Z1959⟩,⟨Z3390,Z7605,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R Z4944 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5557 u29 29) u93 93) u124 124),Z1182,Z1182⟩,⟨Z2187,(R (R Z7018 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3620,(R (R Z7799 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z525,Z5201,Z525,Z525⟩,⟨(R u84 Z1428 84),Z5724,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u54 Z2567 54),(R (R Z7184 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z745 71),Z5316,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6470,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3030 57),(R Z7401 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4393 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4820 u29 29) u93 93) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5476 u115 115),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),(R Z6891 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3447,Z7667,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4970 u29 29) u78 78) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5586 u29 29) u93 93) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2295,Z7062,Z2295,Z2295⟩,Z3716⟩,⟨⟨Z573,(R (R Z5225 u29 29) u93 93),Z573,Z573⟩,⟨(R Z1577 u29 29),Z5761,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7254 u28 28) u111 111),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4060 u78 78)⟩,⟨⟨Z790,(R Z5340 u100 100),Z790,Z790⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨(R u126 Z3205 126),(R Z7447 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5514 u29 29) u93 93),Z1103,Z1103⟩,⟨(R Z2054 u56 56),(R (R Z6928 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3505,(R (R Z7714 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z436,(R (R Z4992 u78 78) u100 100),Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5617,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2396 u78 78),Z7099,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3776⟩,⟨⟨Z603,(R Z5257 u100 100),Z603,Z603⟩,⟨Z1606,(R (R Z5805 u114 114) u124 124),Z1606,Z1606⟩,⟨(R u117 Z2865 117),(R Z7297 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4232 u114 114)⟩,⟨⟨(R u1 Z823 1),Z5372,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6759,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z3293 126),Z7495,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4650 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4676 u114 114) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5377 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R (R Z6775 u44 44) u108 108),Z1831,Z1831⟩,⟨Z3317,(R (R Z7508 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z269,Z4868,Z269,Z269⟩,⟨Z1116,(R (R (R Z5521 u29 29) u93 93) u100 100),Z1116,Z1116⟩,⟨(R u120 Z2076 120),Z6941,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3522,(R (R Z7729 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z452,(R (R Z5006 u78 78) u114 114),Z452,Z452⟩,⟨Z1331,Z5637,Z1331,Z1331⟩,⟨Z2407,Z7110,Z2407,Z2407⟩,Z3824⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5262 u114 114),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1633,(R Z5818 u115 115),Z1633,Z1633⟩,⟨(R u120 (R u116 Z2922 116) 120),(R (R Z7303 u44 44) u108 108),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4258 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4770 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R (R Z5418 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z6840 u28 28),Z1924,Z1924⟩,⟨Z3359,(R (R (R Z7561 u44 44) u108 108) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z325 71),(R Z4927 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R (R Z5541 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z6994 u28 28),Z2131,Z2131⟩,⟨Z3606,(R (R (R (R Z7763 u28 28) u44 44) u108 108) u111 111),Z3606,Z3606⟩⟩,⟨⟨(R Z491 u78 78),(R Z5041 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1388,(R (R Z5691 u100 100) u124 124),Z1388,Z1388⟩,⟨Z2500,(R (R Z7148 u44 44) u108 108),Z2500,Z2500⟩,Z3875⟩,⟨⟨(R u7 Z714 7),(R Z5292 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R (R Z6086 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2962 121),Z7364,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5456,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1971 u118 118),(R (R Z6865 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3425,(R (R Z7619 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4952 u29 29) u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5564 u29 29) u93 93) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2210 u44 44),Z7040,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3658,(R (R Z7814 u44 44) u108 108),Z3658,Z3658⟩⟩,⟨⟨Z540,Z5209,Z540,Z540⟩,⟨(R Z1443 u124 124),(R Z5736 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2629,Z7208,Z2629,Z2629⟩,(R (R Z3993 u29 29) u93 93)⟩,⟨⟨Z762,(R (R Z5327 u29 29) u93 93),Z762,Z762⟩,⟨Z1724,Z6602,Z1724,Z1724⟩,⟨(R u121 Z3056 121),Z7417,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R (R Z4400 u29 29) u93 93) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4832 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1062 117),(R Z5488 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R (R Z6897 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3458,(R (R (R Z7682 u44 44) u108 108) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4977 u29 29) u78 78) u93 93) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R Z5597 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7073,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3737⟩,⟨⟨Z580,(R (R (R Z5233 u29 29) u93 93) u124 124),Z580,Z580⟩,⟨Z1586,(R Z5772 u124 124),Z1586,Z1586⟩,⟨Z2825,(R (R Z7268 u44 44) u108 108),Z2825,Z2825⟩,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨Z803,(R Z5352 u100 100),Z803,Z803⟩,⟨Z1773,Z6733,Z1773,Z1773⟩,⟨Z3231,(R (R Z7457 u44 44) u108 108),Z3231,Z3231⟩,(R Z4509 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4730 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5384 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6786,Z1871,Z1871⟩,⟨Z3323,(R (R Z7518 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z294 u78 78),Z4876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1125 u118 118),(R (R (R Z5525 u29 29) u93 93) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),Z6964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3547,(R Z7741 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z462,(R (R Z5015 u78 78) u114 114),Z462,Z462⟩,⟨Z1339,(R Z5656 u100 100),Z1339,Z1339⟩,⟨Z2413,Z7121,Z2413,Z2413⟩,Z3835⟩,⟨⟨Z653,Z5268,Z653,Z653⟩,⟨Z1640,(R Z5831 u115 115),Z1640,Z1640⟩,⟨(R u57 Z2941 57),Z7326,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4778 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5422 u29 29) u93 93),Z935,Z935⟩,⟨Z1937,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1937,Z1937⟩,⟨Z3376,Z7582,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4935 u78 78) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5545 u29 29) u93 93) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6998 u28 28) u111 111),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3612,(R (R Z7772 u44 44) u108 108),Z3612,Z3612⟩⟩,⟨⟨Z499,Z5193,Z499,Z499⟩,⟨Z1392,(R (R Z5701 u100 100) u115 115),Z1392,Z1392⟩,⟨(R Z2504 u111 111),(R (R Z7159 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3885⟩,⟨⟨(R u7 Z722 7),(R (R Z5301 u114 114) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z6218 u44 44) u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7373 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4379 u29 29) u93 93)⟩⟩,⟨⟨⟨Z87,(R (R Z4813 u29 29) u93 93),Z87,Z87⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5465,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1976 u118 118),(R (R Z6874 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3433,(R Z7633 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z362 71),(R Z4958 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5570 u29 29) u93 93) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2235,Z7047,Z2235,Z2235⟩,⟨Z3689,(R (R (R Z7837 u44 44) u108 108) u111 111),Z3689,Z3689⟩⟩,⟨⟨Z546,Z5215,Z546,Z546⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5746 u115 115),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2634 u52 52),Z7232,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4012⟩,⟨⟨Z772,(R (R Z5331 u29 29) u93 93),Z772,Z772⟩,⟨Z1756,(R (R Z6674 u44 44) u108 108),Z1756,Z1756⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7435,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R (R (R Z4414 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4839 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1079,(R Z5498 u114 114),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z6913 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3472,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R Z4983 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5607,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7077,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3757⟩,⟨⟨Z589,Z5237,Z589,Z589⟩,⟨Z1598,(R Z5790 u114 114),Z1598,Z1598⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z7279 u44 44) u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,(R Z4092 u78 78)⟩,⟨⟨(R Z807 u78 78),(R (R Z5357 u100 100) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1787,Z6742,Z1787,Z1787⟩,⟨Z3255,Z7468,Z3255,Z3255⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4742 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5392 u115 115),Z882,Z882⟩,⟨(R u117 Z1900 117),(R Z6796 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3337,Z7532,Z3337,Z3337⟩⟩,⟨⟨(R Z298 u78 78),(R Z4887 u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1129,(R (R (R Z5531 u29 29) u93 93) u100 100),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3564,(R Z7749 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z480,(R Z5021 u78 78),Z480,Z480⟩,⟨(R Z1362 u28 28),(R (R Z5670 u100 100) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,(R Z7128 u28 28),Z2454,Z2454⟩,Z3859⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5275 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1651,(R Z5842 u114 114),Z1651,Z1651⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7346,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4787 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5426 u29 29) u93 93) u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1952,Z6849,Z1952,Z1952⟩,⟨Z3385,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z334,(R (R Z4940 u78 78) u100 100),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5551 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u108 108),Z7009,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3616,(R (R Z7787 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z518,Z5197,Z518,Z518⟩,⟨Z1423,Z5717,Z1423,Z1423⟩,⟨(R u57 Z2509 57),Z7179,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3931⟩,⟨⟨(R u71 Z736 71),(R Z5312 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3021 57),(R (R Z7384 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4387 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4817 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5472,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1986 7),Z6886,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3443,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4967 u29 29) u78 78) u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5576 u29 29) u93 93) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2239 u108 108),(R Z7058 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3710⟩,⟨⟨Z557,(R (R Z5222 u29 29) u93 93),Z557,Z557⟩,⟨Z1560,(R Z5755 u114 114),Z1560,Z1560⟩,⟨(R u117 Z2761 117),(R (R Z7244 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4030 u115 115)⟩,⟨⟨Z779,(R (R (R Z5335 u29 29) u93 93) u115 115),Z779,Z779⟩,⟨(R (R Z1762 u100 100) u114 114),Z6715,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z3200 126),(R Z7444 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4851,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z5511 u29 29) u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2041,Z6925,Z2041,Z2041⟩,⟨Z3500,Z7705,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4989 u78 78) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5611 u114 114),Z1296,Z1296⟩,⟨(R u126 Z2386 126),Z7088,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3762⟩,⟨⟨(R Z597 u108 108),Z5246,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1603 u93 93),(R Z5796 u114 114),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R (R Z7287 u44 44) u108 108) u111 111),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z811,Z5366,Z811,Z811⟩,⟨(R Z1813 u100 100),Z6756,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7479 u44 44) u108 108),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩,(R Z4602 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4746 u78 78) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R (R Z5403 u114 114) u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1909 117),Z6812,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R Z4922 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5535 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6986,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3572,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z5034 u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1373,(R Z5679 u100 100),Z1373,Z1373⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3863⟩,⟨⟨Z705,Z5284,Z705,Z705⟩,⟨Z1657,(R (R Z5868 u115 115) u124 124),Z1657,Z1657⟩,⟨(R u121 Z2955 121),(R Z7355 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4794 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5434,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1961,Z6857,Z1961,Z1961⟩,⟨Z3413,(R (R Z7608 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4946 u78 78) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R (R Z5558 u29 29) u93 93),Z1196,Z1196⟩,⟨(R Z2188 u108 108),(R (R Z7023 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3644,Z7802,Z3644,Z3644⟩⟩,⟨⟨Z526,(R Z5202 u114 114),Z526,Z526⟩,⟨(R u84 Z1431 84),(R Z5726 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u54 Z2579 54),(R Z7185 u111 111),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z3974 u78 78)⟩,⟨⟨(R u71 Z748 71),Z5317,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6506,Z1706,Z1706⟩,⟨(R u57 Z3031 57),Z7404,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4395 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4824 u29 29) u93 93) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z5479 u124 124),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u7 Z1993 7),Z6892,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3449,Z7673,Z3449,Z3449⟩⟩,⟨⟨Z386,(R (R (R Z4971 u29 29) u78 78) u93 93),Z386,Z386⟩,⟨(R u120 Z1228 120),(R Z5587 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,Z7063,Z2310,Z2310⟩,Z3719⟩,⟨⟨Z574,(R (R Z5226 u29 29) u93 93),Z574,Z574⟩,⟨Z1578,(R Z5762 u114 114),Z1578,Z1578⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7261 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4062 u78 78)⟩,⟨⟨Z791,Z5341,Z791,Z791⟩,⟨Z1767,Z6725,Z1767,Z1767⟩,⟨(R u126 Z3206 126),(R Z7448 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4862 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R (R Z5515 u29 29) u93 93) u114 114),Z1104,Z1104⟩,⟨(R u120 Z2059 120),(R Z6936 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3506,(R (R Z7719 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z440,(R (R Z4995 u78 78) u100 100),Z440,Z440⟩,⟨Z1322,(R Z5619 u114 114),Z1322,Z1322⟩,⟨Z2402,Z7100,Z2402,Z2402⟩,Z3784⟩,⟨⟨(R Z620 u29 29),Z5258,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,(R Z5806 u114 114),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7298,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u1 Z825 1),Z5373,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u115 115),(R (R Z6760 u44 44) u108 108),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z3294 126),(R (R Z7497 u44 44) u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4652 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25156 ok25156)
