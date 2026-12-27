import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s19837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026926274868150296) (lf 90117) (lf 90117)) (node (lf 11745468587) (lf 1035953265466703968) (lf 11745468587) (lf 11745468587)) (lf 14698569923) (lf 3522845)) (node (node (lf 1155085) (lf 7822284272944942678060) (lf 1155085) (lf 1155085)) (node (lf 169328347856916) (lf 6272640659568023879692) (lf 169328347856916) (lf 169328347856916)) (lf 23623114846) (lf 3391851)) (node (node (lf 117110136348821) (lf 8634058110177997701172) (lf 117110136348821) (lf 117110136348821)) (node (lf 175926223028272) (lf 108862389420102) (lf 175926223028272) (lf 175926223028272)) (lf 876589) (lf 810742500255236140)) (node (node (lf 106113677893777) (lf 1026937269984591948) (lf 106113677893777) (lf 106113677893777)) (lf 57729259970569) (lf 25233924214) (lf 128649974611979))) (node (node (node (lf 1204359) (lf 125351037239320) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 720657313366704136) (lf 97318390292621) (lf 97318390292621)) (lf 12618104422856248672278) (lf 3391797)) (node (node (lf 1433745) (lf 1035922479140929580) (lf 1433745) (lf 1433745)) (node (lf 135252682408086) (lf 738678309751390228) (lf 135252682408086) (lf 135252682408086)) (lf 57731139018789) (lf 3408249)) (node (node (lf 1269787) (lf 1026926274868248640) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 936856481612562500) (lf 13624713411) (lf 13624713411)) (lf 16040911055) (lf 1116987273641295883)) (node (node (lf 11476983971) (lf 125351037239372) (lf 11476983971) (lf 11476983971)) (lf 129207314768067) (lf 1153061708850118878) (lf 119855827910746))) (node (node (node (lf 13221568645) (lf 8633941003393546321948) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 101164197412872) (lf 7449468971) (lf 7449468971)) (lf 121510733439179) (lf 3260743)) (node (node (lf 3288473609) (lf 9150566939844758159404) (lf 3288473609) (lf 3288473609)) (node (lf 12752076954) (lf 891800697216483350) (lf 12752076954) (lf 12752076954)) (lf 127008828350631) (lf 9060483083)) (node (node (lf 1279038238836817932) (lf 8412697187890150195264) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 125907571875973) (lf 974947) (lf 1053941277911760948)) (node (node (lf 15369281669) (lf 9371927890719907987540) (lf 15369281669) (lf 15369281669)) (lf 6376005711) (lf 3383707) (lf 139647037456480))) (node (node (node (lf 1122313) (lf 1026906483659112476) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430800) (lf 7231790286609372577804) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 53332690034767) (lf 3359067)) (node (node (lf 14161191059) (lf 8633941016587685855284) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 101166479573034) (lf 1581247) (lf 1581247)) (lf 1925227) (lf 864776894657298443)) (node (node (lf 2080595991) (lf 1053952271081635912) (lf 2080595991) (lf 2080595991)) (lf 127007486189767) (lf 2023543) (lf 1116998269764829248)) (node (node (lf 11208532105) (lf 1117018059967332438) (lf 11208532105) (lf 11208532105)) (lf 16040714439) (lf 3162391) (lf 1144042956669141003)))) (node (node (node (node (lf 155659) (lf 6443073560) (lf 155659) (lf 155659)) (node (lf 15772016811) (lf 1144040757645852768) (lf 15772016811) (lf 15772016811)) (lf 186922681647172) (lf 3227943)) (node (node (lf 95118293082253) (lf 8486367059599694495788) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098981675520925844) (lf 8781397853597086302220) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 7181492323) (lf 3539307)) (node (node (lf 7822230220957683957892) (lf 1116991671688233012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691389089) (lf 909820590197129258) (lf 106115691389089) (lf 106115691389089)) (lf 1639368545190641708) (lf 94563100622855)) (node (node (lf 864779649745649808) (lf 1144030862041055308) (lf 864779649745649808) (lf 864779649745649808)) (lf 14027399367) (lf 2105533) (lf 116557293027412))) (node (node (node (lf 1597579) (lf 1144040757645852696) (lf 1597579) (lf 1597579)) (node (lf 846773498580123812) (lf 7305586267904576503816) (lf 846773498580123812) (lf 846773498580123812)) (lf 16644735176) (lf 3277119)) (node (node (lf 1695883) (lf 8043735273822407524396) (lf 1695883) (lf 1695883)) (node (lf 1515701) (lf 101165808386068) (lf 1515701) (lf 1515701)) (lf 134155788370116) (lf 3539321)) (node (node (lf 10671595675) (lf 1144019866924712000) (lf 10671595675) (lf 10671595675)) (node (lf 14161600707) (lf 1071971067906293840) (lf 14161600707) (lf 14161600707)) (lf 140203773485287) (lf 98961147199499)) (node (node (lf 55528894275589) (lf 139646433230924) (lf 55528894275589) (lf 55528894275589)) (lf 1053962173196812426) (lf 17249067257) (lf 1117012563415990362))) (node (node (node (lf 11074183301) (lf 981870486714155036) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 7674737322161552801800) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 3260747)) (node (node (lf 11879456909) (lf 1116987273641721900) (lf 11879456909) (lf 11879456909)) (node (lf 1548445) (lf 891813891356016662) (lf 1548445) (lf 1548445)) (lf 1108016365720846534) (lf 116557561364504)) (node (node (lf 86322065875085) (lf 9371927879724791709760) (lf 86322065875085) (lf 86322065875085)) (lf 1026930679425286276) (lf 811059) (lf 900825487650652224)) (node (node (lf 8412526040113556504708) (lf 1144030862041153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7449731147) (lf 3293449) (lf 1117018061242564708))) (node (node (node (lf 9740205143287027277830) (lf 9371972895929856196636) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12953460909) (lf 8191020978444014092300) (lf 12953460909) (lf 12953460909)) (lf 69825498701855) (lf 3318163)) (node (node (lf 945840594210685075) (lf 981883680853688372) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575583) (lf 891809493980594224) (lf 12953575583) (lf 12953575583)) (lf 13355938164155175485482) (lf 85770967367708)) (node (node (lf 6375596055) (lf 1026930672914841672) (lf 6375596055) (lf 6375596055)) (lf 1035937878814244998) (lf 8523800679) (lf 109960491614280)) (node (node (lf 12416589989) (lf 1144042956669141078) (lf 12416589989) (lf 12416589989)) (lf 12396576851988690042896) (lf 3326231) (lf 94564442800152)))) (node (node (node (node (lf 548899) (lf 136347495530520) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 9150639028225121796196) (lf 26941055131685) (lf 26941055131685)) (lf 14295916741) (lf 3195179)) (node (node (lf 774704907278172292) (lf 8043681230626878980140) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819308695) (lf 909828289194442764) (lf 12819308695) (lf 12819308695)) (lf 15369789603) (lf 3260783)) (node (node (lf 84023517438318590189256710) (lf 8634112153373526245428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197695649) (lf 107764488405060) (lf 141300197695649) (lf 141300197695649)) (lf 13503584176538449985582) (lf 954857684640038923)) (node (node (lf 2617548835) (lf 128649974693964) (lf 2617548835) (lf 2617548835)) (lf 13490495625) (lf 69826438225983) (lf 1053958870366240852))) (node (node (node (lf 7158066364012550996100) (lf 8043555121041219354652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580074636) (lf 882793497022201864) (lf 846773498580074636) (lf 846773498580074636)) (lf 16644735176) (lf 3408193)) (node (node (lf 1433759) (lf 9150539918246993887276) (lf 1433759) (lf 1433759)) (node (lf 2039993) (lf 999900282278887444) (lf 2039993) (lf 2039993)) (lf 1892455) (lf 3359103)) (node (node (lf 10671579283) (lf 8634031095177303195712) (lf 10671579283) (lf 10671579283)) (lf 1613893) (lf 17248936113) (lf 981883683873701940)) (node (node (lf 15369281699) (lf 1144039658134208588) (lf 15369281699) (lf 15369281699)) (lf 44535388921869) (lf 17249018049) (lf 125351037239303))) (node (node (node (lf 73735) (lf 1116978477548535836) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 5682263784414951669772) (lf 11745452199) (lf 11745452199)) (lf 990912328639266970) (lf 3244369)) (node (node (lf 11879587985) (lf 9371972904725949218860) (lf 11879587985) (lf 11879587985)) (node (lf 12685058221) (lf 936831192845123606) (lf 12685058221) (lf 12685058221)) (lf 1108016365720617126) (lf 125353654517784)) (node (node (lf 121506840682637) (lf 8634103152771341254720) (lf 121506840682637) (lf 121506840682637)) (lf 56630687899719) (lf 2023651) (lf 105562176667712)) (node (node (lf 1324114368627269638) (lf 9371981933915436531796) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 14027448523) (lf 3244301) (lf 1053968763756265483))) (node (node (node (lf 106507) (lf 9371999917527620468764) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 6125012663782550487052) (lf 11879686289) (lf 11879686289)) (lf 140202699612319) (lf 3490145)) (node (node (lf 46731190542357) (lf 1053941275965358132) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564847) (lf 122058140024926) (lf 1564847) (lf 1564847)) (lf 129207851638955) (lf 1035913683047514123)) (node (node (lf 12819112095) (lf 1144024264971305032) (lf 12819112095) (lf 12819112095)) (lf 44535120453701) (lf 16712130791) (lf 116553870311435)) (node (node (lf 101166882275492) (lf 1144034160576036954) (lf 101166882275492) (lf 101166882275492)) (lf 114912791167120) (lf 3244315) (lf 98961147199512)))) (node (node (node (node (lf 1204357) (lf 125351037157400) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 9372063008604333998182) (lf 3288703013) (lf 3288703013)) (lf 9003002017000365523092) (lf 3211569)) (node (node (lf 81605370723245044590002182) (lf 94563771973676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819161239) (lf 8781541968785162420236) (lf 12819161239) (lf 12819161239)) (lf 15772442819) (lf 3482023)) (node (node (lf 13745439023113) (lf 954868679756578880) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 7674737351848366751806) (lf 1597507) (lf 1597507)) (lf 17114718443) (lf 1026915282369413164)) (node (node (lf 6644097059) (lf 1026940568519524428) (lf 6644097059) (lf 6644097059)) (lf 58829979623499) (lf 141304358953199) (lf 136348502523990))) (node (node (node (lf 4630585349) (lf 8633886960198017777692) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 87970057879560) (lf 4228259887) (lf 4228259887)) (lf 1558297154224275482) (lf 3547567)) (node (node (lf 1187857) (lf 1144008871808516140) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 747685509140365334) (lf 12819194011) (lf 12819194011)) (lf 56631493189671) (lf 3473791)) (node (node (lf 15944730714125) (lf 1026926274868330560) (lf 15944730714125) (lf 15944730714125)) (lf 117111478853827) (lf 17181819056) (lf 1026919677798285323)) (node (node (lf 11611185285) (lf 1117021358502264908) (lf 11611185285) (lf 11611185285)) (lf 12248998395249496195084) (lf 3252619) (lf 126450683084811))) (node (node (node (lf 1122439) (lf 981870486714236956) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 6272559594774731063308) (lf 16040452263) (lf 16040452263)) (lf 14832803997) (lf 3490133)) (node (node (lf 1204243) (lf 9372062976718496792620) (lf 1204243) (lf 1204243)) (node (lf 69823350956079) (lf 909828290133966874) (lf 69823350956079) (lf 69823350956079)) (lf 66527500738633) (lf 136348502523928)) (node (node (lf 8117414157133615939724) (lf 954873077803089992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 98531217785703672605851654) (lf 2040053) (lf 1026926277217255488)) (node (node (lf 15503515811) (lf 1053962166686400598) (lf 15503515811) (lf 15503515811)) (lf 13893198023) (lf 3244303) (lf 1144040758518464614))) (node (node (node (lf 1155211) (lf 810742497369554988) (lf 1155211) (lf 1155211)) (node (lf 3557187619) (lf 765699906978791436) (lf 3557187619) (lf 3557187619)) (lf 1144036915530023070) (lf 3178857)) (node (node (lf 99516339626131) (lf 1026919677798563892) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325151) (lf 999906880153960516) (lf 17114325151) (lf 17114325151)) (lf 129207784521898) (lf 1053928084040663068)) (node (node (lf 14966579355) (lf 9150639012831959007304) (lf 14966579355) (lf 14966579355)) (lf 44535120453641) (lf 2023655) (lf 125351037075467)) (node (node (lf 1400875) (lf 9371981937213971415130) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3391773) (lf 1026919677798285336))))) (node (node (node (node (node (lf 155653) (lf 1035933474257109016) (lf 155653) (lf 155653)) (node (lf 11611234467) (lf 1053967664244621408) (lf 11611234467) (lf 11611234467)) (lf 14698569875) (lf 3227941)) (node (node (lf 15944059559941) (lf 8043645201829859950636) (lf 15944059559941) (lf 15944059559941)) (node (lf 169328347742228) (lf 7305658327697637818380) (lf 169328347742228) (lf 169328347742228)) (lf 193520556818512) (lf 3441003)) (node (node (lf 810733704834072708) (lf 9371927873127721943092) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 21475369022) (lf 122056528953438) (lf 21475369022) (lf 21475369022)) (lf 827469) (lf 864785695515344940)) (node (node (lf 864779649745649808) (lf 1035944469373550668) (lf 864779649745649808) (lf 864779649745649808)) (lf 57729796874249) (lf 25233924200) (lf 128652189450316))) (node (node (node (lf 1597575) (lf 128649974775832) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 7305577260705321746440) (lf 95119232770189) (lf 95119232770189)) (lf 12618104419007622332438) (lf 3424565)) (node (node (lf 1695889) (lf 1053936877918847020) (lf 1695889) (lf 1695889)) (node (lf 135252279607446) (lf 747685509006147604) (lf 135252279607446) (lf 135252279607446)) (lf 6778560549) (lf 3424633)) (node (node (lf 10404098780955983101962) (lf 1035933474257207360) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161584323) (lf 936857581124190278) (lf 14161584323) (lf 14161584323)) (lf 16040911023) (lf 1116987274916986924)) (node (node (lf 15235113123) (lf 126450683084876) (lf 15235113123) (lf 15235113123)) (lf 981897982089117834) (lf 1153061708850118846) (lf 1026940568519524363))) (node (node (node (lf 10000375941) (lf 900805692481929244) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 7305793433487435923464) (lf 4228243495) (lf 4228243495)) (lf 121510733373595) (lf 3293511)) (node (node (lf 5435957257) (lf 9371927868729675431980) (lf 5435957257) (lf 5435957257)) (node (lf 1581245) (lf 999887088273571862) (lf 1581245) (lf 1581245)) (lf 135805726941383) (lf 85771235328024)) (node (node (lf 156132597465100) (lf 8486484164185122619456) (lf 156132597465100) (lf 156132597465100)) (lf 125908377182341) (lf 974931) (lf 1053941278180196404)) (node (node (lf 125906229502117) (lf 1026937269984690260) (lf 125906229502117) (lf 125906229502117)) (lf 7449747535) (lf 3178761) (lf 1035953265466703883))) (node (node (node (lf 9739988966106397196292) (lf 1053928081825988636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702701) (lf 7305577262904345001996) (lf 11879702701) (lf 11879702701)) (lf 69825498701915) (lf 3391835)) (node (node (lf 10403111059) (lf 900818887292551220) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 891806195445710890) (lf 12953575599) (lf 12953575599)) (lf 7449960523) (lf 85767007469579)) (node (node (lf 4228112411) (lf 954873077937373256) (lf 4228112411) (lf 4228112411)) (lf 127007486173379) (lf 8523817079) (lf 1144019867529101376)) (node (node (lf 12416589991) (lf 1144039658134208598) (lf 12416589991) (lf 12416589991)) (lf 16040845519) (lf 3227927) (lf 1144050653854679160)))) (node (node (node (node (lf 286731) (lf 125351037075480) (lf 286731) (lf 286731)) (node (lf 15771984035) (lf 1117021358502264928) (lf 15771984035) (lf 15771984035)) (lf 186922681647124) (lf 3260711)) (node (node (lf 95118293049477) (lf 8633941012189639344172) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098979476296204436) (lf 828755799320117260) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15504023779) (lf 3342701)) (node (node (lf 1237015) (lf 8634103146174271488052) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 7674737344151785357360) (lf 106115691323553) (lf 106115691323553)) (lf 1957999) (lf 94567060308012)) (node (node (lf 105563922088080) (lf 6443155532) (lf 105563922088080) (lf 105563922088080)) (lf 114912455614601) (lf 1810621) (lf 1026937269984591883))) (node (node (node (lf 1335443) (lf 1117021358502264856) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 7674521149379438624776) (lf 792728653582860428) (lf 792728653582860428)) (lf 1736904) (lf 3309887)) (node (node (lf 1302663) (lf 954857685445673004) (lf 1302663) (lf 1302663)) (node (lf 16711622837) (lf 909815095591780372) (lf 16711622837) (lf 16711622837)) (lf 134155788370084) (lf 3187075)) (node (node (lf 10537361555) (lf 954868679890862144) (lf 10537361555) (lf 10537361555)) (lf 15235342531) (lf 140203773485263) (lf 98965375254580)) (node (node (lf 10773348923200854310916) (lf 1035953265466703948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8634058124478159274122) (lf 2105599) (lf 1117012562409111563))) (node (node (node (lf 13221666949) (lf 1026906483658948636) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 891787499989942280) (lf 11879702695) (lf 11879702695)) (lf 999920078253867210) (lf 3342667)) (node (node (lf 14026940557) (lf 1144008871808598060) (lf 14026940557) (lf 14026940557)) (node (lf 12953559221) (lf 7674737329858134196246) (lf 12953559221) (lf 12953559221)) (lf 1108016365720846502) (lf 119856096296984)) (node (node (lf 121506572230805) (lf 1026926274868412480) (lf 121506572230805) (lf 121506572230805)) (lf 8412670170696942895236) (lf 679987) (lf 105562176585792)) (node (node (lf 1324083581831888902) (lf 8634103163766457532500) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 6375989319) (lf 3326217) (lf 1144039658134208519))) (node (node (node (lf 13490069641) (lf 8634112140179386712092) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 666609717644263436) (lf 11879686289) (lf 11879686289)) (lf 69825364451415) (lf 3375457)) (node (node (lf 1220629) (lf 98962489573428) (lf 1220629) (lf 1220629)) (node (lf 17114341567) (lf 999895885037682736) (lf 17114341567) (lf 17114341567)) (lf 131407411962059) (lf 85770967449628)) (node (node (lf 6375858207) (lf 1035937872303800392) (lf 6375858207) (lf 6375858207)) (lf 1035941177416278150) (lf 8523800663) (lf 109960223260744)) (node (node (lf 11879620745) (lf 1026940568519573594) (lf 11879620745) (lf 11879620745)) (lf 12396644407632502259728) (lf 3408153) (lf 1026915279751708696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433067032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 9371999957110039068772) (lf 26941055131661) (lf 26941055131661)) (lf 14832804037) (lf 3260715)) (node (node (lf 253969) (lf 900814489917128748) (lf 253969) (lf 253969)) (node (lf 16577454265) (lf 101164465848332) (lf 16577454265) (lf 16577454265)) (lf 15772475619) (lf 3285391)) (node (node (lf 10256777031044682629126) (lf 9371981916323250487348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9445602264933595545776) (lf 936857586492899398) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13503584176538181550126) (lf 981879282806915083)) (node (node (lf 2885984291) (lf 136347495612492) (lf 2885984291) (lf 2885984291)) (lf 14027399305) (lf 1720444884563640414) (lf 119855827861590))) (node (node (node (lf 1089541) (lf 774704904257503260) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 891800696276959240) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3440961)) (node (node (lf 1695903) (lf 981879282807259180) (lf 1695903) (lf 1695903)) (node (lf 12953526453) (lf 7674737328758622568468) (lf 12953526453) (lf 12953526453)) (lf 61029942616135) (lf 3383707)) (node (node (lf 14698111123) (lf 9150539929242110165056) (lf 14698111123) (lf 14698111123)) (lf 46734412161093) (lf 16040730801) (lf 981883680853491723)) (node (node (lf 125905692565667) (lf 1053968763756265548) (lf 125905692565667) (lf 125905692565667)) (lf 5167996941) (lf 2105537) (lf 125353386082400))) (node (node (node (lf 188423) (lf 1144000075715411996) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 720657313635139596) (lf 12819226795) (lf 12819226795)) (lf 999919527894007962) (lf 3342673)) (node (node (lf 14027071633) (lf 9371981911925203976236) (lf 14027071633) (lf 14027071633)) (node (lf 12685058205) (lf 765699907918315546) (lf 12685058205) (lf 12685058205)) (lf 9076870067985174806694) (lf 126452897726488)) (node (node (lf 6936696433977169445004) (lf 9150611986836148224064) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 56630687883331) (lf 2023635) (lf 981890277923356683)) (node (node (lf 10847144907794593103878) (lf 9150639019429028773972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448519) (lf 3326221) (lf 1117019160485757030))) (node (node (node (lf 221195) (lf 810742496027377708) (lf 221195) (lf 221195)) (node (lf 1581233) (lf 6272586616372495335436) (lf 1581233) (lf 1581233)) (lf 139652943790286) (lf 3514795)) (node (node (lf 46732801155093) (lf 1116991671688069172) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564831) (lf 12349341800) (lf 1564831) (lf 1564831)) (lf 130857656139978) (lf 1035913685531148316)) (node (node (lf 14966595743) (lf 9371927884122838220872) (lf 14966595743) (lf 14966595743)) (lf 57729259987013) (lf 2040055) (lf 5771984907)) (node (node (lf 96768164659336) (lf 8634103167064992415834) (lf 96768164659336) (lf 96768164659336)) (lf 1728595) (lf 3277083) (lf 954862082686615576)))) (node (node (node (node (lf 1335429) (lf 128649974693912) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 9372063010803357253738) (lf 3288702989) (lf 3288702989)) (lf 52232641470535) (lf 3244337)) (node (node (lf 1187979) (lf 981879282807177260) (lf 1187979) (lf 1187979)) (node (lf 16577454247) (lf 909804097522712588) (lf 16577454247) (lf 16577454247)) (lf 15772442787) (lf 3359091)) (node (node (lf 153933305790484) (lf 105558888251456) (lf 153933305790484) (lf 153933305790484)) (node (lf 4765294659) (lf 891817186803892286) (lf 4765294659) (lf 4765294659)) (lf 16040943823) (lf 1035922479140667403)) (node (node (lf 11208532131) (lf 1053962166686400588) (lf 11208532131) (lf 11208532131)) (lf 99740291233317385855918090) (lf 140204310388959) (lf 136347495612427))) (node (node (node (lf 1409392645) (lf 864776895462899740) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 882806691161735176) (lf 7449485359) (lf 7449485359)) (lf 1558297154224209946) (lf 3162439)) (node (node (lf 1140957193) (lf 981879283209945132) (lf 1140957193) (lf 1140957193)) (node (lf 12752224426) (lf 765699907649880086) (lf 12752224426) (lf 12752224426)) (lf 61029808136231) (lf 3506559)) (node (node (lf 1279038238836817932) (lf 1035933474257289280) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 125907571876035) (lf 15973613744) (lf 1026919680415924276)) (node (node (lf 15369347237) (lf 1144042956669141068) (lf 15369347237) (lf 15369347237)) (lf 1695823) (lf 3318163) (lf 128649974775819))) (node (node (node (lf 1237127) (lf 85768350122012) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 6493920523659648335884) (lf 16040583343) (lf 16040583343)) (lf 121510666338460) (lf 3539285)) (node (node (lf 1812127763) (lf 864790089602433076) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 101165405372442) (lf 69823350956063) (lf 69823350956063)) (lf 1621353597059760200) (lf 774704900767711243)) (node (node (lf 8117414155484147122316) (lf 109956934762568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98531217821735768226848774) (lf 2007269) (lf 1026926274868150283)) (node (node (lf 15503581351) (lf 125351037239382) (lf 15503581351) (lf 15503581351)) (lf 14966972619) (lf 3260687) (lf 1117021359509012586))) (node (node (node (lf 1269899) (lf 8633886968994110799916) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 891800696545394700) (lf 3557187603) (lf 3557187603)) (lf 139652943691934) (lf 3228009)) (node (node (lf 117108525670547) (lf 1053941275965440052) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325167) (lf 107762877792324) (lf 17114325167) (lf 17114325167)) (lf 1071985919098699946) (lf 1116978477548142603)) (node (node (lf 14966579351) (lf 9371999941716876279880) (lf 14966579351) (lf 14966579351)) (lf 57729259986953) (lf 2039929) (lf 125353654517836)) (node (node (lf 10994466657705893576714) (lf 9150639022727563657306) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14698586323) (lf 3440925) (lf 1035926877187244056))))) (node (node (node (node (node (lf 286725) (lf 109956934729752) (lf 286725) (lf 286725)) (node (lf 129204227498147) (lf 1117018059967332448) (lf 129204227498147) (lf 129204227498147)) (lf 981901281160872082) (lf 3162407)) (node (node (lf 42334217805837) (lf 864785692898099244) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 7453232280287582666764) (lf 101716973625493) (lf 101716973625493)) (lf 193520556818512) (lf 3457387)) (node (node (lf 954848892909928580) (lf 1026919677798645812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 7674737338654227218470) (lf 175926223028272) (lf 175926223028272)) (lf 827437) (lf 864785690750451723)) (node (node (lf 88521290514576) (lf 1053958868151468108) (lf 88521290514576) (lf 88521290514576)) (lf 114912455614661) (lf 1153058410315284664) (lf 136347495530507))) (node (node (node (lf 1204363) (lf 1117018059967332376) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 7674512142180183867400) (lf 103915728511141) (lf 103915728511141)) (lf 12618104422856248573974) (lf 3522869)) (node (node (lf 1302667) (lf 1116987273641558060) (lf 1302667) (lf 1302667)) (node (lf 135252682260630) (lf 765699907515662356) (lf 135252682260630) (lf 135252682260630)) (lf 13134550210374361710628) (lf 3449251)) (node (node (lf 85232590831888008332066826) (lf 1053947873035124800) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 8781650089261079969866) (lf 15235326147) (lf 15235326147)) (lf 17114718415) (lf 98961147199495)) (node (node (lf 1351717) (lf 128649974775884) (lf 1351717) (lf 1351717)) (lf 1053955576127045770) (lf 1153061708849987774) (lf 1035947767908483083))) (node (node (node (lf 11074117765) (lf 900805693153017884) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 7674728314962298044424) (lf 7449468967) (lf 7449468967)) (lf 122610245066955) (lf 3342663)) (node (node (lf 5436219409) (lf 1026915279752134700) (lf 5436219409) (lf 5436219409)) (node (lf 1548469) (lf 87970997403670) (lf 1548469) (lf 1548469)) (lf 131407143297191) (lf 98965375057944)) (node (node (lf 88521223397517) (lf 8634058116775067467840) (lf 88521223397517) (lf 88521223397517)) (lf 1026937276696404162) (lf 974899) (lf 1116991672963498036)) (node (node (lf 125905692565637) (lf 1053958868151566420) (lf 125905692565637) (lf 125905692565637)) (lf 5302214727) (lf 3211529) (lf 1053967664244621323))) (node (node (node (lf 79791760533807327459983364) (lf 8634103132980131954716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450159) (lf 7453151215494289850380) (lf 1450159) (lf 1450159)) (lf 69825498701911) (lf 3440987)) (node (node (lf 14161207443) (lf 8633977045384704884788) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 999892586502799402) (lf 12953575583) (lf 12953575583)) (lf 7181262891) (lf 85771235721244)) (node (node (lf 6375596059) (lf 8634031099575349706824) (lf 6375596059) (lf 6375596059)) (lf 927851487757353094) (lf 8121147495) (lf 1144019866924613643)) (node (node (lf 11879637129) (lf 1144040757645852758) (lf 11879637129) (lf 11879637129)) (lf 1712209) (lf 3277079) (lf 810742494416699416)))) (node (node (node (node (lf 548875) (lf 126450682920984) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 1144042956669141088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1531270608053633044) (lf 3309863)) (node (node (lf 702640716170477700) (lf 900814488574951468) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1098981675319459988) (lf 7305676342096147333132) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15772459235) (lf 3162479)) (node (node (lf 47830836387863) (lf 9150611980239078457396) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115557171361) (lf 891809490222497840) (lf 106115557171361) (lf 106115557171361)) (lf 69826438324327) (lf 94563100622859)) (node (node (lf 105563922071696) (lf 125351037157452) (lf 105563922071696) (lf 105563922071696)) (lf 13490512009) (lf 140753864720572) (lf 1026937272601968724))) (node (node (node (lf 1597587) (lf 1144042956669141016) (lf 1597587) (lf 1597587)) (node (lf 846773498580123788) (lf 675614717875765256) (lf 846773498580123788) (lf 846773498580123788)) (lf 2031828) (lf 3350935)) (node (node (lf 1433735) (lf 8412670155297269645356) (lf 1433735) (lf 1433735)) (node (lf 1581241) (lf 999887088139354132) (lf 1581241) (lf 1581241)) (lf 1099004218327990436) (lf 3219847)) (node (node (lf 120407060603027) (lf 8412670166292385923136) (lf 120407060603027) (lf 120407060603027)) (lf 14161633475) (lf 140203773485231) (lf 954862086377865268)) (node (node (lf 11611185315) (lf 1053967664244621388) (lf 11611185315) (lf 11611185315)) (lf 44535388921925) (lf 17249067201) (lf 1144034160575987719))) (node (node (node (lf 13221798021) (lf 1035913683047907356) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 936823496263729160) (lf 12819243183) (lf 12819243183)) (lf 999920078253867162) (lf 3391821)) (node (node (lf 10805715081) (lf 8634103141776224976940) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 891795196571336726) (lf 12953559213) (lf 12953559213)) (lf 1071983720075411622) (lf 9060483096)) (node (node (lf 121506572230797) (lf 1053947873035288640) (lf 121506572230797) (lf 121506572230797)) (lf 1026937276696404100) (lf 1666396739890462770) (lf 105558217064459)) (node (node (lf 10847144907794593103878) (lf 9371972926716181774420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731143) (lf 3178765) (lf 1144039658134208523))) (node (node (node (lf 900799099506311300) (lf 9371981903129110954012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450157) (lf 8781316788803793485836) (lf 1450157) (lf 1450157)) (lf 69825364418639) (lf 3408225)) (node (node (lf 29139004465171) (lf 1026919677798481972) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200686117039) (lf 108864000491590) (lf 140200686117039) (lf 140200686117039)) (lf 131407411962027) (lf 1026906483658555403)) (node (node (lf 10805829787) (lf 1053952271081717832) (lf 10805829787) (lf 10805829787)) (lf 1035941177349128326) (lf 7986798679) (lf 1053952273028038728)) (node (node (lf 12416491657) (lf 1053962166686449754) (lf 12416491657) (lf 12416491657)) (lf 14027448521) (lf 3490073) (lf 1116987273641295896)))) (node (node (node (node (lf 1106053) (lf 116554004594712) (lf 1106053) (lf 1106053)) (node (lf 3020251149) (lf 9372063007504822370404) (lf 3020251149) (lf 3020251149)) (lf 14832803989) (lf 3309867)) (node (node (lf 647199) (lf 8412616112101741101100) (lf 647199) (lf 647199)) (node (lf 12416508055) (lf 7453376395475658784780) (lf 12416508055) (lf 12416508055)) (lf 15504007363) (lf 3309935)) (node (node (lf 10671546515) (lf 9150639001836842729524) (lf 10671546515) (lf 10671546515)) (node (lf 9445602264933595480224) (lf 108864000032838) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 110621361574202983892762670) (lf 94567060471852)) (node (node (lf 2886000675) (lf 139646433149004) (lf 2886000675) (lf 2886000675)) (lf 936859236700815496) (lf 1720444884563640382) (lf 9060483158))) (node (node (node (lf 872488965) (lf 8633850931400998748188) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 936836692550746120) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 3506497)) (node (node (lf 1695919) (lf 1026915279752052780) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 891794097059708948) (lf 16711688377) (lf 16711688377)) (lf 61029942616103) (lf 3408255)) (node (node (lf 8043492070650799079562) (lf 9371900858127027437632) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 55530505183301) (lf 17248690353) (lf 981883684142137396)) (node (node (lf 125906229436579) (lf 1117019159478976588) (lf 125906229436579) (lf 125906229436579)) (lf 5436448781) (lf 3187075) (lf 125351037239307))) (node (node (node (lf 319495) (lf 954848888681562140) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 6051198665889813790732) (lf 16040452267) (lf 16040452267)) (lf 14832853205) (lf 3391829)) (node (node (lf 14027202705) (lf 9150638997438796218412) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 909815095994433562) (lf 12684992669) (lf 12684992669)) (lf 66527500755045) (lf 126453166161944)) (node (node (lf 8117288054694580748428) (lf 9371972915721065496640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630687948871) (lf 1859795) (lf 105562176749632)) (node (node (lf 15503581351) (lf 9371999948313946046548) (lf 15503581351) (lf 15503581351)) (lf 14966989007) (lf 3162383) (lf 1117019159478976523))) (node (node (node (lf 352267) (lf 810742496698466348) (lf 352267) (lf 352267)) (node (lf 1450129) (lf 7453178237092054122508) (lf 1450129) (lf 1450129)) (lf 122610177917086) (lf 3391845)) (node (node (lf 29139004465157) (lf 1144013269854945332) (lf 29139004465157) (lf 29139004465157)) (node (lf 2089151) (lf 130854233047150) (lf 2089151) (lf 2089151)) (lf 130857656139946) (lf 1053928083772227612)) (node (node (lf 10671579287) (lf 8634103157169387765832) (lf 10671579287) (lf 10671579287)) (lf 40136939708425) (lf 17114783975) (lf 119852807847947)) (node (node (lf 101166882275464) (lf 9150612001129799385178) (lf 101166882275464) (lf 101166882275464)) (lf 5839167571) (lf 3326235) (lf 98961818288152)))) (node (node (node (node (lf 1597573) (lf 1026940568519524376) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 1103463281961631756) (lf 3020201997) (lf 3020201997)) (lf 52232641372183) (lf 3309873)) (node (node (lf 1187975) (lf 94564443062316) (lf 1187975) (lf 1187975)) (node (lf 104465954029718) (lf 1071933684510949388) (lf 104465954029718) (lf 104465954029718)) (lf 1876069) (lf 3252619)) (node (node (lf 153933305790472) (lf 981890277923455040) (lf 153933305790472) (lf 153933305790472)) (node (lf 5033746499) (lf 7674737355146901635140) (lf 5033746499) (lf 5033746499)) (lf 16040943791) (lf 1053936877918584839)) (node (node (lf 11476967587) (lf 1117012562409111628) (lf 11476967587) (lf 11476967587)) (lf 99740291233317385788735498) (lf 140204310257855) (lf 139647037456470))) (node (node (node (lf 2483134469) (lf 8043645193033766928412) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 891813890416492552) (lf 3154468903) (lf 3154468903)) (lf 1558295504352788506) (lf 3211591)) (node (node (lf 3288473613) (lf 8412697176895033917484) (lf 3288473613) (lf 3288473613)) (node (lf 12752224410) (lf 792721505414152214) (lf 12752224410) (lf 12752224410)) (lf 108203214782563847118798918) (lf 3539327)) (node (node (lf 156132597514260) (lf 1053947873035206720) (lf 156132597514260) (lf 156132597514260)) (lf 125908377182403) (lf 140753461969072) (lf 1035926879402246196)) (node (node (lf 12148056197) (lf 1144050653250650188) (lf 12148056197) (lf 12148056197)) (lf 5436465227) (lf 3449251) (lf 136348502524000))) (node (node (node (lf 1368199) (lf 1026906483659030556) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 828743704692031500) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3359063)) (node (node (lf 10134659219) (lf 8043645206227906461748) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104141854) (lf 101166211137574) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1621361843598311496) (lf 810733698323546123)) (node (node (lf 8117414157133615890572) (lf 981894675969966152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 98531217821735768159698950) (lf 2007253) (lf 1053947874981527616)) (node (node (lf 11879637157) (lf 1035953265466703958) (lf 11879637157) (lf 11879637157)) (lf 16040714443) (lf 3293455) (lf 1117021358502264843))) (node (node (node (lf 1400971) (lf 9150395803058917769260) (lf 1400971) (lf 1400971)) (node (lf 1482805) (lf 909815095054909452) (lf 1482805) (lf 1482805)) (lf 1144036915530023070) (lf 3309929)) (node (node (lf 99516339626117) (lf 1144013269855027252) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325151) (lf 936857584882286662) (lf 17114325151) (lf 17114325151)) (lf 876645) (lf 1144000076319801372)) (node (node (lf 14966841503) (lf 981901273039798348) (lf 14966841503) (lf 14966841503)) (lf 57729796874309) (lf 206716307161192) (lf 126450682920971)) (node (node (lf 90068884478223274941366282) (lf 9371999951612480929882) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916739) (lf 3473693) (lf 1116991671687872536))))) (node (node (node (node (node (lf 548869) (lf 5771984920) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 1144039658134208608) (lf 15772000427) (lf 15772000427)) (lf 1744981) (lf 3211559)) (node (node (lf 81000834017446539126980612) (lf 8412580083304722071596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675520925860) (lf 747674510937079820) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 23623114832) (lf 3506539)) (node (node (lf 954862087049461892) (lf 1053941275965521972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475369008) (lf 891803992664358950) (lf 21475369008) (lf 21475369008)) (lf 630829) (lf 900814492534374444)) (node (node (lf 105563922088092) (lf 1117009263874179148) (lf 105563922088092) (lf 105563922088092)) (lf 13490512069) (lf 2105565) (lf 139646433067019))) (node (node (node (lf 1335435) (lf 1144039658134208536) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 666607518621007880) (lf 97318390243469) (lf 97318390243469)) (lf 16711852233) (lf 3244351)) (node (node (lf 1433739) (lf 1144008871808434220) (lf 1433739) (lf 1433739)) (node (lf 12953526453) (lf 792721505279934484) (lf 12953526453) (lf 12953526453)) (lf 125909316706469) (lf 3506553)) (node (node (lf 10404368998033136959498) (lf 1116998268757835840) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 999913473465630800) (lf 13624729795) (lf 13624729795)) (lf 17114718383) (lf 98965106819124)) (node (node (lf 55528894341157) (lf 136347495694412) (lf 55528894341157) (lf 55528894341157)) (lf 1053962173398212746) (lf 1153061708313116862) (lf 1053962166686400523))) (node (node (node (lf 13221601413) (lf 8633977032190565351452) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 882780300735184904) (lf 7449600047) (lf 7449600047)) (lf 122610245066907) (lf 3195211)) (node (node (lf 10805715085) (lf 1053936877919010860) (lf 10805715085) (lf 10805715085)) (node (lf 1548461) (lf 828753600967917590) (lf 1548461) (lf 1548461)) (lf 135805189808295) (lf 9328754712)) (node (node (lf 121506840682651) (lf 9150566950839874437184) (lf 121506840682651) (lf 121506840682651)) (lf 954873085387358340) (lf 811091) (lf 1144013270459334708)) (node (node (lf 125906229436549) (lf 1117009263874277460) (lf 125906229436549) (lf 125906229436549)) (lf 6375989323) (lf 3227913) (lf 1117018059967332363))) (node (node (node (lf 9740205138888510980100) (lf 9150611967044938924060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 7674512144379207122956) (lf 12953460911) (lf 12953460911)) (lf 69825498701903) (lf 3490139)) (node (node (lf 14161240211) (lf 98961818484788) (lf 14161240211) (lf 14161240211)) (node (lf 17114341567) (lf 101166882226224) (lf 17114341567) (lf 17114341567)) (lf 61030076604459) (lf 954848892238331932)) (node (node (lf 4228112407) (lf 981894675970048072) (lf 4228112407) (lf 4228112407)) (lf 8486430125394151096454) (lf 8121147479) (lf 109960223096904)) (node (node (lf 12416508041) (lf 1117021358502264918) (lf 12416508041) (lf 12416508041)) (lf 53331750395977) (lf 3293463) (lf 94563100622872)))) (node (node (node (node (lf 286739) (lf 128649974611992) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 9371981942711529554020) (lf 1417261) (lf 1417261)) (lf 186922681532436) (lf 3326247)) (node (node (lf 774698310208405636) (lf 900814489246040108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308711) (lf 765688909446594572) (lf 12819308711) (lf 12819308711)) (lf 15369789635) (lf 3244399)) (node (node (lf 10256524826167014998022) (lf 9371972909123995729972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288670369) (lf 936856486981271620) (lf 106115288670369) (lf 106115288670369)) (lf 13503516619794991923246) (lf 94567328743468)) (node (node (lf 1335331) (lf 126450683002956) (lf 1335331) (lf 1335331)) (lf 14027399365) (lf 2089087) (lf 1053958870097805396))) (node (node (node (lf 1597603) (lf 774704902915325980) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 101165808287752) (lf 846771849111306380) (lf 846771849111306380)) (lf 2031816) (lf 3375425)) (node (node (lf 1695879) (lf 8634031084182186917932) (lf 1695879) (lf 1695879)) (node (lf 16711688377) (lf 87970863185940) (lf 16711688377) (lf 16711688377)) (lf 134155788124324) (lf 3416479)) (node (node (lf 14698127515) (lf 8486457142587358347328) (lf 14698127515) (lf 14698127515)) (lf 15235375299) (lf 9372022478413690945710) (lf 98961818288139)) (node (node (lf 12148056227) (lf 1117018059967332428) (lf 12148056227) (lf 12148056227)) (lf 5436448843) (lf 2105593) (lf 1144034161180262490))) (node (node (node (lf 1105927) (lf 1053928081825824796) (lf 1105927) (lf 1105927)) (node (lf 16040468655) (lf 5534689831825006821388) (lf 16040468655) (lf 16040468655)) (lf 999920078253801626) (lf 3178833)) (node (node (lf 14026940553) (lf 9150611975841031946284) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 8781541974282720559126) (lf 12953559197) (lf 12953559197)) (lf 1108012517094375590) (lf 125353386082328)) (node (node (lf 103914654638221) (lf 8486529200181396406336) (lf 103914654638221) (lf 103914654638221)) (lf 1630279) (lf 2007251) (lf 954868679756480523)) (node (node (lf 1324114368157466630) (lf 8634112170965712289876) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 7449862223) (lf 3195149) (lf 1144039659006836836))) (node (node (node (lf 1138699) (lf 9150638988642703196188) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 720658413146783756) (lf 12953460909) (lf 12953460909)) (lf 140202699612367) (lf 3440993)) (node (node (lf 29139004497941) (lf 1035926877187440692) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117023) (lf 114361558630480) (lf 140200686117023) (lf 140200686117023)) (lf 131407411765419) (lf 1026906486276390940)) (node (node (lf 10805829783) (lf 1117002666804428872) (lf 10805829783) (lf 10805829783)) (lf 1646665) (lf 17114800375) (lf 116557292929100)) (node (node (lf 12416589961) (lf 1117012562409160794) (lf 12416589961) (lf 12416589961)) (lf 14027399313) (lf 3195163) (lf 900818886352863256)))) (node (node (node (node (lf 1138821) (lf 6443155480) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 9371999958209550696550) (lf 26941055082509) (lf 26941055082509)) (lf 14295802005) (lf 3178801)) (node (node (lf 647215) (lf 954857684640301100) (lf 647215) (lf 647215)) (node (lf 16577405095) (lf 891789699013197836) (lf 16577405095) (lf 16577405095)) (lf 15504007331) (lf 3342703)) (node (node (lf 86871553228934) (lf 9371999930721760002100) (lf 86871553228934) (lf 86871553228934)) (node (lf 9445602263833815416992) (lf 114361558171728) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040943847) (lf 1026915279751708683)) (node (node (lf 3422871587) (lf 119853210615884) (lf 3422871587) (lf 3422871587)) (lf 1663051) (lf 1720444884563509310) (lf 126450683002891))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 999887087334047752) (lf 3288719399) (lf 3288719399)) (lf 1558297154224275530) (lf 3522881)) (node (node (lf 7600842271574581133446) (lf 1116987273641639980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819341483) (lf 936830093333495828) (lf 12819341483) (lf 12819341483)) (lf 57731273252903) (lf 3441023)) (node (node (lf 1286173) (lf 981890277923536960) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 17181819088) (lf 98965106982964)) (node (node (lf 12148121765) (lf 1144040757645852748) (lf 12148121765) (lf 12148121765)) (lf 5167947789) (lf 3195139) (lf 126452897726560))) (node (node (node (lf 581639) (lf 8634031075386093895708) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 6124985642184786214924) (lf 12819226791) (lf 12819226791)) (lf 14832853149) (lf 3424597)) (node (node (lf 7674638256168252833928) (lf 9371999926323713490988) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 7453250302382673575962) (lf 1564735) (lf 1564735)) (lf 66527500755017) (lf 128652189450264)) (node (node (lf 8117414157133615939732) (lf 9371999937318829768768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 98530627489893313900199942) (lf 135256306630866) (lf 105559559241739)) (node (node (lf 1892519) (lf 1026940568519524438) (lf 1892519) (lf 1892519)) (lf 16040730831) (lf 3211535) (lf 1144040757645852683))) (node (node (node (lf 614411) (lf 8043591158634331406380) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 693631315408535564) (lf 12953460881) (lf 12953460881)) (lf 139652943790238) (lf 3359079)) (node (node (lf 46732801187861) (lf 9371900851529957670964) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 891820489096872004) (lf 17114325167) (lf 17114325167)) (lf 130857655943338) (lf 1053928081825431563)) (node (node (lf 12819095707) (lf 8634112164368642523208) (lf 12819095707) (lf 12819095707)) (lf 57729796874311) (lf 2089207) (lf 6443073547)) (node (node (lf 101166882259080) (lf 9371972930014716657754) (lf 101166882259080) (lf 101166882259080)) (lf 6107603027) (lf 3375389) (lf 98962489376792)))) (node (node (node (node (lf 1138823) (lf 1144034160575987736) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 5460866824533992112136) (lf 97318390292645) (lf 97318390292645)) (lf 12618104422856248672326) (lf 3326257)) (node (node (lf 1302673) (lf 1026915279751970860) (lf 1302673) (lf 1302673)) (node (lf 135252682408102) (lf 7453178241490100633620) (lf 135252682408102) (lf 135252682408102)) (lf 7047258149) (lf 3375481)) (node (node (lf 153933305774088) (lf 105559559340096) (lf 153933305774088) (lf 153933305774088)) (node (lf 13356277955) (lf 891820485338775620) (lf 13356277955) (lf 13356277955)) (lf 17114718439) (lf 1053936880133685292)) (node (node (lf 15235063971) (lf 1144034160575987788) (lf 15235063971) (lf 15235063971)) (lf 129207314800843) (lf 140203773386943) (lf 139646433148939))) (node (node (node (lf 11074084997) (lf 8486367050803601473564) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 936849886690279432) (lf 4228243499) (lf 4228243499)) (lf 122610379350219) (lf 3227975)) (node (node (lf 5435957261) (lf 8634058105779951190060) (lf 5435957261) (lf 5435957261)) (node (lf 12617859226) (lf 101165808402454) (lf 12617859226) (lf 12617859226)) (lf 131407143526599) (lf 85770966892555)) (node (node (lf 156132597514252) (lf 981890278326222912) (lf 156132597514252) (lf 156132597514252)) (lf 125908377215173) (lf 17181573296) (lf 1035926879670681652)) (node (node (lf 15369412773) (lf 8412697198885266473044) (lf 15369412773) (lf 15369412773)) (lf 5436465223) (lf 3514795) (lf 136347495694347))) (node (node (node (lf 1630343) (lf 981870487116922908) (lf 1630343) (lf 1630343)) (node (lf 1369121227842879504) (lf 7010429357724455305228) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 53332690034775) (lf 3424599)) (node (node (lf 10403094675) (lf 8486367063997741006900) (lf 10403094675) (lf 10403094675)) (node (lf 1432213954964602910) (lf 999890387479543846) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 1621361843598295112) (lf 810733704162213916)) (node (node (lf 1302559) (lf 1026930672914759752) (lf 1302559) (lf 1302559)) (lf 127007083520195) (lf 2007221) (lf 1053947873035026443)) (node (node (lf 12416508069) (lf 1053967664244621398) (lf 12416508069) (lf 12416508069)) (lf 14966972615) (lf 3326223) (lf 1117021359777448042))) (node (node (node (lf 1663115) (lf 864785691555921964) (lf 1663115) (lf 1663115)) (node (lf 169328347856932) (lf 999887087602483212) (lf 169328347856932) (lf 169328347856932)) (lf 193520556818512) (lf 3342697)) (node (node (lf 117108525670533) (lf 8412697181293080428596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581121) (lf 999907979665588294) (lf 1581121) (lf 1581121)) (lf 876621) (lf 810742494416699403)) (node (node (lf 106113677910173) (lf 116554675683404) (lf 106113677910173) (lf 106113677910173)) (lf 44535120437257) (lf 206716307161192) (lf 128649974611975)) (node (node (lf 10994736874783047434250) (lf 9372063002007264231514) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14295916691) (lf 3490077) (lf 1144013269854748696))))))
set_option maxRecDepth 524288 in
private def p19837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f920e9c05703a51a361e38bb68d17017c5fa468580e22f8a33dc23d1771019e028806680c70144031406580a20192091c0730245072e02a81ca810f01c404341fd80ea07f2092c0730249049e039812686b3015c1ac435780ae0d5a1aec05706b90d6e02b835a839f01540e741d180aa0742089c05302250e6e03b839a83ff01d40ff439d80ee0e7232fc6a50cbd1936357864c8bf31abc2fc46738d3a19ea301c69d0c0518a635586288c731aac34646378c7218da312c6390c49180631c86008ce319cc33846678ce6199a2ffc6730bfd19de34c86848a9b1acc2a6462d8d6619da284c62d0a1119fe31686968cfb18b433f46538c5a194a334c6690d2916de334867c80271ab4009454d8d361532284c68b0a11004e2db8012972f058c11f82dc96db01545cb4b6b80fa2db25b2c07d16d52d3e2ac8b648717017c1c543a380fe0e8a048c0790121023e03c808e8957156c255428b8abe0a2a146c55f05190e9603f83a4875301fc1d4420d80fa08321b3c05f06cd01b602c806c822f016c08b44af8ab612ba256c55b095910662ae8418850f157c14345858ab21612596c07b165904d603d813486d3017c1b4436b80be0daa5a4c55f169d06361938b48808301040c64155893200c2046c0790119054e0aa858b02a52aae53e81391555179e2f382de8c4f05cc0c2436d80be0db22f1c5e30c4d2ffe0b9847a97fb14645fdc5ab0b4d18ae334862a97f3161c2c583128c9718b43254bf782de02da305c60b03fd176e12a852e839b01540e640998bb602625fac0d507a602da5f9c0d517e30f5405b45cd8b9a021a5c1c63b0b85175604c8b830ba92fbe31c8637060d2fb613280b68c7b17bc31e4ba1863a2e824ecc9fd13da11944ec46938d2602625cbc23d172d2fae06a8be88c8f1ab43234be980fa092405b43a780fe0e9a5d6c0510132175435585c300ce0014306427184e202da088c099175a04421d5c07f07552f9e02e824b016d2f960b1807301b618625f1c035010d2f8606083c517312f7e1de8051063a0de41ac4bdd81820f2c25b8b988bbf177c04c4bdb8b220b7a5ecc0990baa1aac2e18066974f105c2184ba189ce0e725ccc37b0c7f014431f46298baa0262306cb990399179e3148098850b0124142406980a201a2087c051021e19a430681cb001e00145d0410f80a217242f3810e8d272e9c0e846298bb61a4c31446158cd218525ebc05b02f6045a322c62d0c8917362e680988baf175c04c4ba381322e8c0914bd597a20c1a5e9c3f908be10e20fdc07503f52f4635186328cb30fdc5c845bf8b7e19625e7cb6709012f362b1857e8cc71abc33146a38d4a1a8a2eec5dd0131195635786549797095429c4bc98ad611942cb4bc784e60c4a5e2c6250c721aa42c046b18d661ac45c44bc387ae02da308c3e308f1182e04c860b0c21074e0ca84bb03a5182634e86088b8f1a742e3461980a602645d681128b7318242dc868f0a1d173e30c85ce9783184430cc61904bd2ee603a8055032a2ee40fe860717571ab43084ba797561822302c055177117362ea86ab0b9916ee05e821704bd16d6302860d0b6a16ec2e18643174d17662ec80988c7f02642ea85d90b6a16e42e1863f174f2e9c0334bbf8d3a18fa5dec60d0cd2190a5ddc61d04bd2ee60ca81cc976f0c7420e835c976b034c0c54bb3813217542da861704bd043e0318003021d2ec62e786198d5a18625d7c07f07a202da5d4cba90131178e34e85e2975b178c5d5c69d0bb12ea62ed8b51021d18762dd861c974f001c1ac45e18d5617825cac06301322e542e145f38d2617ca5cfcb9f0c092e9635586048bdf1ab42f7463b8d5618ea5d1c5ef0c171ab42eb45e58bca1a4c3054ba1821e018c2f08b9f8d56170a5cec273062d2d1e03f8b46973716ec30646818d5e1a025ccc60d013216ec2ee4b97832a072a5cac6ab0ba92cce599857c966f158c59b4b938b56147c2d14b91881619642c085bf8b7e1a9a5c7c563171217062e086b0971b09cc2d9853e89070ed42414b8b8aca135c2be4b898ac6165a5c3c6a10c431abc31042898abe0a222dec6a30b7a18cc18045c18b821a7c2c04b8584ba0c025c1c5b50c9e0fa25c0c3f508152dfe2b68351083d2df6075828096f715642d7858496f3152c1404b778ac616025bacb4b00612dce24083f50cde2dc632b840a96df18bc18146578d4a195a330c56f0b4517b62df85ec8cbb1acc33046238d66197213bc6a50c45099e13b8267016d2db60d1825504192dae128820c96d311fc5b3c6a30d4a19ba254c55b09512d962d4858496c70fd42044b61803200b41a34b5f857a0afc03e819d04a6083259ec32716792d7603f83d9064e0eaa5adc0dd02052d6616382be96af028c059818486cb017c1b24b5580b203340364b538c822d4634985e4969f0b141434b4d815202bc0184b4b833e155a5a4c05f07b20d925a3c3db07550a161428102968b0164069839300d92d0e1f180b696830f5459fc17308e906360668059072201b20c3c18d013e061a59ec07f07b20e8a59dc55f037e12ba59cc07f06422ce223bc3d300be0e1418f836688e711dc059847296730f441d1438b87a60e2c1b241b5838e06d401846758d5e19d259bc57f166b1654599c69f16631acc3584b2f8ace1602596c0e702690ffe1fe83ff00612cae22f83f9086d) (ReplayFast.packedGroup 6 0x12f62a084bc956b15dc6744a23804600541a3419994460e0c55a41978332065c2a64a4586de33e2369c37314891b3e36c85811716160c2b086d309b21b3a689c48b0955191e32386069a231aac2c94d0f9a1a061463244d18c420a0a266c4d10aa21332686c0ab013a062a685c5ab18bd34262df8b629a0f16ac2c64d058b5609c2681c5630b2533660c88cd899c715d46714d01979e160a65cc5b319712e0e02f8059147a0ddc5204a2780be01645138377144528b60088005170528a602f805b00b228b41bb8a2899ff017c02c8a3906ee28ca67ec5730b6133ee16b82a499f302bc04e83f0830b02ac04e818b059e061267bc059146d33d615a818a8f731ee43354cf38d56165a678c2b119dd1aae35586ba99df017402d85730545338e02f805d0a3e1342367cce30d9d33b6161831499d7115c2c64ce980ba016c17a82a499cf017c5764ce580ba016c1514ce380be0174670c48b099d2d3e2b78b4e99bf03cc5c04cdd89ce07fa66dc4ef09e2132266cc2370c1916d62da81cc99af083466ac2c7057905d60ba811699a70644668c24503992ede5db8650999f0f841b34c218b563082666c0b30146062a665c321074533262bb85a2998f10d40934bdb82d6091c5ed40db82c2036c0894cc580a605a42ee4cc3865e155a660c7c30b0532fe2ab8cbd87ba13ac19783a49977045c1524cb98586163265bc51f0aea168265ac5650af918962a185450c4932b62bb82eb195916c615a85b09963122c2544c83895612a40268c82886f118c21b4c2986760d040184bc580f201f40e1822e972730a40334ad38aea2e4a552c5050f9116c62d885848ef709cc29f46c58a0e1b12396c1bf09551c7e38786c980fe01f43644719978a0a02364c50309fe1c64602871e827301f456986c902722a92364c07900fa29e2362c07f00fa1404282877a8d8701fc03d8455196103c636180f10d8a03dc36440f181e203bc39646c38d861b7c07986e68c4b102c14086250cb5309603c8025002e01ec6128152996701e403e822c99630fec2284cad8b5a1692655c2d119551e0e166878295a701f403d8ad2986f0f1461b478380f201f4656477b8f0630143bd4caf80fe01f460b4cad84d208b2655c1b7045d151e23184388a8315042a3841e843b188410e828296572cac644c45f191132a603a82350bb9329e121816b0bb132962b4859499470344650c171016d327e0688173016d32761f0836a993700fc03646b18d621a7a64ccc93016e01ec15f43b187620eb45304c9781a6031c5334c9589ce064a288c4e70a21324e03e8253016d171600985c48223014c0884c91809a00c2647c495191b15e42ab4c8b879a12cc1ac4c8787b2321a3ebc2d305111f56064808e8f732cc42c9479787ea1e5a3d2c4810ce21aea3cbcbc90816195c35b471b836e0a1a378c7a50de21c6c3eb807300e21ee43cb8465090204fc2fc866c8f4b1f543d287b90e361f5c039807708c610ec644c66318d719b424047d58592115c63587d5190b15646424c87864e0d9a1a6c1bb18a50d161a2801d069932162d7858c99070c841a34c8188c6120263fc655081131f61fd841898f704bc0ad4c798b6609cc29c4c7788ca1202635cc6b0f7131d61038b5898e712342794c7185ae0af25b3cb670b0131be2468c6d867e12a2635c71b0fae31ac232879698d71c6c3eb856318d32f3c2c04c678b1214da21dc46308752dc61fb8b710cc9317622b8c5c973b16cc5ce4c658b661632631c66d0cde1954351840b0a861602630c491091e00c2138c55b0b19098e131827098bf0b1c2c64c5d825e113262cc527016d315e2b387d18b021f0e5e883028efb03dc0a0471b98b21f0c3be84ff0a0e1f4438d848d18ad316e16b830298b3140c3be4c578a32315610384f498a712342554c51840e0aea627c19d041931363518682862709a41894c4b988617ea624c07300e204fa623cbd3188b1994621c6a30b0131061fb843c987f01543218bbf1736176400581cc987b01dc1e4862898770c7c1c383649873011c0464c37863a0dec5c1c3591706019a223c3df02da111c23a4bf182e6034c5f84c3580a610743468b53022530ce01c80c10702019a618c49309e52cb62238b2c985f12cc2874c03863e300a0a7c14f0b19055624d8154985b10cc23a44c387aa11ea25fc4bf0986155a615c4590b190ca619583290aad2e8e03a823f1745182e03a823f0c1530a65cf81cc984f07f41a34c25820e11640ac4c2387120d92610c5250b41307e5cf81ca983b0f7c1b64c1b8a62163260cc48d0951305e28c84f68b7316e43024bf780b62fda60ac433024d304e0b1812298230b541174c0f85ca02da606c24d02fa2fca5a1c17d1685302e28d80b6981308dc25a850e9687096c5a14c0787be0daa602c48d09f1300e1ef8364952b2a5425b8a9a98030f4c1f84bf5863e0d1a5f2c02f06912f8e003835697c3162429f4bdd883a044a5e0c02b03912ef618f836c977712c41b64bb98b3e11f25a5cb4b03912ede2e380668d3b12dc34e86049743096c359c3e1016d1abe015828903911ab6021809086472eec2e441fd864a0c8c2ab4193846a08440c98bc103f91aae338847e8d4b034c1f8469d977a0d622e6c0710b99183602a860c8d270154349469b80ee2f8234cc23717b916d602b85b48d2f01dc5d046958486)) (q (ReplayFast.packedGroup 6 0x158c6b488db1ad709745ea4d698882080c0fc8d6b0a7a0e940168d688a7b0f441ee853c9ad7080c0fc85871aba35a627f807f072e23d439388f319ea23bc24584a91852320a6aec4030266113265fc3d107492dce29f853907a2176a220cb91058e2dcc2208d69197e13f46b88d76997f35a465f8d6b139532fe6ae84ff130111062d585590ade32142d08441197d35e617a85770b4931ae47684ff121510365bc840c96e72dcc63584fd1aef140c4c24c6b930213fc4e54b739ad22e446358b729aeb140c4924c6b89fa140c6354d6184da14fa635c991134a31ac4dd4b7396e6277c5098a0318d70fd42328d6118d52dce6af80f709fe26844c689b108ca2dca6b8c4fd1ada03dc6b88d738a0626e26b8c6250b021a843108b791ac135b6281884e9ad735c46aecd6b01ee35726b5cd6d1ad535c650889e793be279c4324d6f89fe24826b6c6250b0213fc350898d07ea35826b5c4ff135d35a66ad8d679216359628188f09ac70c9c1ec83a49ac31954205840901ee357c4328337109d357e27e8d5d89fe212a6adc4ff1ab313f44764b91858e115c097844d057e153c201832d04062e441d280a301662d340458d389aaf06ec1144cf9864233e26aac135057d349e1ee8d269aa7043c3b54d51810204fa6a7cd2b0b012e1e5c38582964301fc0188103164119ae4fd8a1b1416345423184810cda19ac3318b31086e150e2a185969a9b0f7429d4d4b8902352623289d69a8f0cbc2544d45803a0c846a14c438ac6310a6a1c41901be040a6a0c5a918fd1d2608787488edb043c3b64d3b804634ea5eacbd50b01273627e89cc9a7f09b41184d3d83ae133269dc0af075534e60c5815889a715d42694d37865e0c8425441a3834606742554d358ac634be6228d289a2b0b5c66b45cd85b21732343c5690a1a346c343867705ae3452343cd1b0d0e199c6978c409a67160461ac6a10c42195461a4d31989604f2697c12119a92dc65b88d289a5b09a466344c98ae21322695c4d10d4134a61fb84369a4f09b429d4d258cb618dc180454185ae1502691c4630a81348606285d49a3f0c1c5e8857e93cf0fd44f34d1d89fa252a68dc4890a1a13a268cc19d0959279e07b89e697230b3463249e78ace2e423cbc86f0f2e279a68bc917179223ea68ac6b90b29343e13b82808ba309bc2e84cff834a0a0a67cc1bb095933d62b18a458a1a122452284e899d306ec2574cd1837612aa663c1bb046132de27e8930994f13f44b64ca38712133263fc56f0b4906260b68188989b241427e8906986b2de42054ba382c62e8a305c1630c151abe06e86ae88f30f7423c4c2f80aa329a5e2c16918692ee61e68c2e94570f945154ab7807a2ada369c37b0da51a5e0b28cc6847f093465141fb847e07ea346c3c50d2d074e12081d280af015c3464ad188aa2b420d5c179035505d607181748d0b02ec3424b8385a22f12364c5070d912dae2d58cb696cb13b45b546618b521982589c08d008e2c4a599c3a7074a0fec590c32108312c7e00d801d1637083405a83a4963312ec2da4b15825e0afa589c01d008631f41d44b0d8142028c106802f07492c2e1f18255016d2c1e1ef8c3a8b7f16fc5974ad1825e288a15ac2b5169d16c62b885b095670af416082c716d529166268580945b28b40e745b5945a16d251ac3e302fa2ee24bec97d0a0e22a250cc56d0ace15ac50c4a2b86f2289a514c579091613223cbc0f70f2d288e1fd844c8d9f125c01846038ac62ccc2c945d18b6614f223cc4ef07490d2e0d08b6483570f6c22484788333081c114411189763342087c05b00b20444087836f015e02740cc81ab07e228aa0d5c1111451066602d837906f6291456841858ba2180c0d54111821e06141ba837906f604440cc41858222043c1b780af013a01641f88ab2822306141b78111015e027402c86cf0232288c1a583f114690d2e209836f0696343a367ccf10d9d2b3632a866d090d1b3e0c286cd0d9e289656686a68b830fdc63f43118b82164a0c2c10f06f20dbc5128cff0696008c00a8185062233a41a3431186223432582c5bd0b052bf61ba8b20959b19c42434acb8aa60a92512c059144a29145c18a3e944b043c1b780af013a0de41bd83f1162d043e512805f021e0dbc057809d162a0e0c1f88b12821f0dbc0888a25159a33e457e8acb0232043c1848d0c821f2b2c02f805d160a2c1c5918b0d163608dc061810e960b017c02e8383160a2c2c58c82370182043a565c05f00b62b2a513ca2706fe0e045914afd861e3432566ca2500be2c0402f836f015e02741c183f115f92b2e5658383159928f602f805b1599289602c805f144a28f258ec5550831289602c805f06de02ac04e842f19ea28ca088c36f015e02741f88111144a017c02c8ab3148629241be8a4a95671b4c523837114991b4e1bb86d2944b2914559838106fe289402f8b22956f085c0434ab3944a0444522805f144f2c741c18b1e944b0dec1bc8375022206661b780af013a0fc4590411186de02bc04e8023002a04441a3841703320de41bd83f1156d066602c836f004600541a38417015e027451383f11449044602f8059148a04440cc8ab299d3104c2c6411186de105c5114063818208dc31481110b86000c03146b1832a1832302c23d0c09043e0b3810e8a831ac45e6434b804600542ae855b0695) (ReplayFast.packedGroup 6 0x5046c084c908b5199e2488d1888b70e5c22d866b10d6279c4ac85631a52118c33386630d7619b4631c59318c611fa435c8bf0a0a27ca22dcd1708b6360c43585051a6a23526c1c505117d36060a08d27874e0f446934d7f8a06266a68bc58713e6284c68b8d35140534be69781411ad135f61d3826d0a7935ee27e89b09a5f05042648d2e9aef0b5c15d4d758a0221da6b8c50d0ad2164a6b3c501118134be0a08d6d072e195c22085631a5e13f427f899890f703cc420433382820ccc264cd3707510cce2648141066621ec6b38d6992f20e9a6b3c84713cf23542828a108cd7284c22dc50511ad0cce0a08d3b075200bc016832f0666050409b82c7075200b41d380b5016635542648135005e0e5c4f3845b190a19aa4f3c4c9026e359c2bd8d7113cd2dc6281890a8d0f34dc29883aa899305041d484c91a6e2592264c14107520c84197802d074e0f740598d69026e2d741cb82c71aaa07e427e884716e214f410f84ad0cae13246b684ff13321a1c4d54b7181ee0e5c2d784ff137a26745b889a69adb13f427f89b09ad3050409b8b5d072e0e9c1d480b307a20f7401684ff1ab62b3447a88e9164e0b1c477868703f235526acc5b70c85355e23285929a9b07a429f4d338a0222024eac2d7170927364e689d49a2f28444328d15859232122a7c2c9025e153a67fc5af198521ee43d850512152fb613a8bec998715cc1588584996b15bc2d04c6387ca142c29b41a39a6e19320a0c1a30282318c45785071309318e0d181411637140427f88968123011404841a383462e440a08b1b139e05040d18b91163614045f7c4ff105d2e461648b149637050458d87db172234dc1d283d107ba2ca442389829723050458d88a2963f0cb46614b1b82822c6c58f8d37074a0f441ee8b29108e2dce27f850111492ca62d78536964f344c26681dd0a752c7e0a0896496370504566c50109fe21ca512c58503c614e22a7c44d0a9e1632505c4ff10a1215e12e83e50a7d068e0a08857034626b64b288a2919b0b0c17082bc9147233428285031145233646685071359274e28084ff113d273e41a898f8a0e213a4c1c8d50a0e26e24bcc5af0a61259627f84fd0a02227a4acca0310d714144634857805600b458d41a3963e34dc1d281a316991f6e43d850711e10ede022808c82830b1c0a083b7190a110c15f43b790d60edc1638b9102821f6c4ac89d513a6215c49885630b0202043544959876e0504163830510df13fc27e8980876f0edc435c5ab1af1218e26a8cb4908f03dc420c6251a650ede1638b9102821f6c18283b68fb716cc1378534860b09b46ab40818c0218dc1638b590576048416b813f060a020412e822c876f0edc3cbc4410f1f280c28189a4888313fc27e89a0876f05045c882c708820edc3b7cd7314210ede1db86f59ada21921dbc3b70d7335d44a843b7876e359a220c4410caf13fc27e89ae888305045c884411abd14d6114822d0a7e06e4065808c88831a241638441076f14d412e8657076d110616382bf02421102344c4ff09fa248232bc1a50451110632b85630881195e27f88f488831e946ac41418882050413685ab040614f41d28023005a0cbc199c3b919050506220820302820cca326c3a50a630f441ee85368283080c2208531028207e42c38d5d19ea19344e98985138a1e3c4e783b912ca0f9c5128b8a8c9b193427f89868c9b13fc1cb898913061dbc68d83b90d0625643518b8a8a6316bc199c6b916e6087c255832f197a0e941e88536828311042ad820304022e4432b8689028226e443780f70666317c2218a0b143634543cb433394161f6c2c38d5d077225e419983e7159a103a0a0c4410cae1a242ad820304022e440a08c5f0d72110c298898f10e2158c42085810d5218dc5b9825d1a2a0c02298c26d0a6114d607b862517a914c629e83a5065e0c8425681a5076f03dc3128d4e8283110432b868904062e4416383970b0e16cc6ae8cf50282210437a8871109e218c43585630b021a8435486210c9a195431b83b9108e0edc26b83e704ba14d42988b29164e164418043b980fe30a425484af065e071401843b790c6211c19983e707721024040854b0462069413f41418406161c6ae8cf517de0edc10f84ab0aaa050422643b797de357467a8c630283048407b8cff0ac603dc2c086a10bf219540a083b7081d33fe50b85651a61318e226832d074a0f446a64bef81ee26ec4d28c63090211944c8468997221a2448a498f84de2dca344c9170ac6241c47888390d1204843d2c5810d421a9c2fc8671027e0ed42434689922e335416b88fb1a2e11943d246578882156c6b4865718be110c27f86888d7333d4689802d043e14f41d24689840608046bd83971aee097410f8d1303f21ae449389bd136a346c5f786888d731ae449189b70ac62f5235cc1f90aca263c2868d1b0cee1ae468a8594931f2f54494465789fe080c2c38d5d19ea07e45c883970cae09b44c7465790a226f44da80f71a361a0c32b8b81132533d624584ab095207141908b4d0749263e4c7885319ea21324c7c0f719fe268c4db8c63090211944c74cff81ee0b1c2b28d7d0a1a346c34186890cee09dc30086b90b2a0b5c66a81210efa020467f82309afb03dc2c086a10caa2e044ca4d6989fe11046b485b31af709bc6bbc53d1a6e0e926b4c8f311ea))) (q (q (ReplayFast.packedGroup 6 0x4bc16486f491df0f6c1d248af8a4a0fb429b484d88ba16923edcb690b0117062e0850709fe22ba2e0c9850a02225a23fcacd0fb50fde1fb876e82af055c0ad80c7011d0fde16483f7040604a417a85ab1af23324292847487ef0fdc23f45478b82151a1fbc2c90dea04841fb871c8deb21345af84aa8b27156c477447f8dea0b2438e88d712fa118c2b185810d3e1a9c3518b310ce2116c2c9847f09c60ebc4c248ef891632321fbc5630b9a151c62283f68a8f1c9427f850111350fde1fb854691af25fc27f89c4918f0704257484d8922094a37ac2c908b2321437a47a587b61dfa37ac6f50e8f0cfc21746f585921164682845905921e9437a473d87b611ea398c4591a291c9e164884d057a05c40ab46f588e61bd422c82c9196212a425785550922123c20c8b5f075203ec07f810100f600c45a680ad0e621d1c39387410e6e1cf429784630a1a0e6459248bf813602940c58c248deb0b2422c8d050de9228e0518474911701ec03c815a909b055c0ad80c70315210e124820c90730aec5b285568deb116416486f50f4b0fec568812f08a20f6c33b847a8eff0c841d246f58dea1c7638e84ff0a02229a38ec8d70a0e26ea37ac5cd08b20b2438e833d067e0d0c3bf82c90ac61e9427f85010e16226c23185810d3e2cc46b886f511411e962b185810d4e19c464087248f1f2de421c471d8e3a1164164877f990a1dbe5b989828e3b1c742e6476d8af2075c24584ca8e3b1164164876d09fe140438e889a8edb1c74392c8bf0a0e266a38ec4630ac61604350869f0c42198c598859705ae14c421c8121057914c61f9854b0a611c261708cba8b9b173428084ff11391bd62ad8d13091615e45af855700f60ffc0ec86bb899e132c35cc3e106c919de0be82bc8bfb0cfc658453196fa1062101c2f5057907e617a82ba834718c418341418b5232d207acb87050500ee01d80f51a4d00ee07a83a9007634dc45140f58282157422a80f50b5e317c01d81a3114503d60a084550aba32e401d80f5122a241c4788b7100760504568883911e211541fd844d0242068c2d589170ac61e9207ac141007611542ae80f50b56068c62f88a281eb00ec0a08ad108aa0fec22681211aba07e4101876f08aa0fec2268ad10dea1e3c10786b9024214c4077882d0ac61e943bf80f48a6304f469888ef0bf5080e0a0803b15a211546ae83fb089a048445181f988aa01fc0fc8321067e0d0c1d2876d0062028c5898531058e080a298c1f9067e1db4190807f068600c424883fb0aba155c2b089830b9a14c44928507111514c64e787a50a6226ea2e6c9a50a0e231a0fcc07f1a6e0e9405781f90d0e12ba298c5630b021a8435485f90c6e04fc183821b0e3a03d2264c52f0a7507e61dc8030807707e46b4803a892f118c6a441f982821154568803b07f611346a28979074900ee01d81f9075234dc32b41f9807607e42648d5a877312442544253857e0af4129820c83f300ec1d381f90b5614c20fcc4fd0076125c0a081f907520c841968459083203ac017832f005a0e5c27f83b90b9a17f42b1872519ea26c22fec4ff0b02353c35081a50c42198c25682811ada26642a584368b9b13fc4d484410ac6236c25643b99a6e274a0fcc3a9005a00bc1d383dd07a234ec5ae81f9058e0e5c27f8d5f10a62c9c1dc884d10861c245c54497807634ec0a083a7075200b4196801d005e0f741e884970b0e14da24bc137164107e61d4802f074e02d4106802d016635542c481a312c900ee0a0855d08aa32e40a083fb08aa11340908d5d15a2125c01d8b731416157462f85ab0d760b1c1cb85cd0bfa17dc33b8b3109fe26f44da850d03f1248e24881b1095523be2a28d0e91b716040d28d2a8077125c01d814108aa2b446ae855d072e13fc280882f058e317c35d85ab109a1c9442985810e131434350869f0d022cc40fccd1b194a07e46bb403b892e1c2401d42038366080c1174709828211546ae855d09fe1404384891f10fe317c35d85ab0e4a24a42c089230d3e2cc46b8846512351c2628084ff02820fec22a844d0242236c0d18709113a16ac07a88a691b713fc0a084551aba157462f86bb0b561c941fd8455089a048462585cc8e4b158c2b289b6807705041fd8455089a358c24b812100751aee68981b319e9173609e80eb08322ccc1a18321169a02fe24881b3095500ee2ae84ff0a022b3446d88eb18be16ac47a85630e4a17342c085630d421a7c35385f9166219c409f813d1a061654243803b017d1736285850d145223ba07ac5630b021a8435386a90bf219c431b813d027e1204243830301ea02fe1e08469017e173224bc49712c91a2617882ba892f195c0a0868908aa157462f85ab1ada110427e84551aba2b446af856308aa157416383fb00fe1aec2bc8c8f0aae0e9424b80af014600c458986871ad608c235dc2c70d760aec04082d70d7a2f24435c4ff13191aee1cb81f909fe158c52289aa8d0f11541fd866b809a1996024841888b7118c33286b708760cce5c4812118e105060a0833308b626141d48321065e140c25489ca8ccf15642b985568b7b199c106453d8b7a15fa22dc141099221bc199c141066616ac343845b02820ccc2d58d7d1145116e22d8141066616ac343445b82820ccc2d583a70a7a09b44b24333828235a4199440b81e6102a199cd2f0666) (ReplayFast.packedGroup 6 0xb5c5b7413f99e21b62027c577009e04fc05780ab08f6017c57f80831a19013e041813f015e02ac23d809d00ba013c0c58ade809f04fc678804f0fc6004c2b085790fa612ec3dc43b599e21e6209fc04f002615cc2bb8196809f020c02787510106013c35f801308ca15dc3b1404f8d7e013c2bb841a809f15ec02784550859043e42b8486809f1afc2b080130b021aa431b83070d4e19c424380c5009e0c0c11c816b0782154c22e86a10bf2153422681210896043c05780230baa0e9437e86e9076a04fa37ec55308ba3172374c2d708ba2ff437e84650dd11536624854c8eab0314183473788ae272a38ac12f0dd70b2415e46bf8d7e004a366cbcf165d0e5e1cb84f28d8315ec21646bf8ac231a22a6cc5d0d7d12e622a8cb88837004c3d7846508c61e4a041c2ad0105065e3f184650f3104ee2d9826f0a7d004e3ca80130f6e33fc3de856700be01742678d6b02760b5c15687d10ea9004e67f87bd00ba016c0cb82ad021e1d543b58b2f0d421aa432a8637002613543d987890aa2069e62d82a48027065c67f87bd0d9a2cbc35486370d421954156875505521cdc087876b013a02ac0c5801300ba016c02c830306aa0b5c07a81a503e60a9413685510e2a1e240d387b286ab046451c41978276020c02e805b053a0b5c02c81f504ba09b438a81970a0a1eca0cbc7551aa634943c4413b80ba016c2a882a28107017402c827303e9004e67f87bd0ace017c02e85810d3e2cc400987b7099a142c6b582d70105004e67f842d0f7a159c2c0869f0c461a8432a8013021e1dac55c805f00b6135425a84b70f662b3c21184250f120fcc1fc845d197a1e8422a844a8107338c2ca87c0802733fc3de80131ada1eda009cab9002628f425d8cff0f7a017402d82a505ae2ad44bc87c0802733fc3de8ab90156027402f805b0aee1f0456382ad03162b0467f87bd157215dc3e08ac705521cdc05780ab08f6154c21686cd0ace15f435085f90d3e1b0402784b909760d4c1aa8b370c06090c0b5841b08d615340cb87a104f6072c5688455089a181c30486eb0242004c2ec80ef010604ea563c05f00ba016c564829d0976343a55cc05b00ba2ae45634d8188aa163255cc05b00ba02ac04e82ad03162ae22e2c5c500cd35f62d58cc89aef14646394d718b6609bc29c47898f2a12a4198833f16c61e226b6c05f00ba1334671850b0f822cdc16b8d6b80ba016c696c579054931461638c50963b2c742564ba9859a34b25b4c5ab16d12df61658b7c970f115c5c340fd85a603f20ccc2c703312ade05e8ab696eb014c5d4406586fe00e4032421b807e2dd20d1c21b043a068a38dc2d10e35357e5058ad29a5712a44918c28868f012c1a34d1581a62f0a3e1c7c30afd1c66077871898b3149462c4ba7849e327a177c2ef05da02da396c48b0e5902b605682d3167606fc5d3828c98ff01ec03c8d2a984f01ec03f84508e0f0a840ef82a4815b248c2ad870705aa06ec13683051a2612bc255823100fa1544247848d008e022468a8c27015a008463f4d5b8af2075c35d4d4d891e0cf42544d49895e12ac24783469a8b0d0c4634d158b6634522a3c6a10a8e17023b3cd130916075c26781c117e9133e2bc84ce8e0f156c16483f7091a12a425581c1036210c422c833d197222fc63f8707021e141c3b34c7f88b231fc0184d3b82e2054a69ac49109552f1e018812b0579286650c8bc68667118c19940f985a605740ac80f91a6934e628b84f49a6b01ec0184d3180f601f415f4d2f8b120572465c8cb0a7534ae04d80a51a7132ee03f8cba9a53162429c4d27831a1332227c47b089d346607580f49a2f092412784f492cb027c4b24d1598c6232c29c4d0f85ae2cda67cc04d095133d6283899e99770c840184cb58ac62d9a196c32d07452dc604f8b70994b1cf422844c984b614ba056cb4d00620fc405684c89887115c201812d1886323e47784509887115c621844d074a04b45a64c7f81f604ac3934c638a7e318c29c4c718956123c248828d01f200c2465c0a1014614ba45cc8cb1186117c45c4c6387ae0fc2625c3d507e125e62b189788623158c188406380aa018a623c3e7090d31164d4839913e11ebe3e087af08be1e72070c0e10aad310e22b844a981f06543054bc78aca279258ac2d5040e2c545c4c207091a13e427a83dd19f20e8a171c2e3181d1c1e0878706970f04bc22844218ad610825bec2b317392de617a8ad296e706bc1434b71814611f25b4c2f70a4e168a5afc50311352cd628188a68d9f023c0ac4597892a1b3a210c62316620fe423584210b2e042c67d4b3388d60cce350869f0cc62cc41998438964b19544ac4b21824225aa589c2ad159b16cc5e346b79792310c35b41af835e06f4018435f8af2075c24a835f099d291646785011421282e2d5851f16d614e4606853691ab141427e88d493cf09d41f7853a931711ac4c549d38b5231fc4e9847487ef0fdc4d647b98f7212024e9c5a90cc20f8c63f49cf87b611d2359c05f0d65272e0978726938b117c24049b78a7e07ac1ca49b586520db24d5c4a909560e3c6a64983814611ea4bccb350b0125ae2b38c4692cb02cc1f845a78b5a11d42d349598cda1ad44ac41c787b60e9a07ec0fd038e0a324acc56b08ca318a478c157008e056a37ac45719090fde67f83f68ad315a44b543f787ee)) (q (ReplayFast.packedGroup 6 0x3c400f813900f2294c56f82150e0100f601e80bb80f201f465580f8807b0ecc01480a50176009400b807d02061cec01e84d50fc61cfa1d9c029014a009400b8ac10766040c01e43b3970603e201ec7350dbe1cac3a183990dc900a613e80a5004a005c36486c3005204dc08186e50d8e00a40778017004a09f409b8103014a1b9409c807909ca2aa45298215076619ec28485d30d0a047c51085eb03da07bc3108279007919ee09c807914a6085405d84d5093e19ec55081df1545139607784e48d8f02ec03e86cb0d8e0e6436b8ac10da11b9603f807900f62aac56a4029814a01e403d802915821b9c0a986e50df11b9e13e80a5004a005c36a8102805309f405280290dab2ba407c402980fa1bbc01487e309fa1be2368c6d10fc6135436a46c98d9209f4052807900f6005c012810702a603c405d807f00fa1b9c60b87e30de6158c4208d4f093e1e32379c0bb0fb213543e746e780f6029413e8079002e0094083815301e21b2405d884110de1e42364c0bb04fa029403c807b002e0094083815301e21b2403d827d00f2005c012810702a603c456086e710821e42373c27d002e0094083807900f6054c07884e58dce139409c46e780fe01e403d8aab153d1b2642086e6814b029404d818b0f0603e2227c07900fa3042145c017004e113a082c2d5196503e636286c9051500a605d86f309aa1bba00fc6c3003e01e40148025002e009c082810708ae03e2227c26d039102a605480a500fe01ec22747df8b0e162463f4723880a199a26fc26d0a7102ee56f8cff0e461f7c67f8aa50e4500d601a84df017619f42e547df99fe1f7a513c37b144d2c6605480a515ff1b0c23a4aeb815201f403d82c1159e132469482be8fbf2b0428087de95d30b546124adf80fa01ec5ac4ad1872212ba250ca5509422982567c07d00f60bd41604ac980fe01f427c422b84da08aa31ec07d00f60b1415f405780ae18f434b4ac7806204cc15e4ac3891a00b41038c55180a2d641ee813307452b0603e807f180909ee10382c7033208bc064808c81db09ec0768280957b033464d4ab988922cfa55ac191039d2a9e0ce87928dcb13fc3724a738a4e14e251ec3ef0a7d215e28c85a98b522ca442b85388b5b157416a8c2a85d716b416682eb0625006e00d8be494470f8c5d349cb87c60f6c618467782f219da13cc279050122862ae8d8090af05046068660909b118c68147e3892634e23ebc45908310a1e15482868fa7145c61847c180fa095468a47bd8486074210bc3cd163102ee05d806683e30f4c1b54185855a075c0f8403d954e2a8401e8217030a2ada3dcc48d1a2e2fca3dbc3d10efd1ece03a807314e51ebe25386588f531fdc3fa84650ffd1e96066818a8ecf0f64193836c8e5b12d4669860f0cfa136a393cc3f06b21c3e00680110c191c2e280850e8b7f0cbc228844d0f4a12b2225c3cf0a2909a6166826904510a2e67f88a50516223426c84d7113e2284191ccb10916356c6a687668517227422585bf0e1633fc45288990fce21fc59786a90c6e1a9c33885ed0d421954145887306de337c1818307112e08e438789c51136115420c80eb023e00dc060832300cd1c3e2df844b0e161554254849f113d1c2e67f88a511321f9c14588730ace353c07580f301de225c417845908320fec44e87271642226a2dfc44b0e161c3c13985b30b7e227c2ad84a918f214fc2aa855107da0fbc16182e3107116fe67f88a509aa228415681d70af20b8414f444b99fe229422588a109aa227c19f8897066222642df8b6288971cb4385870f0af2075c225889b0f5e229c5b5851f15a6279c266817d05f61ea23d7c89919fe2294210869f165d112e2bc855d19fe22941fd84550896155a396c3310e5a225a3d4c361016d1cb644c8cff114a1c2c3878d5f0412229a1f4c3bd07d1196602681c885170a2c45285730cb10a2e154872d05162282396c2a90abe1c2c387857903ae0a8c396889f09b222341af8b49035e03942ab8493135919661558b7a85171c2c387856509aa135c44f888d037e314c143828b095612bc491858b01d630a419f80df112e0cbc32c889a88df04043eb444b89261554197846f0896358c65e8d3c88df122c44f84d9111a15440bc87a90e161c3c28f846f13ce2da405b47a98916227c26c888d08f614841b08d3c865f15542268451065e23ba3d0c49309951e76165879c854f0a9c144479d854e0a1a3cac2cd04de16cc18a4793809a32ea104cd0916ed0546104820107ed053e0a8814e8f1303141f44149829204d23b5c05117b11c2603e8251016d1bf61e2831d06ad1ba61c28c028db305a45ee43938726033c62546bf95d62ba420e8abc8a9b123427a441b8a3214e21dac51909e90c2622a8a22834f1574615419785ae213209fc0c100cd046635382d70ce2169422e8480809f16ac2d24015956a005408c804f19ca004c09f8b2f0d5218dc02e805b055a069c3b1413f965e1a7c598805d00b633ec5e44119802a013c08c80ab00ba008438441198f3a017402d875116ee1aa4152863718b500561da8015027e02bc055847b009e004c67881970836046402e805b19ca0c24152411980b6046220dc0ab013a016c0c5811999ee2ab408c8ac2802b008400a8107020602bc055847b009e33c43f180ab00ba016c0108ad10e121ea43b082a50842) (q (ReplayFast.packedGroup 6 0x25c131820c812f295c1218a5f0bca091453680970f2229a204bca57047a29641228a6d09de2994270824314be0ae452885e500420dc4533809701b210d434b85f50c960e741cd831d0e5a0ec22f2ca57048a29b41ee8a6507c2298c18e83e314d200841b88a67047a29641218a5f012e036415c8a510d2e17c45df87890e7d0dc61228a6d001e0f5c34e43678b421544279431b82d60a4452f4247896a09140e6860f0ca619fc18d41738f7a02da06dc245083a12ec06d415f849e2f0a007c15f001e091c533816f870629aa007c24714ce003c1e0865114d1057e50f816f14c602cc04f838d06e20d92007ca53048e299c061817310ae295c0af800f02da05c450f8a5114be01cc1218bac8187030c3f54173896205bc5318173143e0e340b78a630166027c1b38371803a01b20b9c4b102de298c0af80b306e217941b38c87063e2994530807702e50dc642b837114ad1796258816f14c6057c1c38a6100721dac03b888a82e700e43b5416f82de294c1238a67077e215c52b800f02da05cc0b88a1f14a229a452f80c3083a1a52123c2470fd5143e0668a52848f29ac28780c114b6091c2998a6c8a1f179442b8a5702be143c53184b706f61c9c1b8c24306e2297a287c85714ae17940af850f14ca01dc1c4824714da0dc452f82430d2612c464e45e58ca229a41e58a63078e1792445c76714c9215e0af8a53019a05b40b98171143e29445348a5f048e01cc5368a5d03c6077c5358a5b14aa030411c80370dde215a437c389190d1bbe1c186ee90af299c42b8a6306f60f2c3b54857898a0e240f8484181821fae52980cd143d1f6611d82608e5b30ec53146f3851e297a377c3c10ed519460b98a52848f1904535824714ae091425a8a5302e605c45348a5f0b220744307867f0a25091e123816f949e05bc5294641879a0f0c1e48a6314ce1796532850f871206321adc41d06b5091e1b882468083010450f42478082091c03986ef14a1091e50f8a5f048e057c52e8a5303c6077c0b98a5b14d6295453480c1006e0f3c2c88cc50ed619a41bd83810706144c5318a6114ce12c423b44a183c629721b8c17114a50a6602f801f016e324c1198257049a296452b8a5b032a0a640e6860f0cfe3024273850f14c90c6e12283bb07be0f4c1ec851314d2299c532838301861b2423483ea83df0f841b641e586f612dc51641cf83ca1c2c52d40cd801e01060f38a5c801f128400785e514c5003e1b88a69008229842508a5714d6007c0668059096e0dcc18d83cb06b2190c5df8b9b0ca2181452c8255001e293c0b78bf71a2a0f745338a6503de296c06283ac801f295c53584b7008229841b9831b06e229a41e583590c862e6c3208b51039e003c36c44a1808229b45308a6b14ae033437984a106de0dcc1be8a631802299a379ca6b019a00fc64d8b45071a299c3798a6289432954250872c8d730dbc1c08367063e29822f2c38d16aa007435c4299803e12dc25a8a63174229b206dc1cd0bca036a11aca4f0532297a108c23504211f3e5cf80668f7b034452947a594ca1d9c53147a186f629aa3c8c17d0b611b5636a8a548f1b0efc1de83c10786298c5328a6914da01fc3b38a230d8e296a34ec237047a296c5f58a588b63167c23d438b864e0e2a1c9c1fd19210a5652e8295149d0dc602c80cd008205cc53087a50b620e4c5318a6706360efc1b88a6b003e1bcc1f180b70466095412c8a590d3a295a2d8c38d180e16c4217478986ee29aa39fc3590e7712dc5354735819a325c50f8701006e1cae06180668de70104530831b14da0c6452d81eb0de507be0f78a5c8e170c64535470186f20dc450f804114c114be12a83dd09de14bc1d283a70b5600bc2218c5f04190846108825e8df30a5452e46f38966298425083731916356426d46ef82da294a147c28f14b9183602a85df0c1a192c008839c8d6301d435846e789760f345df860906b2004408846e5818a09141bc82168dbf01d403986d794b20ae4528450f87b2017c25a823719262964302860f0cfe143c2708d628dab07b452e46d194ce12c411b86cb175a0efc1e183c114c629b453486c714a51b2e000800b17251b1e0b983df00be29ac00f85230d8e02da364c077077a2eb2363ca6b019a287c2628a5709621b1c52f8b0714c21ef45cf8c328d8f0f7c339c59f17fd187e0b38175149d185e2c7847a863308ec062831904be12cc1df86170d1e1c2a30bc23b018a0c6412f84b306ee19cc28284da863312cc1bb823b018a0efc30d86170c3e2efc31c865319160d6c5dc851307d60c6418e846509c229944778a688cf7296c11d80c506f2085c52b867b0d0b077c52e467b94b629ac1bc823b077e031452a803700ce170c2e586390ca62ee427f878884eb09d429f80cf03ed15a62b487eb0a0e202a2e9c505166915a628285030fcd0d1616383448a23140c45243e981862edc1d64109809604221d6c3ad07d10a2e145822e8a1305dc074424184821442272c5710767145c3d0434596b205dc15d430d840e08b210ac0d3061a05cc0c541398a06256a082c56b0ad104062828503111903e6592840881e30de41b88a468177320c1a240a5995e33c442b40278202009a01ec1d703e9009e16984591115005e00b802703920a2c082402980fa01ec160401f8176029436a80a5005200f4361863d0dbe) (ReplayFast.packedGroup 6 0x3a452b8055149e05840368a63012e0364016800f016a096c12a8a5f14b2024c1b8812707960f142198a6914ca0eac296861080af015c52d884103fd015e02b80b500da298c0748a5700aa293c0b080d9001e092452c819501b6074c53486070bde30b4093405780da298c0748a570976015452780d90042009400781ff0172030c05b8a6707aa0f44534805714c907fe0368a63079a01545278161012e01cc07481ff14ad0b760368a6300aa293c06c8021004a003c05c80c3016e299c1ea83d114d22f1453240e980da298c02a8a4f01b20084012800f01d202e4061884114ce296c1258be702be2fcc1e88a6d14d2299453584b3178903a616e8055149e0584039806d14c6025c0748a6d14ba079c5358a1f09662e621b6c3d508e903a60398055149e058404b805302420b7404c8b5100da298c06c800f0db203a4534840307c611d216ec06d14c60084012800f079a0efc5368a6704b23454529412380aa293c039816101b2025c02985dd0c56175c2f782dd06da048a1b8c055149e01cc0b080d9012e014c2ee862b0bae17bc6098b9706db04dc17f818714a50d2e1dd83bf0a29038e15c8a5880db01545278053012e00b407183bb07be0f641e98a6914ca299c0b480770186177c329806d06d20dbc1c383ad14c101b607183df14d2015452783bb02d20f4c53380c301b2025c1ec8a6500ee186402985df0ca6177433483e114da028c00c84b106c201b450f8a6b07060fac232851281c700b40718364842f00140e540e380aa293c071809502d205845348a5101ce085c1a58a56824b0494536434b812e00b40078a1d06da12c425f81d114da183c33f86170a25038e0718a5f06de025c0168021004a0e341b68a1f09620e245298a67047e030c3c6834a81c70dbc02a8a4f012e00b4010816706da12c41c68a1f0712294c533878d0186038c1a5c29914ae131429d42998d961a4a071c055149e014c04b802d0532092c126824914ae297c52c816700ea038c2ec80c31846299a14cc021004a003c0b9421780aa293c0168a1d02d205845348a5314a2111c260836c83f7128452b40e38c122eec30240938be218240ca81ca80ab01540498a6d04aa096c07182c0812701540498a5b01c6093412482c08127024c53181fb14ae015405a802d03aa0db2049c1fb14ae143c50f805101c6294402a825714be094452c884101260284039809701b2003c1e685dd1746187409b821705fe060c529421790821f620fdc8410126038c5288073042e29a41e781fb143e19444208cd90da9085e04b821707860f341e4857514ce298c53284b10dd20e2c5308a1f14d630cc2e18ba503a1085e42087eb03f7024c0718a5100e6025c02a80b5005a07ec53181ff89761a4a0fdc36d06ca12c41b78bac8127015405a80a101c6294404b8021004a024c04a816502c629a45298a5f1686033412b8a6d143e295c0fd8a630f42085a0fdc00f024b0a64535405580aa297c1488a5c80ab038c52880d9024a17942f9805507c60f741b840558bca17cc092844b01c629440b182d70df2295c03980e5012e00ac0078a1d00aa12c425f8a6303fe296466b81fb09c213bc5348a65079610d430641ff82c6025c06c802d032a1ac43028127078a181c2198a6517560eac27081fe83f7335c294847a80ab17942f981250896038c52881630df2295c06c802d0c260d2c02a8a650d2230545a34055805a04941a581ef14c6112c0718a5100e6025c0b186f914ae015407286130bbe192c2ee861505ae00ac18e839d19ae29640ca81fb0a02182a1cec055001e2874270839d08661a542ab84ed0c911a562cd847c8697049422580e314a21be452b802d0c2617942f980d914d20d2c52883a50d23015427084ef0c93303c52c46138c2629a41e581ef14c5184e00781ef14c6184c1e28a648c2723bc28c847a8bcb049422580e314a2058c37c8a5700aa01cc0728097143a02642f283bf077a298c53284bf0ecd179609280e314a2058c03980970df2295c02a844b01320094010800f077614561cd80b688970084012800f0172030c05b83d714cd04960718a5102c60b5c37c8a57012e036401080250056003c53685150172030c05b8a6707a60f541e88a6314d2299425d8591086a0494348864908961a342708cd714b104960618a6707aa29a41e88a65086a17cc092813716ae294a28aca6d0a2a038c5288073012e058c37c8a5700aa15d42ee86690bca29a43098651896a29aa309c591012e112c27086128bcb15d40168c1d14c61be452b84bb01c62944039809702c61a4a2bac3cd07921e9228aca6d0df2295c02a80e3001e12c432885750c2614541dd83cf0bc9145627084b114da29440b18073012e177404c86690be614542c88a691396058c06c800f182a11f2309c0e314a2058c16b86f914ae015404b802b0c2519462588a6d01c629440b182d70df2295c02a80e5012e00ac50e85570926184e66b8a59032a184c0ff84e714ca1ac401683bb0749184e039809701b2184c5d585f30bae049c1e683c90866298c5ae8a648c7f0f340e78a1f06f218fc263c4b314d5130626084c70aad17d600786d90bcb11ec534439b992e294a04bc0970942296c11c86f286e329a41a5c69714c9090e0898b530df908f666a834b0581025e1198021004a00ac0078a57046e08f452d8a590bca))))) (q (q (q (ReplayFast.packedGroup 6 0x96453680551082143c50f8a6b0d0a29540c9821109c2139c30d8a650b8e1edc6198a608043066c02a850f143e000c1288a5904b229b411980b5014e01740068a6509ce015c6198a61009a00c418f832514c613ec1bd84b303aa25da001c05d001e000c5338baf14ca008406d8a628043000c533805d001e0f4c01040db8006299c02e800f01b629a41ea8021804202da06dc00314ce017453580550a1e287c007801f016e0f5c53684b304761a6c020c0e914b9000e02e805504ba143c50f800f14d6007c1c180b70082298c18c8a6d07c60f745348a6501b60a5420e82430dfa000c32285cb00d903a618d8169149d015602a8a5a80db0de4395405594d607ec02a801f001e12d425b8a6d14c6093c359405580aa143c50f805f14c60dec02e8a5700da03a452a81e914b903a655a80370f9d015602a8a6d003e143c50f800f0222048c52b84cd048a03a45f480b714b201b412680750c0a297c304815f0126293c0b386410531057e2878a1f070229845838641185e29a2091c111003e003c5f3815f14c6077452a806d0245057e006836306c2057c01981d91699057e2878a1f0496007c007868b14ce0e0c39585c90b6e1374096c57b085d044608881fa8247143c50f837b006e0eec61b806714ca170c1ed863b14d20d6c14a411180aa29b42878a1f001e09140748be914b201b43028ba50b86044453183cd018504462878a1f0d72143c50f806700722ef453040e9848a007c2878a1f001e02d41dd806d0186298c34583df07b2299c5348a6507061b24123816502d6065452880e314bd030e1bd85b480ab007c2878a1f001e01541278a67016e030c1dd83e107ba298c5328bdf0c862e6c61b803714aa077452b850f03ca287a073c031063e0c9c5308a6506fa0eb206cc117149d010652d884107c20f645368a650082066c0d08a55192a2962020c3d914ca0f7c53483e114da210400680db00820e0c06c40db82d205ac11a40d980a201dc11d83bb1a421dac1d88033063e2d32066cb0702de29843b3803907d22992008cba50c7604440088c8a81330f9442086d0812f12342564093801a003c08b406d94a6210452d80c314ce003c52e830f1769015e007805d0e1229642e4861d0b8618e4028801f016e2f9c12c825714b629b452f8841079230f43ec82db0481015606a815e8043007c535400d943a00b40368a6300ae2944073800d07760f341e583c514da29a45328449075613ac2ab859b0355003604c8a57001a29a40368a63001e0084420809314b602d4127824908ea29b452c84bb0c0a191c06c402180da298c02a8a4f0132295c0068a6900ae29440108025012e059c5298a5f019a05cc50f8a6d01b62fc453386e514b6327c1858ccc81b7028405a8bff167e0bb40968188812f01b4531809914ae03a453680db0e76025c04c869314ad03a6074809914ae01b4531809709761a4c0368a630132295c25d850b001a29a402b8a51005a0084012800f00ea01dc3788a5914ca0f6c22483ab016e2dc427884d281d3026452b800d14d2015c528806d14c600b400780b501d201d403b8a5914ca095422483ab14da11f427884bb09a61bc2074c09914ae01545278053012e176430480e914da09545b68a5881d301b453180970976074204cc09914a5036602b8a5100da298c21984490d1a299204cc099016a02840068a6900ae29440078627025a11d204cc00d14d2015c5288055149e025c06c8021004a003c049809901d229b406d83e3016e18640b38a5f0b3e04cc5b840e981d2073c50f806d14c6128433d409981d20034534809300ae29440368a6300aa293c04b8123021a02645368a53024e299403b863e813301545278123021a03a41f2800d14d2024c0368a6300a6025c06c8021004a003c06d83e30c52026405b85c316a217d42cf85770e0e0a8452a81e303ce1cd406b41cf80da073c531412380aa293c0068a690126025c06c812316ea059c379417387c619ca093c3db1571048e0068a6900ae2944016807714ca0f6c22483a281d300345348021004a299c5f88a5281270084012800f0172030c05b83d514cd00360498a57001a095c02a8a4f02d201b4531841d00ae294404b80d901d2186403a80e281d301b4531844b01d100360498a5700da298c0108025001e003405c80c31082299c52d815f049603a653684c705b9003652f800d00da298c06c8055149e05a420e80970c32036c53682a10aee16443cf400d80da298c06c8055149e1b642f486450126295c0b4841d012e078c0748a5b06ae2104006861881d3079c535837b143d024e0918a6d01d2296c0368a6300aa293c06c8093049a297c5ed85e30db1024e0368a63024629b425d82dd0125048e0748a5b00aa293c0b4806d14c6107404b80d9049e112c30c80db80ae294401680da81d32104049c055149e05a40368a63083a025c39d809281b701d403b8a5914ca0f7427781330755024e61f870f06b9015e049805714da0084012800f049e112c0b9805714da0154527816100e601b45318053012e0eec1ee83e307ae177c5328a6914ce191418e841d0f120d5a049ca5b012601b45318021004a003c1a58a5b01b6297c420805714da0154527816100e601b4531809701b2003c30c841d14d20f8c2d840db81262104091806d14c60084012800f0695024e420805714da) (ReplayFast.packedGroup 6 0x115450689bb13fa286c213897b08e627a41f3845f07f21214336866f0cc6197c5e98b7f0242285c65888cd1426061c19a8af8821b11540868a0d13fa049433786a3165e27a2092c9c513d10436088812509fe04342b38994821b160422a8c4509fe1054409899f0d421a9c2fc8671090210d46bd813d0e3a03bc08688f4824b115427f899f13522cac4ca41238b0e1dea086c1c30219044642984ff10e104362c5828c81d3100c20081b481cf141c28188bc81c7267428388c081bf2574283889081b7081c11540d98a0613f44cd40d7837234fa066c5190b45030e1fe8d5a81731f4c3f18b3d19b5029e2d5826514e50266695892318c230a446340958a3a302a049c9d70a0a22ca036c2d1036e0a1a034c2c70461019e0bc89ce80cb141c4cb406387f22cca02fcc530b7d0106164804080af081c3f1405586620822020cc5d170e19dc39e403982fa11ea019c20709f1008e16481a6804306ec689400f84b63282006c0df0291002e16783148013161c697400582ee34ea001c2cb054d0006529800301a2296c000823914be08dc1478a568003000c3de800100420f94001809d0a1e1e3406b4001800a295c1478000800b001452a8191183e001452a850f143e00dc00180b900ce294c0b78c96800b000c04e850f143e00340048a53192e002c2e1809914c20014307860917361914007807500ee29645538a64801f143c50f80030126293c5298c970132298405c80510bb2331402b8a69160e298c1bc8be300d90016001850f143e294c64b800b0b860264530804d0396143c50f809914c2000c04e809b001a063c002803100da0c7c531400b8002143c50f8093149e000c05c8051174a1b7c314816116da1b5a004c0010126293c36f800902c2294400585c3174a2db4071400b8006024c5278a53192e05a453480b90a1e287c032806914c21c045838a628013002452d8093149e000c05c80a30a1e287c02886290bb22e5403185c30c12001403481cd06de0d44258836b14c500263de80028003297c001800b14ae003c0118a61073601dc532800300e6294400480010126293c051850f07ca128406b80330b86178461d8a630db2049c53440338a1e287c00180b902de019a011c00300461ef452d4023801e01dc532807514b2000c1cd825d000602e4051850f143a0f9406b8a5d052e008c2e4861d04c2097c17f820f030e2c3439b84f1065a155a011c50f0132287a007c093149e059c00180b90a1e287c02886290b860084007809914c100861cd8002801f024c52781670a1e287c00180b9013a026c0068a1d14ba0a5c0078a55006e05bc3b5400f83360e4a005c093149e297c0b380030172028c2878a1f14a6325c0688a5b0072298461d8a6306f20084000800b183e04fa001c02314c6000c00783df008229a2007c02314c6000c0498a4f02ce297c019800f02c2294403d805f02d229a45a1812480070254533803300aa000c52b82370a1e287c42080a714c200e601c837f01321dac2e1800b174a072a053c0cd14b201f4019802314c6017c02a800314ae08dc2878a1f10820144007831f014e176403b8a6507b202dc12a8a6d018612c4365836f0319030e0018a570ca21bc2053c02314c6029c1b280a70046298c1ec8a6500ee0da425880c2819b025453380330046298c02a800314ae08dc2878a1f1082014403a81950d6232a42ec84b10c2a171c04c8a61063e029c6438ccf14ca337453640a78a1e287c04a8a670b8e02645308023070e298a04cc03906fe1caa04ac0330046298c02f80550006295c11b850f143e2104028800f07a60254535801f016e095452c80750132176435885c7096230cc23b8a60813302540118a6300be0f4c0078a6b003e02dc12d8a5f02c6187c52840958132008c53180cd012a2994536802314c60f4c007805f013203640538c9314b2139c0018a570066015411b85b881b3025453280770186008c5318099019b12c40f840c3806601540018a57046e210434940a794be0f4c007816b14d2301c569847a8133008c1c48a62812b008c531886f0006328c011818d14c500ce0118a6300be003c3208a6d006629a41e083c714ce29941c48baf0a46321a019c64114da008c5318055160e29840198a670712294c3638c9c8067143c50f80950046298c02a800314ae0ef41bf8a6501321d9a011c033012a008a02bc00d001e043406c40338006295c39d850f143e015411b8841018629aa011c0550006295c11b850f143e210452e8023096229ac061869b079629945348a530066299c5a08127087e08540ad8626804701540018a57046e21040118a6d09760f343788692804700cc53380550006295c11b850f143e003c53583d7096e1bc434d869914ca29a4529802314b218145d285c3186629841c783f080471f04277802311dd00ce02a800314ae08dc2878a1f10820de41df873b0b69008602885d90ed6182410b400380aa09742878a1f00060964536805714ce008433d8a62804300cc001805500ae299c1288a591082143c50f8a6b0706036c0ea8a55190e0082019c00304b229b402a805714ce0f0c1288a5900ea095c52f8233014e0174420850f143e0dbc06d8a5503361c2c5318a6b006629a40ed80cc8067143c50f8051001a05ac37786290066193c07340db806e019c2e4861d0421015e001825114b2)) (q (ReplayFast.packedGroup 6 0x44e26d885d103219e407780ed0bc2044c08d41af96ee1a7c3118b310ac615e40eb83b30af60c9c0d7842d0aba079c1628d2d0aae0d3e0ba8ab2858b158c5988623035e075c2bc8d3d069e34b4210810b02ea1094211845d0a960c2438c885e835f075c0e68465023b142c69e834f1a5a042c212406180c20b5c0d7857903ae0ecc62b835480c315e40eb83b306a20184696810b064a0b141aa8b2f0d4e17b408e84fd10590d461a8857903ae0ecc19282c506aa15740eb85790ace2cbc5ea86a10d3e0974310862303e60c9c0d2827f0a9634b42ab810b02ea108c1a78ab31a790b1641389e310d20b142b380ef11b50c962bc81d706490d5627e89e886a30d2c2bc81d70766273214fc3fb05fd045e015829f022e0a8a1a5c57b080e10b219ac17d016d0cb6077849f1a9d034e23585671662188c68184b301a50ca6152817519a90c9e2bc83f30aaa133c152834f0216108a192c6eb02ea0a9218ec2f50e290ba616b86b6822f0ba408b431b81f600c217fc55d0d0e2d2a162cb2f0d4e17b42b381d717aa09740f98061023a06f60858d2c835f0c0c31986a3165e278a0c7c0610239020e5a481bd00da0b142af801f0af2075c151818f01060bfc19484ce8007000c0d780dd05450c662328310835f06bc3ce423d82f605e411e82a4862b2dac58c819080cf14640668bfd0aa2019c15e418b862a0404057818a862b257c28384ff112a02bc4ba431388ba1b32187c5190a6d0c2e16b8cc084b314144474183814602cc0c140c38aaa030a009c01304b1092e009824a84af004c12b4255802609520fdc01303f507fe00981fe821f004c087400f8026003a068c01301a10c160098bec82bf004c0af40e9802603a217fc0130b2d002e009800a812b004c04a42ef80261e4a175c013158d0b8e0098c6085bb004c2d442d380261ee2168c01305dd0ad60098d14855f004c62c4099802602620cac0130329066e009819a8557004c17141af802606ba153c01318510a860098be8853b004c64c423f802608fa131c01304c50a660098c0c816f004c05b4031802600c214ac01307fd0a3e0478c548317140c27e896081570914055853682ab004c28c85ab0a6e0914657836709e630342a880cc815f09b412240ab802615dc6648c0d0b4100e6184845507f611441cf8038813b0b2463d408f80260552041c01316e5019e03384f28027020c009405d88aa31f202dc3030782031411c816b00b32ecc28385d4802b023c0a9401380260aa400a4013815602740c58cef002602bc055805d00b6339c55f80590f321074578829d19ca167423d405980b6017414e8ce505ae15843e840138026017402c81f504da1c0c283874a8027004c3ac85030e95004e3a480130ec616ac4d5874b091a13fc3ae428988ca1b32009c7510026119467886cd0ec10a1e10582be81e303c45268afd164503c651580f1149503065ea80c1023d099e17a80cc84cb27d42318a0484c301c403b8a7484bf11141ed832c84b70b1c15d425987fe106212bc55704ab100c200803084a300cc1ee8c54840b126c10284f4849f0b1c186424b80fa2c2a124c2e705860aea123c07500e22a32122c5ab083507fe0ff80bf1851090e103854c847708ec120c9af0a0e233a11dc5050a2108de46a8a44846b140c4ce406984da0b542c481bb00d108ce55b8bb10b75065e1818197090108ae010892c84370f741d14217837609b4034c4af0a7e069c03442158a8610e2108c30317a22f320ffc1ff0951083e27e808c83ff31840e284ae83f706b40dc803082132d84084413d827a17ec2fb82770cba1e3a0f8caaf06aa2b120f3c82109fa208a0f2c4fd13750766497850d1261075642988471311074e4aa84fd12ad074668e894c839f120c0a140d387f211ac20f400f81a6003a086c459021907362b58d5681e30ddc07841938056064a013c027117d06460c88ad2819b16ac06641cb855a0baa0dbc19f0f5d06262bd8188836b01c43d941a7819630e20d0c0590435066e1698c70832b0b245e341938032310a0c8cce31415063e00c86ae8313158c50c416f8b5622ba033c44900cd059612a84ef189d043e07f80fb0b2d02360b285ab19fe2454483808d11c223ec2b38b2f0d4e19c40878bd482cb241c48b816508ca23ea0b2c917120e120467f8cb51229056e2328cf2811b02346b2890b18f211fc166813b07ae041a046cc790e861d046b2890b02ca056c2d98273013228f400c808d02dd056e3a187411abe244447d850b11ca0d4415a891509ae2e2c34f815b08ba32b20b7cba908fd03466b880d1027505962d9890702ca117447d845f1202115c2a7416591f6059448383f705ce245c2b5816e82cb06240b283f68313241c36682af122905de1fd804082e70b54642416f9ae204ec28583e51a21003e1eb800e82d30cc46584165859a16cc18941638592115c097815682c30b2437a41078376344c62985db060903461eb82cd159a2e74069800e80a703440c5404b8096105c5b0810680a3014c028811c8017099c2d9800a82bf055427c415b8ada188c31684bc82930f441d14127809201140ad41258bb6132415d41118a0613fc509410d824a043427f8994821b0434088841508aa11cc0a4899f137a26a422f88130b16049c47a80ef155a061c1578ab0829313fc092412785560a22092c10d0826) (q (ReplayFast.packedGroup 6 0x2f5c15242a9813e228a09ac3450269055e0938156844f14b429580b6837f01141134115822a1424383400f99fe003c154871b037e2d221b3c1490a6d0d8e27f882a86c313d427b84990745010e13d804301b50bde2bc81d70765003e00182a9001e1b0423782f686bf025427a40ab8ba602aa0afc0310742057a1aec505105d0616361818486b70d541a943578a06141444e43558cae35ca1a9c6571421039e073899886a3140c282887e830b023c0c2434b8a06204a19cc50310490cb6097845708020e842284101932a26a422f899e81e303c401b406d80da140c2828896806f040401b41bf837e08ea165c6c50e3d0ace326845283eb140c404400f85960acc2af863d0b6609cc007858c80d701ac0fa42db994a1132078c2db01e10ca6194832d07060df451d432d94820dfc5884141980e32740a04329962e28fc1c08b0e864f115c138432587f60c5c1908450809f15dc027428b80fa01e4145822c863f035c6a4431b8a06246218bc3fb191e0c2217fc0ff01f60b8a07ecb8301f90bae281880e84c311642568b1d0772123c07f831a826316ac2d64025804a04c211ec2f30479027622b809c832700b40c9410780e60982034c069020d00a601482ea85a72b0416942f7830e2bca14ec2f905ee0a72113c2270fa90a6619f8ce884030a642d0419b867e12ba009c10300620ce400940d785aa022c06b40c980420322098c2c705760af41008131016d00f617c81310581003e01e8bf90a7e003c18b40fd81fa066a064c26d00d233a40dd8217046216ac064422985aa0bfa08fc11f04510bfe118808b1a910bf668280ac85f7318c065822c85b7289c3698a4306fa2922151c0cb076d094e2b18594800303dc00040dd8ab6129c06e41ef822e14fa0d3c1ef183a16820aec04500920572069c48b19c20c7c35d40d19a26007e49181c10061000e001801f025a248c04c80190d820cfc14a80d101f61f5a068c12d00061b0419f8b3b19d2306400f80990032248c14a80d101a605d420c858b04a5034609680030d8231b42a8833f095e007c04c85fd005a034416d82a303da07a40d342db83ba07840d3c53b03de0e52068c6c1025a000c00f833f18da1544257870707da0fbc06840c9834e0322162c9190a0e220213cc38f1831079e28d8cca83b707bc29b40c99872032446541d584fe239c2838874837b15e429181db09950376208855681a70374081804901a5062e477803a823f0edc11640d3803e12bc255834305c502ae4688507136101b64568507130101664438507124100de44a850712bd000e01b806d000602ac0764003806e01b400180ab0aee16ac069805913bd034e2bb85ab00b221aa055c5ab003e02aa02ccb2f0d4e1aa43388637032d000e0e8806d006e000c4a784d70316016406940ed8882280a069cd6f12a102ae28c80aa80db00dc26c818b00b21354001850309fa26ca02cc5770b56007c28c80cd031e14da01bc1d503ce1b0402c8a07006e276c597869f01a605dc4f5403783aa016450381e709ae07444a587b50f62218441089db006e241403680c1858a231201bcb2f0d5218dc18182db05b21a9c2f6869f0c461a84310856501de1c64076811f0182353c13c854b006e17143b5835308da107a02dc3d50a6d01660f3856509ae07540e8805912aa1f343e585810d5218dc35386710902121c02d8bd480b3079c0ea82fb00b215942c086a70d5219c431b830305ae1c540de405985f6079c0ea856509ae160435086a70bf219c417e805918ee217202ccc4900b10bf6144881885f707540e8828912710b861368198858b141c4d0425b98b61c520f3c1d50006283c500828913b9075600184d503aa079c00184d503aa096c5048829031227942c0832d0d4e21b433889c502ee27e20eac4d50006075428189a283ab136426a800303aa1bc402c85031019075626a81d10006200c49d81d50ac613540e88003065a2ddc35b883f05ae0b2438a80631285096e41489d110f6079e489806d0a0a234a0eac50511be01b444441d3840e0b5c12d405996ee1a9c2f680510d5218dc33885630902121c5ea830308d2119c06282d900b1074616182e1162506f624b8480835f027c4c1418f85fa0bec08b41858aba0fec2ab411d8aba0a54646411787da0fbc05b4113822226c2085c1d511e9034617882f3016d020e14c853680c3158c23187da807b161c29c4003810601840eb8579003e0ab413980d1030a00f401f8003022e2af45be81c8800700fc15681d70af20d7c00181170391020e0eb8579003e147c5b58ad305fa0bec26584cd092a0f7c1b289e7016d0186030810b0af2075c1d980831899042e030810b0af2075c1d98083011a13f447c410b82160184089857903ae0ecc041820e8227243c041c2a901050186030857903ae0ecc089893909fa24f2089c11300c215e40eb83b303a2042e0eb810a822701842bc81d70766074a030c57b00c210ba085cb770d3e188c59885630d6e073423282d7023901860308b770d5218dc08582d712f20c04285825d1a7a0e2429d410b96ee1a9c2f6836f0696075c19281af0216216c40b80ef037a046a085cb770d5218dc35386710bda1a84310856304fa15e40eb83b309620c0c1838c8105b6097408981e7058a0cb442c832907f634b417f810b031e07ca162c4fd1035079e42a832d1029) (ReplayFast.packedGroup 6 0xfc2468c1918a60f4466580bb002e0c2409982ee807f32fc3db8d46802f005c00584c2802f30641c78964801716ac0058bfd0a320f6c60c85370a72332c23882d2801734dc1d288ef07ba2fea004c57903ae002c265801700121574646400980160bdc24e803f0012047201fc2f70186075c00584cf08b2157401f8c1b008a0e340f94045893a06b44d6403f893a0b544d6401785ee003c24e80168017003c17b849d0016005e00b844f1359002e2aa8459021e106424a82f7093a06440058349070e34f428584fd0a0626944c883191375002e24e800981ae26b2002c053019a0124022809d059200fc026803700fa0fdc0a8800b000a157401187d708b200242a98127199a02e44da816d022e0e52002c053019a0124022809d006e0fdc0a8801d059200fc026807d085a16bc0ee87d30202045c0948005057904060ed8394801701f42d9810102a60ae4094800b022e146c29b41018b6605fc0c0827a80d716ac0ee815480a700dc1fb8c19071e00dc1fb8c19033a01f419d83f7006e042c03e819d18320a9c198848d04e6156c16b82b9056e014c285851b00d6161c22b853f146a09740df823f02a603ac070856103d2048c08085950d6a1af432a8637081e0c04162410195e222e4283810080d73064153804d091a156c0ab8c1b01c201ac04f81710d9d01ae04a8293053601aa029c5370a76161c2d981bf02b205c402940f190862f2a01bc3f7027e0b2401b80ad05fa12340aa8459190500de09f803708b210c2060c357018100de0ce83f7001e033401f801d0cb20544164807d02ba049c0b681e1006e145c66780f0806f0674066803f001e14ec0f48659065200da0f0c6a5056a31e466641dd89de0d9a0a4c31306e60e04519413f8b5e008c21540cd833a003c0e440678a3216ac6578155048a042c06a83d100ce04fc1da85510402033209fc2a108e20be45fe406782aa042c1e8824501aa003c28c814906c200bc00e8d370542072417c80430592019a067c26f059a08b413482a30ba10046350869f0cc62cc4043400798a6138424e8af518e600440038aec802331cc1ec8c1906420d9460c83850a7630646398c5300222bb41ec81dd177a31cc60c83871a4d00466398af518a6138424e8007879a2bcc0038a2f03c22b740f58ae718121a3c373836f06ee2bbc06783d107e1001e259837b09b612cc1e686790cfa18ec2e58359000e004456e81e103ba28bc09f8ae686272bdc1bd8a30861f0aa462542db963e0e8a015c02b0032072216cccff085d09ce19f827309510a26628835a84f7045c10e42758a1a0232118c1c90cb2199210ec0950a6d083e1038c5101020b5c35e8bc883f732245e941a9916203dc41b419985aa1bd20cbc26d049e036e6288c75040e0224179835f011f1264095808f03f6022c06d417b963e0ea20bac17502f6065a0c7c577019a063c085419788aa0fec16d410b8b560c3a076c0ed0329040e54384bb152d03b610582ba810f2134192843680db01245e081028037006c32c4043801e07440548043010e24844d088ed000601b44d8898d0d9a330422e80bd85ae013a036c00303a202a402180871242212c5e686a100da227c10e880a810f141c27f804303a202a404380bd0216277c08880ed05ea0c4c027410b800602a418b819906fa314205ec951110e02bc4aa4087815207440218003017a2f34354863702160b8404388648217010c05488c5051222d205ec93912a2221c4a58c5108ca1502043c00300d9010e00785030006074405484fd008626b4492884f00da26ec2d58577017a2642036c2c70ac62f341088d1f0d420b5c12e85f919aa08c40908d50808701b4085850503a2140c00180a900860c5c043835c821713f413d8274817b065c597408786a22f3435486370d4218842fc83710506050c1088307035202f404382d90b9d01b6007850300da0c7c10784fd108e2612036c503015201b408582f518a20c5a18fc4fd109d0c5e13380aa80db140c00180a90ac62f3428286a10c421954036831685c331444ea819880db0c7c170806d01ee0a0c251840c863f0b8413a431783a220ec4178c5103320b5c12e853c843b17e4077821d028509ee021808c84eb14142818872838712741aa415b88aa0c5a07ec1c301f900e615c8038826b15ac0ad4043840e09ec02380430032017409a8c7484c300cc12883a281cf039c2828b5e83ef0b5419340a984ea07dc18f80a905aa1b0419f802704c102a618f819b095e02a42bb831f06820cc413a800318a612ac69a85550726156c0c98457184e0da2054c31f06820cc413a80030956314c69a85510726156c0c9845701520da218fc37f04ea16ac1c585ad063d092e154824a87170e2c1fb82748727151c2c1438b86fe099e2bb826686ff09d42bd80ac86fb0b5c12e8b04864b142c1cb41978d5218dc3538671134a065c492427584ea066c09642ff88aa0ab6099832483cf123427c81e70a9909d613a8c53019109d6629800f0006170423f837f06fa14044c742738aaa0bfc3eb41f784ea09cc1568ad103ed09d613982ad0b6609d4631417b82f60c2219dc341067606521c4c00f08fd0e0e1eb85da86ff03dc3128c350af90df65f7883486f314642a642c385860b9c03343718fce03bc439404784f6011c06d436b881217021b4c2e304ad0cbe2c3832e868b)))) (q (q (ReplayFast.packedGroup 6 0x5609580190146333400a400d82c20124158807300ee01c456c8a9102520032024c03b07ee0514105857302c215640378b1f09e2199c07080490809051615882c9057e01c403a8a8b028a2b820a5c7050a0e1d320a3c2b115b103f60a68c8480bf1f342818786807703f402f8199007615640a3814b02a615cc16d4153807601c403a8ccd14f1052e15c820702a633341d34147833203f46288d6881fb00ec0388077020e0b54642814714f9017e01d805f01fa041a047c2b11521017e0cc803b00be023c6b440fd829605ca047c06f040e094404781b480bf01bc1d3824f040e06d409482628077060401d805f0ef213f463a878080bf13fc2818c750f8900ee2d785ad011601cc03b8075162a03f401d8ad70446088402f8d48830316bc0a682d50ab216320bfc17f030233f43d5807716561e6a0c0ccfd0f7d05fe67e801e80ab1bc4039807100ea01540c08a7115022a0c29784b315110156378817f00e601c403a8a77151e14bc02a418180e212d425b8a9909de091a0bfc07700e22a54542401f803e1c840bcc5070f09007e3c284ff0a061f7400f87c682e325ac0908c7482db312436e40a18142027c0f741658a0627d20afc4f5043613e20aec577058e080c17a81f91af205e412585a28293056435f821315c62b9420e8aba807705cc01d8457038d04ee2a28135800615fa091c0030b05011e0a48046822b196c32a86010cda073a078c51701e1007e560801e82132b241af40c9869a0322019c033171101f60dd807c820703ac0b140bb8b5e0d3410b81bb0b5a01f2034c21f0a720e0c29f4025804235c409d826f0b661e0c05d8a3d03fe009401080bb04de16cc51e8783027635c41eb82d100d100961eb8024817735c409d83d70f061a9405d879481eb33fc069890911d6140c01c890481e315c42d78a2509c900de139803706f102b613980ac81cb31bc05640d390f2141c47540bd85ea20e45968202803f00cc00f40999a320172042c2cd04de0bec09d407d8b5e0324136805f045101560818a9c808f2c0457d8375147100a6113828e800f000c014819b0bfa31bc0e88047030e01540d28c6d092215442aa833f001e33a404c800701ea03ac01781150b0e162c09180f10d12045a02acaeb03d22bca023c0230fbe09ca014c1d10052011c40c88010b061a9c338848118ee330422e80bd104d011e02384fd05d5011e023834b195e063a023c49d0052140c40386b705ae31442b44029805231bc0fa88208053208c27f8808800f1fc40698029000e02940af403f8ade0bd401f8661054a12341a7403f8cce0bd456580e5021100a63fe80a9037600a2003c00700aa1ffa003c7ff0fe2001c21387fd00fa1fe42fe833f0f5230643fd800302b9001e3fb87ff0fde01f43fc83e702ca1ff43fa803f010a04d43fd850b05ae1434003804682cb1fbc2b18b67188d057e04684ff0fe103e60fb80c880ab1fcc3fb858f0fea1ea41fa842b00aa16bc0af87f901f20cdc3f8415f8fea256432a8b63066232c42578c190ff6048c04683e50a1a021202ac7f50ffa01f43fc80550ff6082419880031832057613a860280ab1ff403e87f90fea015465840d38a061fe201fc48b0ae212ac65885af01a6077c01f415994fe29ec20e8a6e82af33e4255415585ca33b209fc19d01e303c41064139825e080a093c755090d00ce24680330366071456183a10061046666081190b05048e29f81eb095226dc1958100805f15542538418803b00bc00e81c8823b33fc46b89c7023a22ac0578c5113920b5c4bc850b0486270c281897e823b141c4bf410f8b5614fa084c577068a3502082c51f0ed903461038b90819b06cc0e28368808b068c0a185fb0bfe09dc31a80450505030e0f38c1881770b9c13782cd027635c41eb82ab0992032c186409d8266057a04bc45904e60bf2042c4650d56073203fc3d50669017e02f853e80fb140c3f8405f871e12ba029c1a910f9001600284aa809303fc14a404798e60232022c219060d00fe2b88584803f2c540238096802f188432a801e8003000400b4039837602a2000c0010071007e140854b0815000600089710a3204e44b48243111e141c4ad4001803e0004082858f027225a467f896f015a000c422857f0d42188414180ef100900e64b684ff12b5007e0d2813912d233fc054896e802f003c4714001800225a400b8517194d00062458cd1111e005c28b83f7108a344c658895b0122021400f8963001e238c0848000803f344c658804d0ed2353400b85170a421dfc4ad896d0916156c49180d1052a0bfc2ab89670ae20e644b780031535005e3b4801709261f4c3f1818d003e2c9c65881911672320c01c8006803f005c249896918aa096200bc96d0eda13f44b4400780fe005c69b801f07520e8c60c8c53014602cc1ee81e7043a14ec10f80050b66060c0f48006803f34dc00b801f0a762f8423c82ba80531f9428387f0803f00a401f8443001606ac69b807f1aba007a014cd37002e12ac2578491197a319c02283430051011600b84ab197a34dc6298c67092212bc01f800b035601141a3828d007501162578341005100fe02484ab1a6e01fc15e85890b1600fc02240499a6e155424688ef065e0aca022c44d0806007a01fc0170a6e112412f843f00be09c411281650581005e00b8279007d005e01f8c530362) (ReplayFast.packedGroup 6 0x1fa000c001085d002e2d5852500b63082000c5ab004616ac5a78315084e0504005857b009a163c24e8187006232144508413095e04fc0f68091006a318c04f82a913a60a44000403583d22d3a018c577084e2d3c005803501ba00c40f1803e806f0b8c01e82ae806312ac1a185ab18c6026c17182ff006100d62bb800f009a2da42c585ab030e353418a842702822d3c005857b0b1e127425484af0b7a1554017866b050a1ab40f681e916b6350c01e853f02b60db4000c035008e000401b845f0292224a023c187008d00d60c38047030e000451b8b03006a0562026c055009a15bc3a340558ab612e417385ab009a0cfc2d2830f171901362ad84b9001601342de8248801701546bb8d3706f201ac22a800a80ab2b0428c82dd091a10a4254838f0215013605880b505da149c2d340218646008417b85fd009a048c35086210152069413f854b0caa32c4198836a809b122c0268c6d0645013600781050152122c2ad857902ae01343f180b91592067412b404d824603d43508655009a32c42458157011a015418c850b14520e1c5fa405589fe239a026c8fd11ee05a45b1400985be18ac00485dc809308d44fa4037806e005a020c99909fe27ca01dc8a90a0a26fa01bc03701be0bd42bb8267009e05bc11e8474806f16ac0ae4017806e27fc00b8cfd1291005e004800f120600dc4ff803b12e61eb4213881f138227c407980170bd618c4336811b060e0c0c09384870902059c11c83c10bcd00de01b8cf5118500de01b803913ed00ee67f89ff13e2000c2c186a70ce2311c4cf401781e6005a01bc503133d00c62d7857305ea35e4133823d13a5007e103809d18e90056408836310220ce424688110a0e33443f6400b8ab6341c1bc8d77056e002a006c2c9025e0fdc2468005057d002600680090d42048a004c009002a007c00680af16ee00dc09a40098012003c01d80310a0e010201dc1a5016e01c2018c0150c42003437f813b04fd002600a800d00121bc42b28134801317e40078009009200c4282803b1a260134658403b98921bb201bc5670f3d002601b84590aba005400680090592341c0634009801a218c00486f0806f007c006857b00de039401b80a88063312436d4015801e00c400a803b0bf2012637f800d0af601bc282816d00aa1ce2018c0150bf2007c006800f01ea05b4068872f02e21cca00ac03b0cc618840398077002a01d401881a5050609fc075854b00ba0124283843d0ee901561648096809301cc03b805e806301d400a800d0076198c31080a900861164298803100aa0122018c2c9003e01bc02e812f065a03fc07d8287006101d600a800d00760134054807180ea015628285030e190136198827d0c42007c03781a5036e013414180eb019a01d419e805501221164164816311e203b415c815e80ab0034001833f067a157400f807700e2023c54d8a93031a28a402a829701b90336006862104fe152433a8003094901d638b85070ef1017e21e8712802b007c01d800d069a0b1c34f8b3100de005406888a100861a1c63a8c5102660b5c0c2828f0b32142c129805e802b00543548637003e01d40d282e080eb007c310800d069a198c13f854b0092140c3b9877502e21dda024c07300ee10f43d1403b80761dc401d804100ee01cc3318c410bf2007c0388775001e1ca43be80d10dc5010602080b70ee201dc0398663188201c40d2800f0c4217e40e087290eea1df414181030dc501063bc85050e1900ee35486370a0600ec020807700e6198c62085f9002a01c42838713001e1bfc3be825b0db5010603b80730cc600ec6208041003e0034054804301a21e8a020c041001e007c03780330e71010601d807700e6198c62085f9003e01c43be80410f4603443764041803e01bc019403b803e0034037878b0152141c0198710803f00ec00f84fd00770034020807300761f845bb86a10cc617e43e2855b000601bc03b80a90f7610ec62487a70dee04bc38a819307ee2b6c14980cc8083003400180410d061a8c2c14041807601043788049001a15e4001807700e201d42ad848b1a2606f4070817b16122a6c1118c4e81c3122c0ab8cb11a26156c0068579000601bc03b80750b2607f412b80e903160674584404180ee01d468d84ff0f0d00ee17a8b790de200ec3508681001a00542bb80030b5635f4285804102321eea020c07700ea0102063cb770f9902de054800c811f01dc0388075153611e4547401583a20052024c4ff0ef1010624484e8802b01243af84fd0eb600ec3508663001a0054370857b00de01cc03b82c907ee025c3a780a9188206cc0e2875304aa04e402040498eae0054370800d00921d6c282870504ce034462887650ea60b5c2318b8e809300543708b15029500ee091800c802b04dc3a684ff0ebe00542838704802b0034021874d00de00cc00a400d99fe003200fc5030f010056281875a801b003437d80730f7e31242fb865d003e01243d5400d801a00ec3ee80150e422c543e385030f0900ee006803a80932f4c3cd403b89fe1e1200ac179001b05fc00685590ae6005403b8071011e00ec16480fc807701cc03b8147001a15642b98015963e1cc40b0803b07ee05142788722801b00340a281510ae6058401d83f7059215640378019005a03b4179812b00de01cc03b801505b602dc08380c715a9)) (q (ReplayFast.packedGroup 6 0x1b040038043037606e40d6800f058e00241038adf015e09b408f8535035e161c0098d5d0021002616381d11a62000c0968007008606e40d681bb034a1b04007800d18d6004404c8455055a004a003c12d03a21b0400382d5004e065c00480170d82001c14c845902461e5c00f80290045002600e86c0800f00d40e8800d00b21b0401a80c10006048c00e86a70d52005c2f686710c6e0024003403587ee00e4002402b8a3215dc01a4023801a044a00fc6a305aa0034031845b131a0e644ef400d8a06003400f802309fa0744494891b124a012448f402380461b0200fc6c1003e008e006849d026200f200fc01f00061b0424e800d132a26a42b3857f0d52008c00b817710a602041038040804700340b881e4803f007c0018bcd0d4e19c427e899118ee269200fc0030d82003462882d7171e2cdc2858205003e005c691898a803f2b7c00e801f0d0e010a006c1d10019007618e8176801b1274282800d003a140c09186a70ce200f44538c7711310076006850302461aa431b86a10bf2141444288330fd20c0c1838239001e034c077802b09a100362818505113a12742b4800d002e048c35486370d4e19c42f6800306a200262438cc1060e320406282391a0201440b5846100110036001871506160d42002c00d0009005600a81d112a50056023823b0046015c1a9820710ce005400e8017142a099409e812116b1008e027801593c2017c00b80150046003c486886701de00ec4a982f500b5017e0118a05002a003c486886701de00ec4a981fb008a0bd40908cd5119d008e011835a80770b0c0e58236803b285400e803b05ae003c486805700b7007443380450512233a01dca05060618bc5988bc913c1007611d801d12a60b5401d85ab009f013c50a401d88ae0072026c5b30099015e43380ef1049013e02b8a050f92013c11d835b00ab034463a80db002e048412780551709015e11d81d306b50156318862f0cc62cc410a404f88ca278200ec2cf00390136163803a808f003c486402380460902018c031017900ee0188cea805300c468540218062053a00ec03118c9005e67f80310042007400b80470d8211641648d06803b00a4280802909fa0072014c02900420fdc010804d0052011c002803b009e141400788ff10f62072027c021000a2d7c45e404d804200a41648d310b1e008405680e68093074c35b4029801e01240268d7f00520082026c02105aa0a2c0cb89f2809300e4023c99d02ca038c010803f962a002a002c48d000900ae1198142804333fc0e8802b127e251c01f8021128214144418937007a314417480168043074400788dd107a211c0168020807f07444a284ff123900ae015803f13da13fc4cb403f801e00ac07a885f13de00fc023834d00ca22ea023c1d1002100fe423811c805700fc023802b069a038a023c03f005627ec0058d66807f0124015c03f005600f400b81230d5218dc353867106060b5c6288c77012500ae01f802b005b31bc16c402b807e123401680471092141c0158830808f1234423802b12f900fe01f800b0e4a1274280801c807f00f400b8003007e13f44ec8d00807f048c35386711a9500b6007802d011a00fc27e800b11fd00b6007800304ce005c10882d718a200b201fcd75011900b643b850711d1007627084ff1136002c4cc4011807a00442a881230d3e2cc4351800f005a26b43cb801d00820b1c023402d80860694091869f16621a843318621005602ac06080e7010e152c1fc81d480570b1c628820704c20bcc0168d548023003c00882c7007a048c34f8b310d4600ac01f87970082011e031845b109a018427183af1321010608881e5136100fe00882c7007a048c354800318a2081c02b82d7031209b408f80a306c2142c59b803f0a0625540408868807f000c3e1892880570b1c00b801d18a2081c16b89790a160d8413680a3023d007606c8040802300c401e857b0086048c3538671135a02ac16580c1003a155c1f9801101cd007601882f7003a00ac2aa819f036e06841188587085e121c1f28100807b003c36085ab04ce0bd40278d7d0aee08f4292804308ea00c422a8c5f053d00c62ac855d085900a616a828b032d008e63a8207059200a411781b9049e09ac03d8022805301e4044808b18ea008e0958129005100662d283e30b45001600280c280173344064800b058e34c424780bf01ae0652005c2c71a6200f40648023001600640ff842a8017002c018803d0192008c24580b3016a0b1c69882e302560afc0348d49022e358201ec5af006f10bc0dd819b085900c61638d310916002c09280310b5e0bcc131853b05e2045c21740318916002c163812509bd002e16385ab006233442a88d31001600dc2d282f9053a098c08780cb198d00de163867708e900d62d585390b46020c2d040318b5603e2010c035004200040188932800300e40004021858a047449a802108ca24aa010c0371266008449a8b8f06220b5c62881d8806f0c6c4968037063624b41a682c4806f24c403e8d32806b0c6c4964021806a24c4078893300ae22042828021125900d669984fd045500c60528931006224b405d8b1a8063029465b40018b56330c21682cb006200042d5853918da2d9451e8c6d1a8a00da018c5770b56353400580010bfa0cfc0cd81a7136e16ac29980d50b4616840be824d15fe) (q (ReplayFast.packedGroup 4 0x123401984aa8007002c28080030011006601a801f008a009a00ac0190b5600546b04019802a042c1fb85ab0aee2b3c17a8d791992006411e8031060a2f8200ac5ab0aee029c567802b1af208f408b82d88023000c05782d7002a2b7c1a680010a06009c0118011005e11941078055003d005600a80210b660212010c021002b0054103800a80430094166826f0b6608b4014811f00420552014c025002a002c3c180950212033c2e884f7093201341f683a2804b1e0c13785b30141005601284fd0001002e00a800b000d005601485030003000400a40478002014a021c00103850106000823a807b00043a2403b8002261a01cc001114900d600088f2805f00044c94029800226e2013c001124d008e00089a6803f0004428401d800220da00dc0011161005e00088c88027000446c4011800226f2006c001116d0026000887c800f00043b740038002002c1ad4001800e010c0008009000e003c03680010006003c00481d1000e1b04008801b001a26b40338569030e05d41c881f080230004360805d001b074400380110d8100060d280090d82000409186a10c42004c00e84a91832017401780170b160434006827f0b9a152c199401d8d820cfc096401382461a8431086c1034a003c0758283001a31bc0258c18801b0e24004c12d03a2) (ReplayFast.packedGroup 2 0x33fc0008005000600b4003400580020102001c00f0002000c2838017002a004c00d8005003a011c0068b8108ca0452001c005001e000c00080390012074400c4001806e0002004c03b01ee007a002c00907ee00140204009807e0006000804300223142001c0030012141c01a4003800600f401a85030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19837 : (runProg 6 (evenMask 217) (s19837,get4 s19837 0) p19837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h91 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4832 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1051 93),(R Z5838 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u121 Z2126 121),Z3458⟩,⟨⟨Z247,Z5237,Z247,Z247⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6959,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z3803⟩,⟨⟨Z485,Z5393,Z485,Z485⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7472 u16 16) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2781 54) 62),Z4192⟩,⟨⟨Z798,(R Z5711 u102 102),Z798,Z798⟩,Z1834,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4883 u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z6733 u16 16),Z1105,Z1105⟩,(R Z2212 u44 44),Z3564⟩,⟨⟨(R u71 Z321 71),(R Z5263 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z7068 u16 16),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,Z2576,Z3859⟩,⟨⟨Z599,(R Z5602 u102 102),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z7810 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2857 120),Z4247⟩,⟨⟨(R u65 Z849 65),(R (R Z5732 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1914,(R Z3258 u125 125),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4987,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2326,Z3647⟩,⟨⟨(R u7 Z340 7),Z5290,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z7195 u16 16),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,Z2655,(R Z3947 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5626,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1754,(R u57 Z2939 57),Z4298⟩,⟨⟨(R u84 Z906 84),Z5767,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1986 7),Z3341,(R Z4670 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5036 u112 112),Z141,Z141⟩,⟨(R (R Z1207 u20 20) u56 56),Z6893,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2403,Z3733⟩,⟨⟨(R u65 Z422 65),Z5348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z7424 u16 16) u28 28),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,Z2719,Z4071⟩,⟨⟨(R u7 Z716 7),(R Z5659 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1797,Z3018,Z4462⟩,⟨⟨(R u84 Z999 84),(R Z5805 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2022 71),Z3422,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4852 u76 76) u102 102) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1064 93),(R Z5846 u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3501⟩,⟨⟨Z287,Z5242,Z287,Z287⟩,⟨(R Z1337 u89 89),Z6970,(R Z1337 u89 89),(R Z1337 u89 89)⟩,(R u57 Z2518 57),Z3809⟩,⟨⟨Z491,(R Z5401 u112 112),Z491,Z491⟩,⟨Z1638,(R Z7676 u116 116),Z1638,Z1638⟩,(R (R u54 Z2795 54) u56 56),(R Z4209 u102 102)⟩,⟨⟨(R Z808 u112 112),(R Z5716 u102 102),(R Z808 u112 112),(R Z808 u112 112)⟩,(R u108 Z1849 108),(R u126 Z3203 126),(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4897 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u118 118),Z6757,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R u108 (R Z2289 u107 107) 108) u112 112),Z3610⟩,⟨⟨(R u71 Z326 71),Z5269,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z7072 u16 16) u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R Z2607 u116 116) u118 118),Z3864⟩,⟨⟨(R u93 Z628 93),(R Z5607 u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1700 65),(R Z7848 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2862,(R Z4271 u102 102)⟩,⟨⟨Z884,(R (R Z5737 u102 102) u112 112),Z884,Z884⟩,(R Z1922 u102 102),(R u126 Z3291 126),Z4642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5004 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),Z6864,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,Z3666⟩,⟨⟨(R u71 Z363 71),(R Z5296 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7250 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R Z2660 u116 116),(R Z4012 u76 76)⟩,⟨⟨Z683,Z5631,Z683,Z683⟩,(R Z1761 u102 102),(R u57 Z2946 57),Z4422⟩,⟨⟨Z915,(R Z5773 u112 112),Z915,Z915⟩,(R u7 Z1993 7),Z3357,Z4688⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5046,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1219 84),Z6898,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2411,Z3756⟩,⟨⟨(R Z436 u89 89),(R Z5365 u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1585 91),(R Z7437 u16 16),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2745 u61 61),(R Z4086 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5674 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1815 u107 107),(R u57 Z3029 57),(R Z4480 u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z5813 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2053 u56 56),Z3430,(R (R Z4777 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4857 u76 76) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z5858,Z1077,Z1077⟩,(R u108 Z2164 108),Z3519⟩,⟨⟨(R Z298 u102 102),Z5250,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1373 91),(R Z6995 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 Z2542 121),Z3822⟩,⟨⟨Z515,Z5408,Z515,Z515⟩,⟨Z1651,(R (R Z7746 u28 28) u116 116),Z1651,Z1651⟩,(R Z2849 u56 56),Z4215⟩,⟨⟨(R u1 Z814 1),(R (R Z5721 u102 102) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u108 Z1859 108),Z3231,Z4576⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4929,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u118 118),(R Z6785 u16 16),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R u108 (R Z2294 u76 76) 108) u112 112),Z3615⟩,⟨⟨(R u71 Z330 71),Z5275,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z7134 u28 28),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2613,Z3880⟩,⟨⟨(R u93 Z637 93),Z5613,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1712,(R u120 Z2913 120),Z4282⟩,⟨⟨(R u84 Z894 84),(R Z5742 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1928,(R u126 Z3303 126),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5010 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),Z6885,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2346 u125 125),Z3691⟩,⟨⟨(R u71 Z368 71),Z5302,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1544 126),(R Z7285 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2664 u116 116),(R Z4028 u76 76)⟩,⟨⟨Z693,Z5639,Z693,Z693⟩,Z1773,(R u121 Z2955 121),(R Z4434 u107 107)⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5782,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,(R u71 Z2007 71),Z3375,Z4695⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5053,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z6919,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2443,Z3762⟩,⟨⟨Z453,(R Z5369 u102 102),Z453,Z453⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z7450 u16 16) u28 28),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,Z2764,Z4103⟩,⟨⟨(R u71 Z739 71),(R Z5679 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1819,(R u121 Z3046 121),(R Z4515 u102 102)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5822 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2078 u102 102) u112 112),Z3445,(R (R Z4788 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4870 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u54 Z1089 54),Z5868,(R u54 Z1089 54),(R u54 Z1089 54)⟩,Z2187,Z3546⟩,⟨⟨(R u7 Z317 7),(R (R Z5259 u102 102) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1384 91),Z7021,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2550 121),Z3830⟩,⟨⟨Z548,(R Z5598 u102 102),Z548,Z548⟩,⟨Z1659,Z7777,Z1659,Z1659⟩,(R u120 Z2853 120),Z4232⟩,⟨⟨(R u1 Z827 1),(R Z5726 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1879,Z3242,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4948,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z6791 u16 16) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2318 u46 46) u61 61),Z3620⟩,⟨⟨Z334,(R Z5284 u107 107),Z334,Z334⟩,⟨(R u93 Z1487 93),(R Z7189 u16 16),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2629,Z3884⟩,⟨⟨Z657,(R Z5619 u107 107),Z657,Z657⟩,Z1740,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4291⟩,⟨⟨(R u84 Z902 84),(R Z5748 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1946 u46 46),Z3322,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5021 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),Z6889,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2393 126),Z3713⟩,⟨⟨Z387,Z5312,Z387,Z387⟩,⟨Z1562,(R Z7356 u28 28),Z1562,Z1562⟩,Z2680,(R Z4042 u76 76)⟩,⟨⟨Z702,(R Z5653 u102 102),Z702,Z702⟩,Z1788,(R u126 (R u121 Z2992 121) 126),Z4446⟩,⟨⟨(R u91 Z958 91),(R Z5792 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u71 Z2016 71),Z3385,Z4708⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5201 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1244 57),(R Z6934 u16 16),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2451 u112 112),Z3793⟩,⟨⟨Z472,(R Z5384 u107 107),Z472,Z472⟩,⟨(R u93 Z1595 93),(R Z7465 u16 16),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2770 u118 118) u125 125),Z4108⟩,⟨⟨(R u71 Z746 71),Z5703,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1825,(R u121 (R u91 Z3059 91) 121),(R Z4531 u102 102)⟩,⟨⟨Z1023,Z5831,Z1023,Z1023⟩,(R u57 Z2095 57),Z3452,(R Z4793 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4833 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1054 93),(R Z5839 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2128 121),Z3491⟩,⟨⟨Z258,Z5239,Z258,Z258⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6964,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3805⟩,⟨⟨(R Z487 u76 76),Z5396,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7486 u16 16) u116 116),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2789 54) 62),Z4202⟩,⟨⟨(R Z805 u76 76),(R Z5712 u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1837,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4540 u102 102)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4885 u76 76) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z6741,Z1108,Z1108⟩,(R Z2213 u44 44),Z3566⟩,⟨⟨(R u71 Z322 71),(R Z5264 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z7069 u16 16),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,(R u54 Z2579 54),Z3860⟩,⟨⟨(R Z620 u29 29),(R Z5603 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1694 65),(R Z7825 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2858 120),Z4248⟩,⟨⟨(R u65 Z856 65),(R (R Z5733 u102 102) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1919 u102 102),(R Z3259 u125 125),Z4627⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4991 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z6856,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2330,Z3649⟩,⟨⟨(R u7 Z341 7),Z5291,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7199 u16 16),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2656,(R Z3976 u76 76)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5627,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z1758,(R u57 Z2940 57),Z4300⟩,⟨⟨Z908,(R Z5768 u112 112),Z908,Z908⟩,(R u7 Z1987 7),Z3351,Z4675⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5038 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u120 Z1212 120),Z6894,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2404,Z3735⟩,⟨⟨(R u65 Z424 65),(R Z5354 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1581 93),(R Z7427 u16 16),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u54 Z2722 54),(R Z4079 u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z5663 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1803,(R u57 Z3019 57),Z4466⟩,⟨⟨(R u84 Z1001 84),(R Z5806 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2023 71),Z3425,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4853 u76 76) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u93 Z1067 93),(R Z5848 u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3503⟩,⟨⟨Z290,Z5243,Z290,Z290⟩,⟨(R Z1338 u89 89),(R Z6972 u28 28),(R Z1338 u89 89),(R Z1338 u89 89)⟩,(R u121 Z2535 121),Z3817⟩,⟨⟨Z493,Z5404,Z493,Z493⟩,⟨Z1640,Z7713,Z1640,Z1640⟩,Z2825,(R Z4210 u102 102)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5718 u102 102) u107 107) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,Z1851,(R u126 Z3209 126),Z4567⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4899 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),Z6759,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),Z3611⟩,⟨⟨(R u71 Z327 71),(R Z5270 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1424 91),(R Z7076 u16 16),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2608 u116 116) u118 118),Z3866⟩,⟨⟨(R u93 Z631 93),(R Z5608 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u65 Z1701 65),Z2865,(R Z4272 u102 102)⟩,⟨⟨(R Z887 u20 20),(R Z5738 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1923,(R u126 (R u120 Z3292 120) 126),Z4643⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5006 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z6867 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2342 u125 125),Z3670⟩,⟨⟨(R u71 Z364 71),(R Z5297 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1539 126),Z7273,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2661 u116 116),(R Z4020 u76 76)⟩,⟨⟨Z685,(R Z5632 u112 112),Z685,Z685⟩,Z1762,(R u57 Z2947 57),(R Z4426 u102 102)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5775,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R u7 Z1995 7),Z3359,Z4689⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5047,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1220 84),(R Z6899 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2413,Z3758⟩,⟨⟨Z440,(R (R Z5366 u102 102) u112 112),Z440,Z440⟩,⟨(R u91 Z1586 91),(R Z7441 u16 16),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2757,(R Z4094 u112 112)⟩,⟨⟨(R u7 Z725 7),(R Z5675 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1816 u107 107),(R u57 Z3030 57),(R Z4486 u112 112)⟩,⟨⟨(R u84 Z1008 84),(R Z5817 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2055 u56 56),Z3433,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4858 u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z5859,Z1079,Z1079⟩,(R u108 Z2173 108),Z3522⟩,⟨⟨(R u7 Z304 7),(R Z5251 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1374 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u121 Z2544 121),Z3823⟩,⟨⟨(R Z519 u27 27),Z5411,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1654,(R Z7749 u28 28),Z1654,Z1654⟩,(R Z2850 u56 56),Z4223⟩,⟨⟨(R u1 Z817 1),(R (R Z5723 u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u108 Z1862 108),(R (R Z3232 u61 61) u64 64),(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4930 u112 112),Z35,Z35⟩,⟨Z1129,(R Z6786 u16 16),Z1129,Z1129⟩,Z2295,Z3616⟩,⟨⟨(R u71 Z331 71),(R Z5277 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1431 84),Z7153,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2619,Z3881⟩,⟨⟨(R u93 Z644 93),Z5615,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1723,(R u120 Z2914 120),Z4283⟩,⟨⟨Z897,(R Z5743 u102 102),Z897,Z897⟩,(R u54 Z1934 54),(R u126 (R u120 Z3305 120) 126),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5011 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z6886 u16 16),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2347 u125 125),Z3696⟩,⟨⟨(R u71 Z369 71),Z5306,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1545 126),(R Z7295 u16 16),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2665,(R Z4030 u76 76)⟩,⟨⟨Z699,Z5641,Z699,Z699⟩,Z1779,(R u121 Z2956 121),Z4439⟩,⟨⟨(R Z943 u27 27),Z5784,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u71 Z2010 71),Z3380,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5197 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6920,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,(R (R Z2448 u107 107) u112 112),Z3763⟩,⟨⟨Z456,(R Z5371 u102 102),Z456,Z456⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R (R Z2766 u118 118) u125 125),Z4104⟩,⟨⟨(R u71 Z740 71),Z5686,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1821,(R u121 (R u91 Z3048 91) 121),(R (R Z4519 u102 102) u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5824,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2083,Z3446,(R Z4789 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4872 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 Z1092 54),Z5871,(R u54 Z1092 54),(R u54 Z1092 54)⟩,Z2200,Z3547⟩,⟨⟨(R u71 Z318 71),(R Z5260 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1385 91),(R Z7025 u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5599 u102 102) u107 107),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R Z7780 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2854 120),Z4235⟩,⟨⟨(R u65 Z840 65),(R Z5728 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1895,Z3254,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4980 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z6840 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2319 u46 46) u61 61),Z3642⟩,⟨⟨(R u7 Z335 7),(R Z5285 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z7190 u16 16),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,Z2632,Z3885⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5620 u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,Z1741,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4292⟩,⟨⟨(R u84 Z903 84),(R Z5749 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1977,Z3326,(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5022 u107 107) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z6890,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2396 u102 102) u112 112),Z3715⟩,⟨⟨(R u1 Z398 1),(R Z5341 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R (R Z7360 u28 28) u116 116),Z1563,Z1563⟩,(R (R Z2689 u20 20) u56 56),Z4055⟩,⟨⟨Z703,(R (R Z5654 u102 102) u107 107),Z703,Z703⟩,Z1790,(R u126 (R u121 Z2996 121) 126),Z4447⟩,⟨⟨(R u91 Z961 91),(R (R Z5796 u107 107) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u71 Z2018 71),Z3386,Z4714⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5204,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),(R Z6939 u16 16),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2452 u107 107) u112 112),Z3795⟩,⟨⟨Z473,(R Z5386 u107 107),Z473,Z473⟩,⟨(R u91 Z1597 91),(R (R Z7466 u16 16) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2771 u125 125),Z4115⟩,⟨⟨(R u71 Z749 71),Z5704,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1828,Z3071,(R Z4532 u102 102)⟩,⟨⟨(R Z1044 u29 29),Z5833,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u121 Z2115 121),Z3454,(R Z4794 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4840 u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1056,(R Z5841 u112 112),Z1056,Z1056⟩,(R Z2131 u107 107),Z3498⟩,⟨⟨Z267,(R Z5240 u112 112),Z267,Z267⟩,⟨Z1328,Z6965,Z1328,Z1328⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),Z3806⟩,⟨⟨(R Z488 u76 76),(R Z5397 u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7613,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u62 (R u54 Z2790 54) 62),Z4203⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5713 u102 102),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,Z1845,(R Z3119 u116 116),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4892 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z6743,Z1113,Z1113⟩,(R Z2214 u44 44),Z3570⟩,⟨⟨(R u71 Z324 71),(R Z5266 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z7070 u16 16),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,(R Z2584 u58 58),Z3861⟩,⟨⟨Z621,(R Z5604 u102 102),Z621,Z621⟩,⟨(R u65 Z1695 65),Z7841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2859 120),(R Z4269 u102 102)⟩,⟨⟨Z864,(R (R Z5734 u102 102) u112 112),Z864,Z864⟩,(R Z1920 u102 102),(R Z3260 u125 125),Z4631⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4993 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z6858,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2332,Z3651⟩,⟨⟨(R u7 Z344 7),(R Z5292 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7200 u16 16) u116 116),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2658,(R Z3988 u76 76)⟩,⟨⟨Z680,Z5628,Z680,Z680⟩,(R Z1759 u102 102),(R u57 Z2941 57),Z4308⟩,⟨⟨Z909,(R Z5770 u112 112),Z909,Z909⟩,(R u7 Z1990 7),Z3352,Z4679⟩⟩,⟨⟨⟨Z163,Z5043,Z163,Z163⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6895,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2407,Z3737⟩,⟨⟨(R u65 Z428 65),Z5359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),(R Z7431 u16 16),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u54 Z2729 54),(R Z4080 u102 102)⟩,⟨⟨(R u7 Z720 7),Z5668,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1813 u107 107),(R u57 Z3020 57),Z4467⟩,⟨⟨(R u84 Z1002 84),(R Z5810 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2030,Z3427,(R Z4768 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4854 u76 76) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,(R Z5849 u112 112),Z1072,Z1072⟩,(R (R Z2161 u46 46) u58 58),Z3505⟩,⟨⟨(R Z295 u102 102),(R Z5247 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1339 u89 89),Z6975,(R Z1339 u89 89),(R Z1339 u89 89)⟩,(R u121 Z2538 121),Z3818⟩,⟨⟨Z500,Z5406,Z500,Z500⟩,⟨Z1644,(R Z7716 u116 116),Z1644,Z1644⟩,Z2836,(R Z4211 u102 102)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5719 u102 102) u107 107),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u108 Z1853 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4568⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4900 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),(R Z6762 u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),Z3613⟩,⟨⟨(R u71 Z328 71),Z5271,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z7079 u16 16),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R Z2611 u118 118),Z3868⟩,⟨⟨Z632,Z5611,Z632,Z632⟩,(R u65 Z1703 65),Z2866,Z4276⟩,⟨⟨(R u84 Z891 84),(R Z5739 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1925,(R u126 Z3294 126),Z4645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5007 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z6876 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2344 u125 125),Z3672⟩,⟨⟨(R u71 Z365 71),Z5299,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),(R Z7276 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2662 u116 116),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z687,(R Z5634 u112 112),Z687,Z687⟩,(R Z1764 u102 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4427 u102 102)⟩,⟨⟨(R Z940 u20 20),Z5778,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1996 7),Z3372,Z4691⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5050,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6900,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,Z2418,Z3759⟩,⟨⟨Z446,(R Z5367 u102 102),Z446,Z446⟩,⟨Z1588,(R (R Z7446 u16 16) u28 28),Z1588,Z1588⟩,Z2758,Z4099⟩,⟨⟨(R u71 Z733 71),(R Z5676 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1817 u107 107),(R u57 Z3032 57),Z4498⟩,⟨⟨(R u84 Z1010 84),(R Z5819 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u120 Z2062 120),Z3437,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4859 u76 76) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1086 54),Z5862,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R u108 Z2175 108),Z3524⟩,⟨⟨(R u7 Z315 7),Z5252,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1375 91),Z7016,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2547 121),Z3824⟩,⟨⟨(R u91 Z531 91),Z5413,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1656,(R (R Z7752 u28 28) u116 116),Z1656,Z1656⟩,Z2851,(R Z4226 u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5724 u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1867 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4933,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z6788 u16 16),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z3618⟩,⟨⟨(R u71 Z332 71),(R Z5279 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1438 84),(R Z7156 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2620,Z3882⟩,⟨⟨Z647,Z5616,Z647,Z647⟩,Z1724,(R u120 Z2924 120),Z4284⟩,⟨⟨Z899,(R Z5745 u102 102),Z899,Z899⟩,(R u54 Z1940 54),Z3318,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z6887,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2380 126),Z3708⟩,⟨⟨(R u71 Z370 71),Z5308,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),(R Z7301 u16 16),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2668,(R Z4032 u76 76)⟩,⟨⟨Z700,Z5642,Z700,Z700⟩,Z1782,(R u121 Z2961 121),(R Z4442 u112 112)⟩,⟨⟨(R u84 Z950 84),Z5785,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2012 71),Z3382,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5199 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6926,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,(R (R Z2449 u107 107) u112 112),Z3776⟩,⟨⟨Z457,(R Z5372 u102 102),Z457,Z457⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z7452 u16 16) u28 28),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R (R Z2767 u118 118) u125 125),Z4106⟩,⟨⟨(R u71 Z742 71),Z5694,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1822,(R u121 Z3055 121),(R Z4523 u102 102)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5826,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u57 Z2086 57),Z3449,(R (R Z4790 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4877 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1095 54),Z6030,(R u54 Z1095 54),(R u54 Z1095 54)⟩,Z2207,Z3550⟩,⟨⟨(R u71 Z319 71),(R (R Z5261 u102 102) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z7036 u116 116),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,Z2560,Z3854⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5600 u102 102),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u1 Z1672 1),Z7798,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2855 120),Z4237⟩,⟨⟨(R u65 Z843 65),(R Z5730 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1897,Z3256,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4983,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z6841 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2320 u46 46) u61 61),Z3644⟩,⟨⟨(R u7 Z337 7),Z5286,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z7191 u16 16),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,Z2634,Z3886⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5621 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,Z1746,(R u120 (R Z2928 u118 118) 120),Z4294⟩,⟨⟨(R u84 Z904 84),(R Z5752 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1981 7),Z3333,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z6891 u28 28),Z1182,Z1182⟩,Z2401,Z3716⟩,⟨⟨(R u65 Z415 65),Z5344,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z7413 u16 16) u28 28),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R (R Z2691 u20 20) u56 56),Z4059⟩,⟨⟨Z704,(R Z5655 u102 102),Z704,Z704⟩,Z1791,(R u126 (R u121 Z2997 121) 126),Z4454⟩,⟨⟨(R u84 Z997 84),(R Z5802 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2019 71),Z3388,Z4715⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5206,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,(R Z6940 u16 16),Z1288,Z1288⟩,(R Z2453 u107 107),Z3799⟩,⟨⟨Z483,(R Z5389 u107 107),Z483,Z483⟩,⟨(R u91 Z1598 91),(R Z7469 u16 16),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u62 (R u54 Z2777 54) 62),Z4118⟩,⟨⟨(R u71 Z751 71),(R Z5709 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1830,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4535 u102 102)⟩,⟨⟨Z1046,Z5834,Z1046,Z1046⟩,(R u121 Z2117 121),Z3455,(R Z4797 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1058 93),(R Z5842 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2136,Z3500⟩,⟨⟨Z270,Z5241,Z270,Z270⟩,⟨(R Z1336 u89 89),(R Z6969 u116 116),(R Z1336 u89 89),(R Z1336 u89 89)⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z3808⟩,⟨⟨(R Z490 u76 76),(R Z5399 u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7616 u116 116),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2792 54) 62),Z4206⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5715 u102 102),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,(R u108 Z1846 108),(R u126 Z3202 126),(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4893 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z6746 u116 116),Z1114,Z1114⟩,(R u108 Z2282 108),Z3609⟩,⟨⟨(R u71 Z325 71),(R Z5267 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1421 91),(R Z7071 u16 16),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2596,Z3863⟩,⟨⟨(R Z625 u29 29),(R Z5606 u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1698 65),(R Z7846 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2860 120),(R Z4270 u102 102)⟩,⟨⟨Z882,(R (R Z5736 u102 102) u112 112),Z882,Z882⟩,(R Z1921 u102 102),(R Z3261 u125 125),Z4635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z6861 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2334,Z3663⟩,⟨⟨(R u71 Z362 71),(R Z5294 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7217 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2659,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨Z682,Z5630,Z682,Z682⟩,(R Z1760 u102 102),(R u57 Z2945 57),Z4310⟩,⟨⟨Z910,(R Z5772 u112 112),Z910,Z910⟩,(R u7 Z1992 7),Z3353,Z4687⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5045,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 Z1217 120),Z6896,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2409,Z3739⟩,⟨⟨(R u65 Z431 65),(R (R Z5364 u102 102) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1583 93),(R (R Z7434 u16 16) u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2735,Z4084⟩,⟨⟨(R u7 Z722 7),(R Z5672 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1814,(R u57 Z3021 57),(R Z4470 u102 102)⟩,⟨⟨(R u84 Z1004 84),(R Z5812 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2041,Z3428,(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4855 u76 76) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5856,Z1076,Z1076⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3506⟩,⟨⟨(R Z296 u102 102),(R Z5249 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u91 Z1372 91),(R Z6980 u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 Z2541 121),Z3821⟩,⟨⟨(R Z514 u27 27),Z5407,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1649,(R Z7743 u28 28),Z1649,Z1649⟩,(R Z2848 u56 56),(R Z4212 u102 102)⟩,⟨⟨Z811,(R (R Z5720 u102 102) u107 107),Z811,Z811⟩,(R u108 Z1855 108),Z3211,Z4574⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4926 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),(R (R Z6783 u16 16) u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),Z3614⟩,⟨⟨(R u71 Z329 71),Z5273,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1427 91),(R (R Z7080 u16 16) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2612 u116 116) u118 118),Z3875⟩,⟨⟨(R u93 Z635 93),Z5612,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u65 Z1704 65),Z2877,(R Z4279 u107 107)⟩,⟨⟨(R u84 Z892 84),(R Z5741 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u54 Z1927 54),(R u126 (R u120 Z3301 120) 126),Z4646⟩⟩,⟨⟨⟨Z88,(R Z5008 u102 102),Z88,Z88⟩,⟨(R u71 Z1165 71),Z6884,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2345 u125 125),Z3689⟩,⟨⟨(R u71 Z367 71),Z5301,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z7277,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2663 u116 116),(R Z4026 u76 76)⟩,⟨⟨Z692,Z5638,Z692,Z692⟩,Z1765,(R u121 Z2952 121),Z4431⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5779,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,(R u7 Z1997 7),Z3373,Z4692⟩⟩,⟨⟨⟨Z194,Z5052,Z194,Z194⟩,⟨(R u120 Z1223 120),(R Z6902 u16 16),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2441,Z3760⟩,⟨⟨Z452,(R Z5368 u102 102),Z452,Z452⟩,⟨Z1589,(R (R Z7448 u16 16) u28 28),Z1589,Z1589⟩,Z2761,Z4100⟩,⟨⟨(R u71 Z736 71),(R Z5678 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1818,(R u121 Z3045 121),(R Z4514 u102 102)⟩,⟨⟨(R u84 Z1013 84),(R Z5821 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u120 Z2075 120),Z3443,(R Z4787 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,Z5865,Z1088,Z1088⟩,(R u108 Z2177 108),Z3545⟩,⟨⟨(R u7 Z316 7),(R Z5258 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1376 91),(R Z7020 u116 116),(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u121 Z2548 121),Z3825⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5414,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1658,(R (R Z7761 u28 28) u116 116),Z1658,Z1658⟩,(R u120 Z2852 120),Z4231⟩,⟨⟨(R u1 Z825 1),(R (R Z5725 u102 102) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1871,(R (R Z3234 u61 61) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z6790 u16 16),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2316 u46 46) u61 61),Z3619⟩,⟨⟨(R u71 Z333 71),(R Z5283 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1475 93),(R Z7165 u116 116),(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2623,Z3883⟩,⟨⟨Z652,(R Z5617 u107 107),Z652,Z652⟩,Z1729,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z4286 u112 112)⟩,⟨⟨(R u84 Z901 84),(R Z5746 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u54 Z1943 54),Z3319,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5017,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z6888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨Z386,Z5309,Z386,Z386⟩,⟨Z1553,Z7337,Z1553,Z1553⟩,Z2674,(R Z4036 u76 76)⟩,⟨⟨Z701,Z5649,Z701,Z701⟩,Z1787,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4443 u112 112)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R Z5790 u107 107),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,(R u71 Z2013 71),Z3384,Z4707⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5200,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1228 120),(R Z6930 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2450 u107 107) u112 112),Z3784⟩,⟨⟨Z459,Z5381,Z459,Z459⟩,⟨(R u93 Z1594 93),(R Z7461 u16 16),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2769 u118 118) u125 125),Z4107⟩,⟨⟨(R u71 Z745 71),Z5698,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1824,(R u121 (R u91 Z3057 91) 121),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5827,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u57 Z2089 57),Z3451,(R (R Z4792 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4882 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z6713,Z1103,Z1103⟩,(R Z2210 u44 44),Z3551⟩,⟨⟨(R u71 Z320 71),(R Z5262 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z7062,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,(R u54 Z2573 54),Z3858⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5601 u102 102) u112 112),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R Z7801 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2856 120),Z4240⟩,⟨⟨(R u65 Z847 65),(R Z5731 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1911,Z3257,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z6843 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2323,Z3645⟩,⟨⟨(R u7 Z338 7),Z5288,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z7192 u16 16) u28 28),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2651,Z3899⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5625 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z1752,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4296⟩,⟨⟨(R u84 Z905 84),Z5762,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1984 7),Z3337,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5029 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6892,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2402,Z3719⟩,⟨⟨(R u65 Z418 65),Z5347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z7420 u16 16),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,(R (R Z2692 u20 20) u56 56),Z4060⟩,⟨⟨Z705,(R Z5657 u102 102),Z705,Z705⟩,Z1794,(R u126 (R u121 Z2998 121) 126),Z4455⟩,⟨⟨(R u84 Z998 84),(R Z5803 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2021 71),Z3390,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5236 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6943 u16 16),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3800⟩,⟨⟨Z484,Z5391,Z484,Z484⟩,⟨Z1606,(R Z7471 u16 16),Z1606,Z1606⟩,(R u62 (R u54 Z2780 54) 62),Z4191⟩,⟨⟨Z787,(R (R Z5710 u102 102) u112 112),Z787,Z787⟩,Z1831,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4537 u102 102)⟩,⟨⟨(R Z1049 u29 29),Z5837,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u121 Z2119 121),Z3456,(R Z4798 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19837 ok19837)
