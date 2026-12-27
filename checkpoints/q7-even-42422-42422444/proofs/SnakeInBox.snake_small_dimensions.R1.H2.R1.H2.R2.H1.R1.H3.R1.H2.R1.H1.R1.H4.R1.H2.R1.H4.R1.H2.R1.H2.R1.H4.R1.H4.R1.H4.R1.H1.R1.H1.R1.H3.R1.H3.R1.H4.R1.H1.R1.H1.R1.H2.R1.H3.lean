import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s41788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 7674593214670058078230) (lf 57349)) (node (lf 1008911880453062808) (lf 1117019159478976523) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 105565935550638) (lf 7379517383576880857140) (lf 105565935550638) (lf 105565935550638)) (node (lf 129757741613220) (lf 1117019159478976588) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 614411) (lf 810731504870522904) (lf 7305793446681575456800) (lf 614411)) (node (lf 12349472934) (lf 9150449835259330035736) (lf 12349472934) (lf 12349472934)) (node (lf 127007083520195) (lf 864791188308705334) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 792710503452475400) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 900818890849321012) (lf 936859785516154954) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 7379517370382741323804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 963880277192015930) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 936853181466918920) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404224882845128286218) (lf 1008916274136809483) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 135802505339063) (lf 1116978477951549468) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950489) (lf 1008911878103760960) (lf 16711950489) (lf 16711950489)) (node (lf 3211559) (lf 855785093665898508) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204357) (lf 3424613) (lf 7674701301061115166742) (lf 1204357)) (node (lf 12013887651) (lf 702645108646051864) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744801) (lf 7379562419573154644020) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365720846502) (lf 1026938371241181270) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907278172292) (lf 1080947482513244184) (lf 855785095410728998) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1116976278525280280) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 9150449851752004452406) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837104) (lf 693636807732150280) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537345173) (lf 100064618446902) (lf 10537345173) (lf 10537345173)) (node (lf 16174686353) (lf 1116978477548388380) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 1080981565829988410) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 5903624713299868942348) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 117653516156939) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719541) (lf 819749698637578284) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701903) (lf 1035937872303718472) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 7010438369321756573716) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 828755800259641370) (lf 2483101701)) (node (lf 15369347237) (lf 9150359763266782461976) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 900818889976905780) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068073544) (lf 1035951068054077536) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 7305766430581369323562) (lf 1695883)) (node (lf 8707655931444491223180) (lf 1026904286380720152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198019) (lf 1116992771199696950) (lf 13893198019) (lf 13893198019)) (node (lf 8523817079) (lf 855771894291628040) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279848181766) (lf 105562444922938) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 900805694495195164) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 126452293746746) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 6493929530858903093260) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 117654858416139) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 8412616112101741101100) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 1008916276150272072) (lf 6510223393) (lf 6510223393)) (node (lf 3440955) (lf 7305658332095684329492) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3416479) (lf 8781415878990712094752) (lf 188423)) (node (lf 12282290339) (lf 8486322012608304431128) (lf 12282290339) (lf 12282290339)) (node (lf 15369543875) (lf 8855446060660679245876) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897071) (lf 1117018060370149476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715085) (lf 94563100622855) (lf 7674737344151785357360) (lf 10805715085)) (node (lf 11879702695) (lf 8486276978811053899804) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 1026920779055136822) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 882798990016725000) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261025489527685140) (lf 900825487919087680) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 828761849185206420) (lf 8486511165991677591580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761481) (lf 1026926274868248640) (lf 1761481) (lf 1761481)) (node (lf 3408153) (lf 7010483400919983849484) (lf 3408153) (lf 3408153))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044039) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244535) (lf 8412724198492798189612) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1026938369496236108) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 6272586621870053474326) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 8781415873493153955862) (lf 548869)) (node (lf 2617548835) (lf 136348770959466) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8855256909476329340980) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 1117024657037197388) (lf 6912794663) (lf 6912794663))) (node (node (lf 1663115) (lf 83572212318232) (lf 8191246169420499304480) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8265042148516679974936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023044291) (lf 1008906378532044854) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584210993) (lf 936825693675814920) (lf 7584210993) (lf 7584210993))) (node (node (lf 801725406134829203) (lf 1008905279020367883) (lf 1071978769453793374) (lf 801725406134829203)) (node (lf 106114751783085) (lf 8486322014807327686684) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 109958276907066) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 936856480001851400) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1035937872303685639) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 8412526040109193527340) (lf 105015642841239) (lf 105015642841239)) (node (lf 1818826) (lf 9150611986836148224064) (lf 1818826) (lf 1818826)) (node (lf 3326247) (lf 936849886958714892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3309929) (lf 8781532967083465801750) (lf 1335431)) (node (lf 55528894275619) (lf 8412417942723020161048) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 8412580087702768582708) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1117010363385987158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 1116976278524854283) (lf 936849888703545382) (lf 647185)) (node (lf 1351106279510409228) (lf 8855401009271242670104) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 4899512329) (lf 8265042165009354391606) (lf 4899512329) (lf 4899512329)) (node (lf 1153054011597390000) (lf 792716001010696200) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10537312389) (lf 1008906381149601846) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 1035951066443415610) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638229) (lf 126450682920971) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526455) (lf 1008900880973905964) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393488019486) (lf 109959619117128) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391797) (lf 828747003763834900) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 828759098794573850) (lf 4630618117)) (node (lf 125906229502117) (lf 8264952076524132401176) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1035926877187440692) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545428901930) (lf 9150666047623862812768) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 927837190414745734) (lf 85769020735499) (lf 8781505956480817807402) (lf 927837190414745734)) (node (lf 1433647) (lf 1116976278525526040) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9150548930943806783542) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 999887084514967560) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 5100748811) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347742228) (lf 1008892084881031196) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672278) (lf 136347898544186) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293455) (lf 7305586270103599759372) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 9150485875051465343020) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321377) (lf 9150611991234194735176) (lf 15101321377) (lf 15101321377)) (node (lf 3244351) (lf 7674611227969055965204) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3441023) (lf 8781442900588476366880) (lf 1368199)) (node (lf 15503646887) (lf 900803493190123544) (lf 15503646887) (lf 15503646887)) (node (lf 15369543813) (lf 1026919678201331764) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324271) (lf 9150666050922397696102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027071633) (lf 963864884028997643) (lf 909831590682116158) (lf 14027071633)) (node (lf 12819226795) (lf 7379508363183486566428) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1080963973644107830) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 882802288551657480) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462613) (lf 1008911878707740736) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 1008892086894460956) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950551) (lf 105561572606016) (lf 16711950551) (lf 16711950551)) (node (lf 3244315) (lf 8781370831999322030092) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972785569808) (lf 123154363039840) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 69823350956087) (lf 1008900882987483180) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 1026943867054456908) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 828750302432985110) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 882806692101259286) (lf 286731)) (node (lf 6644097059) (lf 1117024657037197323) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421881) (lf 900818886352912436) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526599) (lf 8486511197877514797142) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 83571944030232) (lf 7305676355290286866468) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 8855337958876459368472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8486466154191170060422) (lf 1080963973643714614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192107217) (lf 747678904554258440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29138736029701) (lf 1080962874132037643) (lf 8191246185913173721150) (lf 29138736029701)) (node (lf 132504104607919) (lf 864776894657544220) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750363153) (lf 123151745384506) (lf 53331750363153) (lf 53331750363153)) (node (lf 1157561459784024256) (lf 936857579513495560) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944730714125) (lf 1080973869248479239) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322647) (lf 7084369473998944649260) (lf 135802505322647) (lf 135802505322647)) (node (lf 14899822746) (lf 1035933475868033088) (lf 14899822746) (lf 14899822746)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3441003) (lf 7674755344256643710998) (lf 1597579)) (node (lf 11611185315) (lf 9150287705672744402968) (lf 11611185315) (lf 11611185315)) (node (lf 7121298999747529801888) (lf 900818886621462580) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121098343) (lf 8486529217773582450784) (lf 8121098343) (lf 8121098343))) (node (node (lf 647199) (lf 810733698323546123) (lf 7305703380186586021930) (lf 647199)) (node (lf 130303739125901) (lf 8486511163792654336024) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490512069) (lf 8855337975369133785142) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 891795194289242120) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1035927976698888203) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 864776897476165660) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898621072) (lf 123153758814266) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 846764701413228692) (lf 136348502523980) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622839) (lf 7379562415175108132908) (lf 16711622839) (lf 16711622839)) (node (lf 15101321431) (lf 8855401035659521736776) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 6272613642368306118676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 7674737332057157451802) (lf 11074117765)) (node (lf 1368103) (lf 9150395792063801491480) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 98964502839348) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 8855473108646722584676) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 891813893100847152) (lf 3288473613)) (node (lf 7449485359) (lf 6715389547731715719196) (lf 7449485359) (lf 7449485359)) (node (lf 5436448781) (lf 1008906379203444790) (lf 5436448781) (lf 5436448781)) (node (lf 7986798647) (lf 891802890870751240) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 125351036928011) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995733) (lf 1116978477548535836) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967038103) (lf 8412616123096857378880) (lf 14967038103) (lf 14967038103)) (node (lf 3227925) (lf 5903651734897633214476) (lf 3227925) (lf 3227925))) (node (node (lf 18143888220177) (lf 1026943869403299936) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953559221) (lf 1026915279751970860) (lf 12953559221) (lf 12953559221)) (node (lf 17248821409) (lf 9150620998433449492552) (lf 17248821409) (lf 17248821409)) (node (lf 3408193) (lf 999900282278887444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266635) (lf 909828290536620064) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1116976278525132824) (lf 11879637157) (lf 11879637157)) (node (lf 47834058006599) (lf 8855473082258443518004) (lf 47834058006599) (lf 47834058006599)) (node (lf 110621361578709332567638062) (lf 136347898544234) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 891820490707484740) (lf 1543675923)) (node (lf 16040583343) (lf 8412526031313100505116) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1116992771602710582) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 107764488110088) (lf 2105533) (lf 2105533))) (node (node (lf 12416393367) (lf 1080969471201902603) (lf 12416393367) (lf 12416393367)) (node (lf 11437512784544503578646) (lf 9150611967044938924060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843401) (lf 8855401031261475225664) (lf 1843401) (lf 1843401)) (node (lf 3440925) (lf 7010510422517748121612) (lf 3440925) (lf 3440925))) (node (node (lf 106113677893777) (lf 1080989263955099748) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672815) (lf 1026915281496997932) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778560549) (lf 123153758814284) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 7674566193072293806102) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 999900282413105174) (lf 548899)) (node (lf 15235063971) (lf 136347898544139) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 1035926877187293236) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941351) (lf 1008923972731666518) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 1008889885857349643) (lf 7674728330355460833316) (lf 6346382602072256233604)) (node (lf 1417261) (lf 1008889885857775640) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 882786895388639240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537312403) (lf 98964502642699) (lf 8191246189211708604484) (lf 10537312403)) (node (lf 106114751766673) (lf 1008892084880883740) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 136347495530554) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227907) (lf 999913472794427400) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 1117002668079775816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191321466306588) (lf 1116998269160849472) (lf 191321466306588) (lf 191321466306588)) (node (lf 3457325) (lf 8781541968785162420236) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7305631313796454940698) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 774702703892070424) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933327044768) (lf 8486403092794760036404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584129097) (lf 1026943868799320160) (lf 7584129097) (lf 7584129097))) (node (node (lf 1187975) (lf 900805696441352220) (lf 936849888971980842) (lf 1187975)) (node (lf 103915460010125) (lf 1008889887871205400) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1008906378532192310) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 720660604922314760) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 1116992771199516683) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 900805692481929244) (lf 12148170899) (lf 12148170899)) (node (lf 1605780) (lf 1117018059967332410) (lf 1605780) (lf 1605780)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 1008923973335646294) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 9150449846254446313516) (lf 136902151184565) (lf 136902151184565)) (node (lf 123160269340878) (lf 8486511190180933402696) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473719) (lf 7674566191972782178324) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 7674593220167616217120) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 7379517368183718068248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505150469) (lf 9150548929844295155764) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856929895) (lf 1117018059967381604) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 1071957878195994672) (lf 5435957257)) (node (lf 4228243495) (lf 774704902915325980) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 8486529194683838267446) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 891803990382395400) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 136347495383051) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 8855401011470265925660) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 9150485886046581620800) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 7305604284502109274124) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 1035951066443415563) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 1116987273641558060) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 109959619362888) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7674737328758622568468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 123154362793995) (lf 7231979448788838760480) (lf 1138699)) (node (lf 101166882275492) (lf 8265006119719660945432) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821732469624815622) (lf 1116991671688314932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957436235982) (lf 693631310173929480) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 98959939239947) (lf 909835988728627270) (lf 1812127763)) (node (lf 35737416605713) (lf 9150395794262824747036) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 1026926274868150330) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 122058139484168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302635278484) (lf 109960223096904) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107957927) (lf 9150620974244193681436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1646745) (lf 8486511185782886891584) (lf 1646745) (lf 1646745)) (node (lf 3277089) (lf 7305676342096147333132) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454617) (lf 1117018061242564708) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691372719) (lf 1116987273641803820) (lf 106115691372719) (lf 106115691372719)) (node (lf 129757741859012) (lf 1117018059967332428) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391821) (lf 6494001593950499291158) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 6494019608349008805910) (lf 90117)) (node (lf 1008911880453062800) (lf 1117019160754192486) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12819284142) (lf 819754093328646196) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 126452293746764) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 819738704125280280) (lf 7674728328156437577760) (lf 1155211)) (node (lf 12349472932) (lf 864774699795087384) (lf 12349472932) (lf 12349472932)) (node (lf 127007486189767) (lf 900819985864540214) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 882782497342062600) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403111059) (lf 98961147199499) (lf 1071967774337515594) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 819740899189112860) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412361) (lf 1008916274136809530) (lf 53331750412361) (lf 53331750412361)) (node (lf 14093884494345342271550) (lf 1071961172301299720) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10404224882845061103626) (lf 1008916277022687304) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 7379508371979579588652) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711753881) (lf 8486529200181396406336) (lf 16711753881) (lf 16711753881)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3457381) (lf 7305793441184017317910) (lf 1335429)) (node (lf 15235113123) (lf 7379400274593406222360) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171377) (lf 864790089602433076) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071983720075411622) (lf 9150621006130030886998) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139271) (lf 1080947480969019403) (lf 882806693175001126) (lf 139271)) (node (lf 1351106279510458404) (lf 83571340050456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 4899528713) (lf 864791192469504054) (lf 4899528713) (lf 4899528713)) (node (lf 1085498367919390896) (lf 720658405899026440) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99516071190661) (lf 100060658843659) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607889) (lf 85770363158556) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 1117010363385823290) (lf 132505178546321) (lf 132505178546321)) (node (lf 3482023) (lf 6051198665889813790732) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 125351037075463) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 864785690750566444) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 109958276939848) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 7305586274501646270484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 7010528444612839030810) (lf 4630585349)) (node (lf 12148056197) (lf 774702707247513624) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 963869282075770932) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 1080987063388291168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 1026906486007955484) (lf 7453340383171314171946) (lf 1433735)) (node (lf 8707709976289488486540) (lf 9150620972045170425880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113263322349706) (lf 8265105215404137693238) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 882793492458504200) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 109960223064122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 8855337961075482624028) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 136347495776314) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 828744804203675660) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1080981567373705302) (lf 4228112411) (lf 4228112411)) (node (lf 16711622809) (lf 8486403088396713525292) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457250336) (lf 8486529204579442917448) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 6494019607249497178132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3359103) (lf 828759099197227040) (lf 319495)) (node (lf 15503515811) (lf 9150404799263056248856) (lf 15503515811) (lf 15503515811)) (node (lf 15369576645) (lf 9150593965840568942644) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324327) (lf 1080990361923174502) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456909) (lf 94567060308012) (lf 8781587024572645507120) (lf 11879456909)) (node (lf 12819243183) (lf 8855211860285916020764) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 8855473083357955145782) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 891806189405683720) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 105562176585792) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 846776247694688404) (lf 1008892085552283676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040023) (lf 1035933474257207360) (lf 2040023) (lf 2040023)) (node (lf 3490073) (lf 7305631306099873546252) (lf 3490073) (lf 3490073))) (node (node (lf 87046201075363972919820312) (lf 1117015861950873696) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356244511) (lf 8486511174787770613804) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 1035945568885194828) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 828747003898052630) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286727) (lf 3293533) (lf 828759098526138390) (lf 286727)) (node (lf 2885984291) (lf 8456585227) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 9150404814656219037748) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365639) (lf 131949851967564) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 864774700399067160) (lf 8781559994178788212768) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8412616101106624823320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 1026920777309962294) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856716849) (lf 675621309442588680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 1008905281906409524) (lf 7305793463174249873470) (lf 1220629)) (node (lf 132503030849709) (lf 8855256896282189807644) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 1080973869248479290) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952545) (lf 999906875724562440) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 1035937874518523976) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1818778) (lf 1026926276613275712) (lf 1818778) (lf 1818778)) (node (lf 3162411) (lf 1071957875780075532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3342697) (lf 7674737329858134196246) (lf 1597575)) (node (lf 55528894341157) (lf 8486204919017992585240) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 8486367063997741006900) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584145509) (lf 9150666042126304673878) (lf 7584145509) (lf 7584145509))) (node (node (lf 253963) (lf 1116976279800709144) (lf 999900283486847014) (lf 253963)) (node (lf 97318390292645) (lf 9150548914451132366872) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416009) (lf 8412616117599299239990) (lf 5436416009) (lf 5436416009)) (node (lf 974947) (lf 101165136265224) (lf 974947) (lf 974947))) (node (node (lf 12147990677) (lf 1008906378532012043) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 8265006121918684200988) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360086160) (lf 123152416636986) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 7114162187) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288719513) (lf 94565114003500) (lf 106115288719513) (lf 106115288719513)) (node (lf 12913288357932668928030) (lf 8265105225299742343240) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424565) (lf 7010456383720266088468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 855785094605422618) (lf 2483200005)) (node (lf 125905692565637) (lf 8412526029114077249560) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 98963160662068) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 1080987064327864416) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 1080949681536499740) (lf 7674728333653995716650) (lf 1187857)) (node (lf 3288719403) (lf 83571340296216) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 963870384271835190) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 765702099425329160) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 117653516009483) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740197) (lf 1026906483658948636) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 900825483691229248) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326223) (lf 7453160222693544607756) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1117010363385823243) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 900814491930394668) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 1026930674659786824) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309887) (lf 855785094202769428) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3473791) (lf 855785095008075808) (lf 1630343)) (node (lf 127005875298467) (lf 83567984459800) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026930679425286276) (lf 8855464075059188760628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438291535) (lf 1080990362862747750) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 936853188446388286) (lf 14027202705)) (node (lf 16040452267) (lf 810733699934355484) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1116992771199942710) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 891809487940616200) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893333) (lf 1008911876090232843) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 8486529180390187106332) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711868617) (lf 8265105220901695832128) (lf 16711868617) (lf 16711868617)) (node (lf 3277083) (lf 7305649320498383061004) (lf 3277083) (lf 3277083))) (node (node (lf 88521223381137) (lf 123153758814219) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823350956063) (lf 8486529189186280128556) (lf 69823350956063) (lf 69823350956063)) (node (lf 1035953273856082082) (lf 1035951066443415628) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375433) (lf 7010483406417541988374) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 891813891356016662) (lf 548875)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421873) (lf 98961147248692) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526567) (lf 1008923971389489238) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 83567984181259) (lf 7305703376888051138596) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 9150485864056349065240) (lf 95669055742090) (lf 95669055742090)) (node (lf 8486466157489772093574) (lf 1116992771199549494) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192107185) (lf 765693303332175880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182728842672787832836) (lf 1116991672695062580) (lf 8781541996272953114686) (lf 10182728842672787832836)) (node (lf 12953460909) (lf 900805692213379100) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 125351037075514) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 999907975236206600) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 1080973870792310856) (lf 1946378261) (lf 1946378261)) (node (lf 135801968320663) (lf 7379517379178834346028) (lf 135801968320663) (lf 135801968320663)) (node (lf 794701) (lf 1080969471202246720) (lf 794701) (lf 794701)) (node (lf 3375405) (lf 8781505939988143390732) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3457387) (lf 6272613645666841002010) (lf 1335443)) (node (lf 12148056227) (lf 702645113209454616) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545776) (lf 7896107282434980642868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145481) (lf 1026943867457142880) (lf 7584145481) (lf 7584145481))) (node (node (lf 647215) (lf 819740903148535836) (lf 855785095679164458) (lf 647215)) (node (lf 97318390243469) (lf 1008889886529028120) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 9150485880549023481910) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 936831191234035720) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1080963973643681803) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 8855301932278463594524) (lf 3691405331) (lf 3691405331)) (node (lf 5839151171) (lf 1035953265466703930) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228684) (lf 136347495530507) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136901614297241) (lf 864785691555921964) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321423) (lf 9150548940839411433544) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 828750302298767380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 7305649331493499338784) (lf 13221601413)) (node (lf 56628540203047) (lf 810731504266543128) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336097181763) (lf 8265105214304626065460) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 9150621013826612281444) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 909828291610361904) (lf 5435957261)) (node (lf 3154468903) (lf 774704901707366428) (lf 3154468903) (lf 3154468903)) (node (lf 5167947789) (lf 8855446061760190873654) (lf 5167947789) (lf 5167947789)) (node (lf 7986667575) (lf 936838887815544840) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870386017198214) (lf 126450682773515) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99517816152213) (lf 85770363306012) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650887) (lf 8486403099391829803072) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 6272586616372495335436) (lf 3277077) (lf 3277077))) (node (node (lf 35736342732825) (lf 1026943867054456843) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559213) (lf 1035922479140929580) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 1035937873914544200) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440961) (lf 1071957876316946452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064075) (lf 936849888300892192) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 83571339903000) (lf 12416508069) (lf 12416508069)) (node (lf 56630687899719) (lf 9150620987438333214772) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332299202606) (lf 1117024657439916144) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 909834889216999492) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 8486313007608072929308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 900825483422728250) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 108863999754248) (lf 1941693) (lf 1941693))) (node (node (lf 10805780629) (lf 1116998268757737483) (lf 10805780629) (lf 10805780629)) (node (lf 11437512780695877238806) (lf 1026906485403975708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040033) (lf 9150548936441364922432) (lf 2040033) (lf 2040033)) (node (lf 3178785) (lf 8191102043237306908684) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938193) (lf 1080989262411497483) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216672799) (lf 8855473077860397006892) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 1035953265466703948) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 8191075027137100775446) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 1071957876451164182) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 136348771008632) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744825) (lf 1080962874132086836) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 702640716170477700) (lf 1026904286984699928) (lf 7674737337554715590692) (lf 702640716170477700)) (node (lf 26941055131685) (lf 1026904284635693080) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 8412580088802280210486) (lf 4899528773) (lf 4899528773)) (node (lf 132507057660081) (lf 891794094777597960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 100059450884107) (lf 8191291226307494019142) (lf 12147925139)) (node (lf 132504104607917) (lf 1026906483658801180) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 8456339514) (lf 132505178595529) (lf 132505178595529)) (node (lf 3252619) (lf 1071971067906097160) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 109960223506504) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076626847213796245654) (lf 8412535047308448284716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 963880277192048712) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8781650055176219508748) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309935) (lf 7674566195271317061658) (lf 1089541)) (node (lf 125906229436579) (lf 7895981166252251250712) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602263833815416992) (lf 900818888634728500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121000009) (lf 1035951066711900256) (lf 8121000009) (lf 8121000009))) (node (node (lf 1433745) (lf 85767007469579) (lf 999900283755282474) (lf 1433745)) (node (lf 130303739076749) (lf 8486529178191163850776) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175202411205714526218) (lf 1026920777310109750) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 891797393312530440) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 100064618856502) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 8265042150715703230492) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 125352782102586) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 5903633720499123699724) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1008923970718318603) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 864785694911365164) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1008916274808094792) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 6272631656766815633428) (lf 3522871) (lf 3522871)))) (node (node (node (lf 882795696851353733) (lf 3539321) (lf 7010528447911373914144) (lf 882795696851353733)) (node (lf 10847144912193109417990) (lf 7896026202248525037592) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953832472922519257092) (lf 8412724202890844700724) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826572574827) (lf 125352782151780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 819749693805658123) (lf 7305766433879904206896) (lf 3288604689)) (node (lf 7449468967) (lf 7895981168451274506268) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1026920777712959542) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 936839987327189000) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 136348770959418) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 9150548916650155622428) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 900825487046672448) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 7674539165976971395084) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 123152416636939) (lf 35736342700049) (lf 35736342700049)) (node (lf 12684992669) (lf 94566456328236) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 9150666034429723279432) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 8191246162823429537812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 702645113813434392) (lf 7305766425083811184672) (lf 106507)) (node (lf 101166882275492) (lf 8412580072309605793816) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 9150666023434607001652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235950) (lf 720652908340805640) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570224147) (lf 864790088797028363) (lf 936857586492899398) (lf 5570224147)) (node (lf 62126769446957) (lf 810733703289798684) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1035933474257109050) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640414) (lf 130854232637448) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 963880280480464968) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 1116978477548781596) (lf 101717107957911) (lf 101717107957911)) (node (lf 2039961) (lf 1008911876761583680) (lf 2039961) (lf 2039961)) (node (lf 3195173) (lf 8191120057635816423436) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454609) (lf 125352782102539) (lf 123708011454609) (lf 123708011454609)) (node (lf 105565935550638) (lf 9150666019036560490540) (lf 105565935550638) (lf 105565935550638)) (node (lf 129757741858980) (lf 125352782102604) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440973) (lf 828753600967917590) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 828755799991205910) (lf 155653)) (node (lf 1008911880453030032) (lf 126452293746699) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 131948912394316) (lf 7449927751) (lf 7449927751))) (node (node (lf 1269899) (lf 83571943882776) (lf 8781532972581023940640) (lf 1269899)) (node (lf 1400875) (lf 900803493458673688) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 100060658876470) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 891789696731021320) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1008905279020367879) (lf 999913478834339920) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 8264961085922410414108) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843434569) (lf 1026930672914726970) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 891820483057057800) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 1026930675263766600) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669479) (lf 810742496027377708) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867253129368) (lf 1026926275271098432) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3260711) (lf 891813890684928012) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3539301) (lf 7453367393773962166294) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7895909108658213191704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557171361) (lf 7896071253637961613364) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108012517094375590) (lf 1035945570495938646) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 1116976278524854279) (lf 891813892429758502) (lf 253969)) (node (lf 1351106279510458380) (lf 8265105198911463276568) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436416069) (lf 900819986133090358) (lf 5436416069) (lf 5436416069)) (node (lf 9445818464107209818288) (lf 738672804676943880) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 963870384875814966) (lf 12147957909) (lf 12147957909)) (node (lf 8855301943827497320592) (lf 7379562406379015110684) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 117656200593466) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 6124985642184786214924) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 125351037075467) (lf 103914386186381) (lf 103914386186381)) (node (lf 101717107974297) (lf 900814488306401324) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364418639) (lf 1080973869248512072) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326257) (lf 7674521155976508391444) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 7453250302382673575962) (lf 1409392645)) (node (lf 15369412773) (lf 7379508360984463310872) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1008905279020564532) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 1117015860944126048) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695879) (lf 1026906483658555403) (lf 7674701312056231444522) (lf 1695879)) (node (lf 8707709974640019669132) (lf 1035911485635477528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 8412679167994082541622) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 891800691847462920) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615582834835) (lf 109955995090955) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 9150485866255372320796) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907479) (lf 1117024657037197370) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244303) (lf 7010438364923710062604) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1080981565829988363) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405433594008) (lf 900814490588217388) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321425) (lf 1026930673317609544) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 7010528441314304147476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3383707) (lf 7305703374689027883040) (lf 581639)) (node (lf 12282355879) (lf 819738703521300504) (lf 12282355879) (lf 12282355879)) (node (lf 13490495621) (lf 1008905281033994292) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833839) (lf 1117019159479009382) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 94563100622859) (lf 882809992917844030) (lf 14026940557)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 936842186350477320) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527668744) (lf 105558217064459) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846777897163456660) (lf 8855446047466539712540) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761433) (lf 1080969471202000960) (lf 1761433) (lf 1761433)) (node (lf 3162395) (lf 7453205258689818394636) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919820304) (lf 1117015860944044043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956091) (lf 8855446056262632734764) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 1080981565829988428) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7010456384819777716246) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3211615) (lf 7674638250666331865110) (lf 548871)) (node (lf 3422855203) (lf 1117024657037197319) (lf 3422855203) (lf 3422855203)) (node (lf 1441187619047604256) (lf 819754096684089396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 136347898544204) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 42334217805837) (lf 864774695634010123) (lf 8781587015776552484896) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 8486403077401597247512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7896134315035445444742) (lf 1035927976698921014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7583965233) (lf 693635708220506120) (lf 7583965233) (lf 7583965233))) (node (node (lf 29138736029715) (lf 1026919677798285323) (lf 7674728344649111994430) (lf 29138736029715)) (node (lf 12953460911) (lf 9150404801462079504412) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 1117002666804314170) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952513) (lf 1071964470836232200) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 1035937874786959432) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 9150395803058917769260) (lf 105015642742935) (lf 105015642742935)) (node (lf 14899822746) (lf 8855473088855513284672) (lf 14899822746) (lf 14899822746)) (node (lf 3195179) (lf 7231979437793722482700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3359083) (lf 8191246163922941165590) (lf 1204363)) (node (lf 55528894275589) (lf 702645111867277336) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695649) (lf 8855301945472603127860) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121016421) (lf 1080981566769725526) (lf 8121016421) (lf 8121016421))) (node (node (lf 385035) (lf 83571944439832) (lf 1071957877524906022) (lf 385035)) (node (lf 97318390292621) (lf 963853891597418520) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101424440460528091144) (lf 8486403093894271664182) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 974899) (lf 855766396733407240) (lf 974899) (lf 974899))) (node (node (lf 12147925125) (lf 1026920777309929483) (lf 12147925125) (lf 12147925125)) (node (lf 3557187603) (lf 8412580074508629049372) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069898670224) (lf 1080987063388209210) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 131948912148491) (lf 103914386137229) (lf 103914386137229)) (node (lf 136902151184567) (lf 1116987273641410604) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424395685918) (lf 8412679177889687191624) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473717) (lf 7305604288900155785236) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 909828290133966874) (lf 4630683653)) (node (lf 125906229436549) (lf 8486313005409049673752) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 1080962874132234292) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 1117015861346893920) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 1080949679992307723) (lf 7674737340853250474026) (lf 1140957193)) (node (lf 3288719399) (lf 9150666008041444212760) (lf 3288719399) (lf 3288719399)) (node (lf 5436448837) (lf 8412724203990356328502) (lf 5436448837) (lf 5436448837)) (node (lf 8523800631) (lf 792723697592205320) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 123154362794042) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973740181) (lf 1035913683047907356) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248573974) (lf 7896107289032050409536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178773) (lf 7674521151578461880332) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 117656200593419) (lf 1318945) (lf 1318945)) (node (lf 1414164371814563866) (lf 963864884029259820) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821457) (lf 1035937872572366920) (lf 17248821457) (lf 17248821457)) (node (lf 3350935) (lf 891813891221798932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 882806692772347936) (lf 40133852209157)) (node (lf 127005875364007) (lf 1008889885857628184) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9150611980239078457396) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 1117019159881777254) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 936845490254913676) (lf 1116987273641295879) (lf 999903583229689918) (lf 936845490254913676)) (node (lf 12819226791) (lf 7896017197248293535772) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 9150666024534118629430) (lf 14027448523) (lf 14027448523)) (node (lf 140754200477880) (lf 936845484885409800) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715631349911) (lf 1035933474257109003) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437260579116744491030) (lf 1026906484061798428) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430052505) (lf 8412679173491640680512) (lf 14430052505) (lf 14430052505)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467))) (node (node (lf 106113677893785) (lf 123154631475296) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576148527) (lf 8855464070661142249516) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1080987063388209228) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7305631311597431685142) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 909828289865531414) (lf 286739)) (node (lf 11476967587) (lf 131949851967499) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 1008905279020417076) (lf 106115691421857) (lf 106115691421857)) (node (lf 127008828350631) (lf 8855446079352376918102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 963853892201398296) (lf 7231979450987862016036) (lf 95118293082253)) (node (lf 94569476931722) (lf 900803496814116888) (lf 94569476931722) (lf 94569476931722)) (node (lf 8486466157489704943750) (lf 7379562420672666271798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419363537) (lf 101165002031112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190675) (lf 1116991671687872523) (lf 8781587032269226901566) (lf 99516071190675)) (node (lf 11879686289) (lf 85767007715356) (lf 11879686289) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 126450682921018) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 1071965570347876360) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 1080973869248479243) (lf 18143888187405) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 819749695282135084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794653) (lf 1116998268758081600) (lf 794653) (lf 794653)) (node (lf 3391789) (lf 7674737324360576057356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3539307) (lf 828750302701420570) (lf 1597587)) (node (lf 15369281699) (lf 7084324427007554584600) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545760) (lf 8265042163909842763828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121016393) (lf 8855464099248444571744) (lf 8121016393) (lf 8121016393))) (node (node (lf 81605370723245044590002182) (lf 85765799510027) (lf 891813892698193962) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8855446045267516456984) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 900819989488533558) (lf 14027399365) (lf 14027399365)) (node (lf 1666396739890462770) (lf 999881586956746760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238650343447) (lf 1116992771199516679) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 9150449837458353291292) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 125351439925306) (lf 5839151123) (lf 5839151123)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 846763051944411276) (lf 136348770959436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162959) (lf 963880279876485192) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408183) (lf 7010483405318030360596) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 828753601639006240) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 819738698957897752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 8412679166894570913844) (lf 55530505150531) (lf 55530505150531)) (node (lf 131957302001836) (lf 1035953267077333092) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 936849889374634032) (lf 2214731785)) (node (lf 4228243499) (lf 7084324429206577840156) (lf 4228243499) (lf 4228243499)) (node (lf 12248998395249496195084) (lf 9150593966940080570422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130791) (lf 101166210138120) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 131948912001035) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 900825485704495168) (lf 14430036119) (lf 14430036119)) (node (lf 3162391) (lf 828747003226963980) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 1035951066443415559) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559197) (lf 94565114150956) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564843680) (lf 1080973869248757832) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473729) (lf 7305766418486741418004) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143286557491204) (lf 9060319243) (lf 999900283084193824) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 7379562404179991855128) (lf 12416589991) (lf 12416589991)) (node (lf 98530627489893313900199942) (lf 1035926878798266420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058063) (lf 666609712007053320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 94566456066059) (lf 936856486981271620) (lf 3422724115)) (node (lf 1450033) (lf 810733701947621404) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 963875879145439290) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 111063023042568) (lf 17181802684) (lf 17181802684))) (node (node (lf 12416393365) (lf 1116998270033264704) (lf 12416393365) (lf 12416393365)) (node (lf 11437512784544503480342) (lf 1035913683316555804) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843353) (lf 963875881829974080) (lf 1843353) (lf 1843353)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454621) (lf 1117018060974129252) (lf 123708011454621) (lf 123708011454621)) (node (lf 96111964126363120197550110) (lf 9150620983040286703660) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497681061) (lf 125351439925324) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260747) (lf 6272631657866327261206) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 7305766419586253045782) (lf 1106053)) (node (lf 12013854883) (lf 6346382606463792283672) (lf 12013854883) (lf 12013854883)) (node (lf 106115691323553) (lf 1116991671687921716) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805189808295) (lf 8855464093750886432854) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 1035911486239457304) (lf 828755801064947750) (lf 774698310208405636)) (node (lf 26941055131661) (lf 1035911484024651800) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 8486367065097252634678) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419117745) (lf 936830091722391560) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 86321931657349) (lf 864791188308672523) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460881) (lf 1035913683047759900) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353743) (lf 1008923970718318650) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 109959619084299) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 8855256905078282829868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 1008916274136842312) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 6124994653782087483412) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3342703) (lf 6272640667264605274138) (lf 872488965)) (node (lf 12148121765) (lf 8264916047727113371672) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 8855337974269622157364) (lf 4765294659) (lf 4765294659)) (node (lf 8121098313) (lf 8855473106447699329120) (lf 8121098313) (lf 8121098313))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1071957877793341482) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8855464059666025971736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291179273090748661770) (lf 1035927976699068470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16510632114) (lf 747685501624123400) (lf 16510632114) (lf 16510632114))) (node (node (lf 84022336846697872777953286) (lf 100064014286859) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 8412616103305648078876) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 1080990361923141690) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260685) (lf 6051207673089068548108) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 1026938371845161046) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 900814488574951468) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 8855446071655795523656) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 6493992585651732906004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3187075) (lf 7674611234566125731872) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 8264961083723387158552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495683) (lf 8486511179185817124916) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929871) (lf 9150666049822886068324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 94561892663307) (lf 7305793455477668479024) (lf 5436088337)) (node (lf 7449600047) (lf 8264916049926136627228) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 8855464076158700388406) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 792726996127137800) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 8456192011) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 963856090620674076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553853078) (lf 963875879145537600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293463) (lf 6272613637970259607564) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 1080987064931844192) (lf 53330676293657) (lf 53330676293657)) (node (lf 864795044384964764) (lf 8855401020266358947884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7181492323) (lf 1080973870188331080) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 7674755343157132083220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 774702707851493400) (lf 7453340377673756033056) (lf 221195)) (node (lf 11812520100) (lf 8486367048604578218008) (lf 11812520100) (lf 11812520100)) (node (lf 98531217821735768159698950) (lf 1080962875072053300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 738667307118723080) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 900818890580885556) (lf 999907981276201030) (lf 10134659219)) (node (lf 62125695672337) (lf 819740897981153308) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 1116998268757737530) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640382) (lf 882809985133166600) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85231410240267290920763402) (lf 1008916274136809479) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091751) (lf 9150666010240467468316) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950537) (lf 8855446067257749012544) (lf 16711950537) (lf 16711950537)) (node (lf 3227941) (lf 8781415867995595816972) (lf 3227941) (lf 3227941))) (node (node (lf 864779649611399312) (lf 1080990363466727526) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12886466742) (lf 1116987274044571692) (lf 12886466742) (lf 12886466742)) (node (lf 125909249589412) (lf 126450951569484) (lf 125909249589412) (lf 125909249589412)) (node (lf 3178833) (lf 7231871356900223533078) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 7010528442413815775254) (lf 286725)) (node (lf 1335331) (lf 136347495776267) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 8412535051706494795828) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927719) (lf 136347495776332) (lf 7449927719) (lf 7449927719))) (node (node (lf 1400971) (lf 83566776221707) (lf 7674737335355692335136) (lf 1400971)) (node (lf 58827831877675) (lf 7896107267041817853976) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486173379) (lf 963870381587251254) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211025) (lf 909804095508938760) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013756563) (lf 1008905281637974068) (lf 1071971072872398928) (lf 12013756563)) (node (lf 11879702701) (lf 8412535038512355262492) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 1035937872303685690) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018081) (lf 909834881834975240) (lf 17249018081) (lf 17249018081))) (node (node (lf 85772310036618) (lf 1026930675532202056) (lf 85772310036618) (lf 85772310036618)) (node (lf 105015642841255) (lf 8264952087519248678956) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966939803) (lf 8855464081656258527296) (lf 14966939803) (lf 14966939803)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3211625) (lf 7674728322658879438870) (lf 1204359)) (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 8265006135112823734324) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720617126) (lf 1080981565830152278) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 1116976279532273688) (lf 909828290939273254) (lf 385041)) (node (lf 1351104630041640972) (lf 8412679151501408124952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731607728) (lf 747680004065902600) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 99516339626117) (lf 1008906378532012039) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 864776895462899740) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 1026943867054456890) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3547567) (lf 6272559594774731063308) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 125353654517836) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297269) (lf 94563100737580) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364418591) (lf 1117002666804346952) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 6272586620770541846548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 7674611231267590848538) (lf 2483134469)) (node (lf 15369281669) (lf 810731500911099928) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 1026919677798481972) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 123153758896224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 8191210146121038413866) (lf 1695919)) (node (lf 8707709976289488437388) (lf 1080947480969691160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448843) (lf 8855401025763917086774) (lf 5436448843) (lf 5436448843)) (node (lf 8121147447) (lf 936836688792256520) (lf 8121147447) (lf 8121147447))) (node (node (lf 118207768879251) (lf 109960491499578) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 900805695837372444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 131949851967546) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 7231799293808627335180) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1117010363385823239) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 8855337969871575646252) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 8855464086054305038408) (lf 17248821471) (lf 17248821471)) (node (lf 3211583) (lf 7305676346494193844244) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 3408255) (lf 7674638256163890004000) (lf 1237127)) (node (lf 15503581351) (lf 864774695634288664) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 8486529193584326639668) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324303) (lf 126452293779558) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 94567328743468) (lf 891817192172601406) (lf 11879587985)) (node (lf 11745452199) (lf 810733698726395932) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 1071950177184858120) (lf 17249018103) (lf 17249018103))) (node (node (lf 88520954929301) (lf 963875879145439243) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 15101255881) (lf 1116998268757835840) (lf 15101255881) (lf 15101255881)) (node (lf 3195163) (lf 7674566187574735667212) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919787536) (lf 1117015862219309152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356211743) (lf 9150593961442522431532) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 1117010363385823308) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 6125039690877872898070) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 855785094336987158) (lf 155659)) (node (lf 2886000675) (lf 1117024658043895920) (lf 2886000675) (lf 2886000675)) (node (lf 175926222913568) (lf 864790088797077556) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 8412724221582542372950) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 900803497418096664) (lf 828753601907441700) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 900803495471939608) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8486430125394151096454) (lf 100062672142390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792661942320) (lf 720657306387382280) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29139004497941) (lf 1035926877187244043) (lf 7674737351848366751806) (lf 29139004497941)) (node (lf 16174686383) (lf 819740902544556060) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 109959619084346) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248821441) (lf 909835981346619400) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830107) (lf 109960223342664) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322663) (lf 819749694074175532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1654938) (lf 9150620994035402981440) (lf 1654938) (lf 1654938)) (node (lf 3260715) (lf 7305766414088694906892) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3391851) (lf 8781541974282720559126) (lf 1335435)) (node (lf 10773348923200854310916) (lf 8855139800492854706200) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197630113) (lf 9150449850652492824628) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040457) (lf 1117010363788755030) (lf 6913040457) (lf 6913040457))) (node (node (lf 385055) (lf 83571339624459) (lf 7674737338654227218470) (lf 385055)) (node (lf 95119232770189) (lf 8412724187497681911832) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 900819988146356278) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 882787994900283400) (lf 811091) (lf 811091))) (node (node (lf 6641530511650192507012) (lf 1035927978913873974) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 8486367050803601473564) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 1117015860944044090) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 720662262378037388) (lf 131950724382796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639129) (lf 94566456180780) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357382309134366) (lf 8486466154184659615816) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506485) (lf 7674539170375017906196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 7453340374375221149722) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8855247886883911794712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1017924579749298371) (lf 1116991671688069172) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 16175177957) (lf 1035953265735155812) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1116978477548142599) (lf 855785096081817648) (lf 2214731789)) (node (lf 4228259887) (lf 1116976278928293912) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 8486511180285328752694) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 882795691481792520) (lf 7986798679) (lf 7986798679))) (node (node (lf 963853893275631750) (lf 123154631229498) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995749) (lf 1080949679992700956) (lf 103915996995749) (lf 103915996995749)) (node (lf 14967038151) (lf 8265042170506912530496) (lf 14967038151) (lf 14967038151)) (node (lf 3195157) (lf 8781325796003048243212) (lf 3195157) (lf 3195157))) (node (node (lf 35736342749209) (lf 1026943867054456839) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414162721943142426) (lf 1008900880974053420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101206689) (lf 8855473093253559795784) (lf 15101206689) (lf 15101206689)) (node (lf 3375425) (lf 936849887495585812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 891813892027105312) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 1026904284635545624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 1026919679543509044) (lf 47833655337027) (lf 47833655337027)) (node (lf 110620845065368920025317422) (lf 1117024657037197418) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 1071961177267748926) (lf 1204243)) (node (lf 16040452263) (lf 8264952078723155656732) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 1080963974583681078) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 104465953177608) (lf 2105581) (lf 2105581))) (node (node (lf 10805780631) (lf 105560230330379) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 8855464061865049227292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711868569) (lf 963875880487796800) (lf 16711868569) (lf 16711868569)) (node (lf 3326235) (lf 828753600296828940) (lf 3326235) (lf 3326235))) (node (node (lf 123705863938201) (lf 1035953267681312868) (lf 123705863938201) (lf 123705863938201)) (node (lf 69823216705591) (lf 9150611975841031946284) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806309) (lf 1117015860944044108) (lf 6778806309) (lf 6778806309)) (node (lf 3162443) (lf 7453205264187376533526) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 936849887629803542) (lf 548883)) (node (lf 12013838499) (lf 136347898544135) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 1026919677798334516) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 9150593984532266614870) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 1008889888475185176) (lf 7305793448880598712356) (lf 95118293049477)) (node (lf 95668988559498) (lf 963853888912982040) (lf 95668988559498) (lf 95668988559498)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 141303419363505) (lf 855765297221763080) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 7674737355146901635140) (lf 99516339626131)) (node (lf 16174686381) (lf 963856087936090140) (lf 16174686381) (lf 16174686381)) (node (lf 101553901350691461298454544) (lf 131948912148538) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 936859778536783880) (lf 3195139) (lf 3195139))) (node (node (lf 2214830101) (lf 1117002667811340360) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651925158) (lf 7896026213243641315372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 630813) (lf 9150666030031676768320) (lf 630813) (lf 630813)) (node (lf 3440941) (lf 8191246158425383026700) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3162479) (lf 7010483408616565243930) (lf 1597603)) (node (lf 99517413499043) (lf 7379472332187444281368) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595480224) (lf 8412616116499787612212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098341) (lf 9150612004428334268512) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187979) (lf 864776894657298443) (lf 909828291207708714) (lf 1187979)) (node (lf 130304007577741) (lf 9150593950447406153752) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362699792580) (lf 963870381587398710) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023651) (lf 1071939182068416520) (lf 2023651) (lf 2023651))) (node (node (lf 47830836387863) (lf 1116992772206690358) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 864776898818342940) (lf 12148170915) (lf 12148170915)) (node (lf 1613973) (lf 1080989262411497530) (lf 1613973) (lf 1613973)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413179532) (lf 8456339467) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115288703129) (lf 8412580083304722071596) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038159) (lf 8412724213885960978504) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 7305631310497920057364) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 7305658338692754096160) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505183301) (lf 8855401024664405458996) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 1080989262411546724) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 85770362912779) (lf 999900284157935664) (lf 3288473609)) (node (lf 7449468971) (lf 7379472334386467536924) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1008906380545622070) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 882796790993436680) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 136347495383047) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 8412679153700431380508) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650839) (lf 8855337980866691924032) (lf 16577650839) (lf 16577650839)) (node (lf 3211543) (lf 7010456379322219577356) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 1035951068658057312) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 1080958476085723180) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1117002666804592712) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143287027277830) (lf 117656804573195) (lf 1071957877122252832) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 7896071238244798824472) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 1080962874132480052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 675616911396012040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570207763) (lf 819754091852234763) (lf 1071964475802632260) (lf 5570207763)) (node (lf 35737416622125) (lf 8855247889082935050268) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 1008911876090232890) (lf 14966972619) (lf 14966972619)) (node (lf 69826975096895) (lf 114361557975048) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416458905) (lf 105561572507659) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091763) (lf 8855473069064303984668) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040009) (lf 8412724209487914467392) (lf 2040009) (lf 2040009)) (node (lf 3244321) (lf 7010528436916257636364) (lf 3244321) (lf 3244321))) (node (node (lf 106113677861009) (lf 1117018059967332363) (lf 106113677861009) (lf 106113677861009)) (node (lf 96114251522628260181950494) (lf 1035922480751755308) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 125909316706469) (lf 1080989262411497548) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 6493992586751244533782) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 7453340372176197894166) (lf 1138821)) (node (lf 15235080355) (lf 6641530511643681980440) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744817) (lf 98964502691892) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846534) (lf 9150611998930776129622) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774704907479523466) (lf 83569997447179) (lf 828759099599880230) (lf 774704907479523466)) (node (lf 24741897609229) (lf 1080947480969445400) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 8855301946572114755638) (lf 5436416071) (lf 5436416071)) (node (lf 1153054011731837136) (lf 999880487445102600) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516339658901) (lf 900819990092513334) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174817457) (lf 1080949679992553500) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 1026938369496236090) (lf 132506252353737) (lf 132506252353737)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638235) (lf 109960491941960) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 9150404810258172526636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 1026930672914759752) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 828744804740546580) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 828753601236353050) (lf 1409359877)) (node (lf 11611185285) (lf 8486276976612030644248) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 9150485879449511854132) (lf 5033730115) (lf 5033730115)) (node (lf 1621357445350457416) (lf 9150621011627589025888) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1433739) (lf 1008892084880637963) (lf 7231979454286396899370) (lf 1433739)) (node (lf 8707709976289488486564) (lf 9150611964845915668504) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12175328513094792527882) (lf 1080963973643862070) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 101165807435784) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 105557411708939) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 819754100241744018) (lf 8486403079600620503068) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470487) (lf 1117019159478976570) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 6272568601973985820684) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 1035945571099918422) (lf 6375612447) (lf 6375612447)) (node (lf 12953526425) (lf 8265042159511796252716) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 9150593976835685220424) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 828753600833699860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3219847) (lf 8191120068630932701216) (lf 73735)) (node (lf 11745419427) (lf 8412535036313332006936) (lf 11745419427) (lf 11745419427)) (node (lf 125907571876035) (lf 1008905279691817012) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826572574823) (lf 1080989263351119972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 7674728336952530599984) (lf 5436219409)) (node (lf 11879702699) (lf 8412490002516081475612) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 9150611981338590085174) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 855777391849848840) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 900825487650652224) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 8412724189696705167388) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1843415) (lf 1008911876090331200) (lf 1843415) (lf 1843415)) (node (lf 3326231) (lf 828750301761896460) (lf 3326231) (lf 3326231))) (node (node (lf 87045020344130017658339344) (lf 1080987063388209163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 1117002667207360584) (lf 7181459523) (lf 7181459523)) (node (lf 3162439) (lf 5903651740395191353366) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 774702701744422923) (lf 7674701306558673305632) (lf 352267)) (node (lf 12349391012) (lf 864774698452910104) (lf 12349391012) (lf 12349391012)) (node (lf 113812943986883) (lf 1116991672091082804) (lf 113812943986883) (lf 113812943986883)) (node (lf 131957436039342) (lf 765688905285599240) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10403094675) (lf 900818886352863243) (lf 1071965575314260038) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 7084369465202851627036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 109956263641146) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 891817184522125320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404098780955983101962) (lf 1008916276754251848) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091735) (lf 1080949680932519964) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101141145) (lf 9150593972437638709312) (lf 15101141145) (lf 15101141145)) (node (lf 3162407) (lf 7305703363693911605260) (lf 3162407) (lf 3162407))) (node (node (lf 1008894837687255184) (lf 1117019160485757030) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12886466734) (lf 7084369478396991160372) (lf 12886466734) (lf 12886466734)) (node (lf 1062975421309026468) (lf 1080990361923141708) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211601) (lf 7305658333195195957270) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p41788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a957c68b0a294ab620381dea557147c35452a98fbe1caa38ec05f01021c7494252a78fb21f5c20752a5875e0e5a93cc44124f147968f280b4a5470b4c8d752a18fc21fc642f87f0a53f021c16f80c8a52f039c064474180be02d43a0885d0e5601cc00391b2a3cf039c0ff45af8df216ba3f1c0b523ce04fa3a2c0b50e821d1442e884d0e561f8c94b8474a53b0e34201529b80d20b840645299894e144a948c1c300fa4a4294bc00900e54a562dd8516a5270dac8e2529181f24a3e1b59208a51b0d9c201528b807a024a944c0d709c249d2942c4d900be1104942528780be4a162508476a507035c273860924e94a063fe8514a4230b4c908527f8b9e14a23a5c74b016949f605a874110ba1cac039527b80be057409f52798c8612fa93bc72f100149d6251871b80be1c6a91ac15d246949ce3a080b4a35346a418151b3a366095a938c12b0a71211643088450d6949be02a835902ea04ba932c05f24c949b61e383f4a4d71cbc3cf526981aa01de02f8076a4cf05d40d85265808201ba931c15d01aa0b348e2526180be469a92fc05f008612a4038525d880e0c0a92dc5bf0a2d471602f91ef10221e1c12a8015000e47128f7c05f0e661d748f751e5a3ca096a92cc2e30805495e3ac8768a39f006c05a91cf0e2d1e464088790a4ab0b9433f525385ca1a0a155c21505554946063852ea49f019c2a8814ea493070c03e9248a49b0854161524b81fa48523f4c7cd0fd149261fa817d0f961db6408876c8e3f1c7c05a47438e8602d28e8c3c7016a47440be524785ca1a7a916c08724594916917840e8557021c1558294a48748340ef52418e5e1cea91fc2e307fd0a2603f8288a47b0f94204523b85be0a5a91cc537096d48de43387bf90c21efa91ac05f01aa06ec0ef813d0eb21dda919c8390f1d48c617683fe8e7f1e44408873ea45f214c3e9522d84360b9c14b5179882e0ff23ded1790f79214e42a88528e931d2405a522b9012206c436522982b20d12913c32b06894896204917fa2fe1ef28c8d1910685488e0fa8436a4431b2c2ce86fea43f0cac1a1521d86861ec43ec885b0dc9486e19783ef0795218e4328863232d486627980c8a42f0dfc201521580ce0dfc0a652078656481a3c5c85d0f15484e107860f04b9484605a91e5235d483e4268782a41b1ddc397c84d0e5d48060319200a41705740ef520980c202d48f38142a40f0d0c8b783caa40b21943de520385d20ffa8f5c3a908051e363c691eb0601480601f806e8e73217c39c51aba3560c0204ec08301391ca639488630dfd47de03f8063041e47dc145878110be1e328f2d1e50f0547fe0fa843aa3fb020c028809d81ca02728f0c06323ed1dfe05a80910e3f1d0442e87368e3b1fa405a871f0e951c563bf87870e2a1c7439587e723c147ee3a280b48e3702d43a087450e2a1c6c39587e323c3478403951f9909a1f8a8fbc20f04ad47d614c809ca3e711042a1847ca3e303a42e78204a3df01bc002813ca3db1ce48f5c85f0f3947a604484ed0191478e8f180b48eb321343ac51e78eb247964268744a3c71d1c8a6813c8f471c743d151e1801211da8efc08301391d5642e8754a3bb018402080d502ba469e03780b5234e1caa8edc8390ed54766257846aa3af020c04d51c1a3821dfa8eac1c10279474e42e877e8ecf217c3b347df90ba1f7a8e8c767239f217c3a151cd85c6472e20e83fea3931dcc0f051c788060b8c21d475b8eb620e43c251c5827a01bc8e1c7552383217439551bf8eea46f642f874ea363021c8d851bb8e3a1e1a8dcc1f50ba946de433882f90c220ba8dac0dd03bd46ce3c380b50e3a1d228d8c2e9052546be1078254a35b0bfc8d5c0b523531e6c8d3c85d0e81469622285f8a34702ec201483f87621bb2391c723107d4686122915c8f770bc41ff47278e4e1eea8b7d16f0f79467e10e821f0d794676128836ea33745f48c7d18f10c546660a4839aa32f1b0437f5169a2d21ef28cac32b23271b941a2919190a21ea643087a8a31f1ca442786e4a31b0bd4204518b866a0d7a8c4c3ff230f031c2dc51858e0a1bb28c1c6c10dc946068a48038a2ff1ca43e7517d8d9a1bfa8bdc1dd081545e639487cf081545de205917586e245ce3e787b390ca1eca3d5c1eb024206c2390c7ab08161c843e9517190c645be43287a6a2db0ca41a2516b82720dc25f0cbe10b262f42423c8470d691d8e08386bc8e4b1c943b1516990ca213a8b3c7210f6e0dc2402c8651009459642a87aa86230c8c18880c8a2c700cc01a85ea851f0ba4147453185ce0a42293c527017a14c28b0c6cd07d20dba8afc55b021145761da915b87a20d728abd15722b3456431586371c014566704862d1bfd455e6fc8df70c6237ca8aacd131a3218dc68b515387a61bd28a8c0bd03fd453e3f2914d90721d6a8a5c0c1018a00e28a4c21704321af28a3c06b09ea12328a2c69f0d520b948a1c4ff019145062e5913f89e214ba89ec0e7064944ee17286808ba7174c37a5139848a180289bc4ef00d612bc221848e8477093411d8038a26b0f6c37a513387aa1bd2898c2eb052544be10d828e903f218440f45218c36448228cc5190a420322896c6fd109e44ae4328862a2531b1437251278d8e1b92892c6e50d5a0d0a891c32f07c20f22890c21b05ce09ba88fc2fb05454476285850f1bdd) (q (ReplayFast.packedGroup 6 0xc4c219538790a61b929c2c5db0c954e0e1748402a703018c3f391f9237647ec0088256a6ff0204272881aa6fb020c07080c8a6f7110c258848ca6f303949bbc05323ad0fde1e383f68fc31ce43f053758882128c9b9c477222b4aa403950e3a1c60b3c88a4b1181d22c42425c0610a86212c8a78142a6e30654047536f8086035c254807287eb0b3c20387490f060fd29b6c043093a11dc9b5d2a900e116de2db8588a6d3040c0c35367817a02ec33f5365820e061a9b1c6bd229200e42f1824ea6c3101c0de9242a6bf071c1b5813ca6bb16c42c4535b8aa205529acc0ff0336061a9abc4430ab64c229aac0d30092133c049478d8536082c3c6535380a6477a9a8c41d04094d3e02080728c2f184430b86bca69b17ac35e534b8d260c929a4c31323bd4d1e22586bca68b1fa423a51d180fe0b548e8534387b20d729a0d1c104ad4cfe0bb8204884f10bc21386f4a67b13bc247533b8966124a99cc4b309194cde1049265266b470412a53338d6e1bb2998c33506b94cbe02791de8847108c37a532d807a129c267807126574904048532982da07f2993d17308114c9620b83faa64700748eb52e985a6083c03f806323f6483c974530da41e4c32990c06701911a7634e869b0de94c7e066803d00dd4c7616b91faa637031c294531981c6014415991dea62f0f1c0e1817ca62b0b8c95a5313887a11d2988c0fd02a94b3603392cca61f053c01a848ca61b0d9c92552f189fe4bc2985c2cd0c0e1a24337514385e2450a984c4fb09194c1e19583c8a60b133c048530389de1232980c3430f521f4420452ff89de14a297ec0bb07fd0ae615d82b90de9106e20d86f4a5f7153c24652f9806e11aa3a6c113027e1d543a652f78a86050a8e4c81b23914a0640d9280a5eb00cc12752f3822e08cc01c52f185e21a0292bc13f24ae05fa977c55102a54bb620283fca5d7110c24a52e984aa4b9e1b383faa5cb14ec3018494a5c7452412752e18e5e01ca96fc443091d4b760c48112a5b7480401f874ea5b30bc4160c4fd01910af616086f305791e36165878d05154b5e07091dea5ab00cc082835f049d4b4e925875b23a9202e17880c89013202440552d18eaa4752967c40507f54b0e3978076a56f1cbc0375299809e0282948c03f25171d3c037528981d207fa943c7d708154a0e22386bca4f7014415d91dea4f301bc8e191d4a4e70bc420052638f661e9a92ec0e90a51484e909814ea4b705748ea409b809e026a909c6df072d0e762aa848c872b0e5435c839ca35f46bc18051b380c646ca8f2c06323c947de0409288a3e70b34941471d89c21c7238ac0650e2947760dd91dc90cb036494c486189ba496a42fc2cf24b9217604092788b5f13ac2d7485585b24a42426c0652425212e27191f2909306ec961484780d64ada421c1bb24f521060dd9262907b136c943483b80f64a2a41cc2d323ed01ce02f807280df017c037407580be01d2038c05f00e105f603e817c84ab018c12a409380f6024a145c07f051505fe03e817e830701f40c1447980ca11e223bc06508ed023e03d808e897b020425e447580ca11d223ec06508f911ee032847a830301f40c0425980c6096212ec06304b9096e031825a828701840a1413f80c204fa0a0c061028104f6030813c8977020425d409180f60242146c07f051912fe04084be906f2154423480790aa201a3dbc8550f6d208642a88208ff321843fc479590c21e5200dc84d00351df6426877c8ea321343a8481b90ba49ca389c85d0e251fbe42e88368fb321743f747d78fb21f5a3e2c7d90f891ec63ec87b09033206c40c480990362022419c84110651fb642087ec90472104411471990ca1c62416c86510591f363e6883c90571f3441548138f9a204a401c7cd10051f763e687dc9023204441d4829902220a2407c839101d1de641c87788e2f217c38b47db90be1f6a3bdc85f0ef51ad642586b49017212435a471990861ad22ccc80b0b31006e38c801a8e2f1c5c00d47138e26006a921c0d500be490a951c3c703860b541fa524b80c64a8a8eac0f900c24752298c0870a610a3e043828ea28303a48a040a181060282290c0690a41130e04484c284df01a41374297810e0a5a148c08705210a4e0438292a25f021c8974295810e0a52247c06b091d054e033815282ab019c0aa40998106026204fc083013d05460338150829f019c0a74187810a061a248c06b0921124e0358492891b01ac246523b810e48ea0b4c1692495451e2249146a24301a4890409b834e026a966c2f124311d3e396885f0e9e044a0a6c06702da0532921d24300dd4b2e07e92c980ce0532936c7ad0f3321043cc5233809e475a900c0d7240147d616780db080e0bfa04dc08301c2026a8d7c08323e91f2e2e7852e8f9317240ff47878b92080224ac06b09291bde37b86e48ed748cc3b5478390221f2a21cc2d900c6070c9368439235d1db63b6878688731e0c42687c8886310e437884308fef1f343fb52c7882e0ffa3b2c85d0ec94b163158300a58703c40ac813ca583021495a5131810e44c295fc0630c0e46ca95ec2eb0d054aee24b8516a353397c3168e6a816b02d434591a88c5313ec314425780c6095a95cc5cf03fd1d1e3a380b4a56f03ac27780c8a56b03ac588c4f101912bf657e83e916214ace18680c8a5630c3c06447539072) (ReplayFast.packedGroup 6 0x3a5e7498e971d2a019c7d9c1591d553a5e0338ebf1d273a4c0ae815f1f3d3a4e7d9815b1fd110e60338e8b00d23a440618027005210141e983d508220a440c38e971d263a341b58438a98f09743ad8142a98b3acc0ac8e9ca977056c80b50899102055c05c94c5297a22042bb94c50ac64224a5f8f18a113055c84483c129754226035815d2112128c4bd81390762247aa62c577297e4412a61c15d20e9530605c820507aa07faa5fc0c5017214a2a5dc06b00ce40b47f984a329553b260338eb529763b22a5ec3c1040952ee0ac8e9e910315ec440488b80d643f2440c0c5018622b444094b71106222ca2e86d70b72100c87683ef1109222e44188ad018a030c445840107d243b4a5cc5630b7152de061806900ce0e5436c945d07fd220645686e9110152d61f4917d29671024a58c7d710dd220603483bd28de0ec4440888b11060ca41f486cd0dfe219c43787a90fae0d0ca568408a95f164c44854ad844e0bd413e54ab92fe223c0ee895e9f4b05740af8fa4a953527c44d54a780d6019c8098ef302ba41baa52c89d111e11cc44a49538ca609244a9835ca94701a403383350735528603390171dee0574839549f80d601a4a4ec5e10c49526e39887e5094211d40048070a9330b348d947158e2a095aa4bd1730815525608381010361524e104949185b6095aa47c51325c34b84400548d89fa123a94ec2ed2539522e05e80bb0d055226073841d0b92080aa43c0f3032205faa42c2d101a247ea39fc2cb0e7d520e22686bca90302e405b844500ae00e20b3c167029d1a9e169825c8d471a8c37786a6a8ff06849d15257838e050a41cc1c101f2062c0ac925685fb0204321820f2366095c41c878905fa1f34337547d89f21134261458d82f612e42c6547b905a1e9aa3cc17b079551de033814f005a0322a3ac6df0d79454e3879152a8e70e949f154718b124e342ae52238de61bbc911546f87825172997c1b3265e06c2a36c5e10bf151ae19c811b06c5119e32c85dd0c89117e22f8467007151a61f4840a8143014c05054679daa428c24e90a4a8cb1b54a2e49a993522092a31c083010e194c12482c4a8c308f415e5341847a0d927a6d34100e53d1ea308f4d098a3d1aa30c4c90996409aa2fc6d50dd9517638486eca8b707e421d54598c9e1bd2a1fc083010a50fa7d4cfb31f520634795545790461eb29bac3d30106021c18d9374a8ab0ca40878344a8a7020c04281b4a89b0f54041808528995146272867310221d22a27d165243d3ec642887a9243d3d4e14380871ea6513c0c681911f61513e7a98083010e3c9c0c58f5ca89b07d40d954498da645aa9bac651058540ce14383cf0c8e3e9e41987c29ea7020c04380851ea640cc0ca8fa69f6b13849ba4fab9f6a3eaaa1ac6c728913ed6a1a8fb503223d82a25c7bf0f69459e8b388689f573eac81b5445a88a0dc2a24c371288f1b94a22c72710b5510e04480850b1d510601e8071248220eaa1fc3d503da06caa1ec6c7065e0d14a1dd26306e145de363832f07c245daa1cc083010a06ca7adc19503163d6aa1bc83710d14f561e993d49f573eac0ca8f56a86b062c0c68f2ca867470c09e54318442088c35e542f80fe0b2c3a4542d813a0f6c8eb52a189c2110423e92a1097d50ae2e485b8a85303ac296542781f21f8aa12c08109c6206aa11c2d9039647eaa10c0e3055a477aa0fc6c90df9507627e8492a83741bc86890e705c6506620e83faa1b710a420c90daa24b102c3e887d30f52214c89254178c7618dc6e74dc78c6218d43168dc6a82b197c6ed486390c6213aa09c559268d50462af8204a81f176c2f9540d89921314797539fa73e449a9b5d36b08e9502e07480e11e690dd626d84a1222a11ea1b6c36d0d5a0dd2a04c6430f19501e01e94058992024239fc29d011e1cfc14454038c3609ba0bec1c101f205f2a00d2770a294ffe95b873aa7fb490404753fb8c8619c29fcc08705d203229fbc0d700dd4fd607880f91e3d4fce38b872c8fc701843f153f180b200e29f7c5e727db1b7435e53eb8596082c14d828aa7d313a43028476a3db47b418053e7820605529f2c4fb09254e3627a938ca7c70cd41ec835ea7c30ba41fd53df856e4f7607191dea7b71bcc0d893d98b92162a9ebd1650fa54326143865b2191466e1f7919aa7ab0c4c21d53d3823e0d7a9e8c23d06b94f3e09283b706bd4e8e07f81869403196c37e48c7a746231c2b98a00a71b11242474a058e0a1bd24ecc64f0d5126a63d8834292a71aec2ff48c7918e26a2487c3e50799231e5028851271a27643df8597118e243c4a953cd876e0d929e5c24506c14f2636f855ca78f1b7c1cc53c58e1a0c7c35053c387a209141b253c18e161bd29dfc32907d20dc2502d18314094ef61e886f4a7770cd41b053b987a20d7a9dbc82d0f254ed63e09165244d25b62cd858a9263196c324490f940a01f403f83cf24360f34195893107be0f94487896d07420f6438793b383ea10d29d8c6f30de21a7a9d7c70d063e10ea9d6c8510dc94eae38686f4a74b4e941a253a9825214e29d3c5e50bc600e29d2c6ad0dc94e8e9c689d8a73b4e742ea53a18d8a1b949cfd22f08154e760f980c8a73704ac1b1539985f60a929cbc7990f854e56122835ca7270cac1e75391842a0a429c7c08100fe4e129c6c59313514e2e1da8364a713))) (q (ReplayFast.packedGroup 6 0x1c5c229809085fb030c035802929ea1a6c328869129ce3bac1488f151e1e0b3477184eb0c0e0bf20d6c4391fae189c0e68ed70b76166c0358069035a1bbc2ea85730abe3a2c3048543137e2724311863d0d2253c296ec6ef018a02e496e852a9d3301ac03486db0c4906b631384391fae3b5c0d686f50b9a542c2a18e98aa17019c75794fb89323aca770c49f29f53a662af84391fae189c76b81ad0dea1c2c375950a9d17019c24d8eae835b139c0df860909363a640ba83572a2e3b840d683d50ae601fc1698e83078a033c7454ed79fae10e403580691db2126c76b4fd789523f5aa8bc027003a15d4097551586d62102a89c72b00dd024e1508092a1e3173ca5f4fd7894610e40358fd7210312ac88b4fd7892e52fc0358439094643c47eb817500ce408c2e7908102ba226ca88c573114d226e31a863d0c762274450889b1f47193ca364e918b52204c3af4e8b86ce4792445c55f0a5110e631395111f46128c24b802b003a14dc23580c5017201a40338e8b1d22222c2a18e9d0c1253f4294855f0ae615d42e689bf0dea527c2f084390dba17ec12283c48857019c0df81c91d45108e2158422a9e327742af89c29f4701ac7d185371fb201ac2558e9aa61b06748eb4fc7850e448a7e0c65f07d2507a7d1d5110c4e125ca44853700d653f42e686f50b9e16ec05c8067004e007474d8fa31f6e07240ae942d0aea15cca78818700d63a6c0338fa302ba03540348fc1018600a40c483db07aa0f640f08291078a1ddc9868fc6aa2301ac29b8e9509463f32a87c0d7059a206c3f1872b000a01baa86c5432a17270c31e89c8aa13009c00e83d707b604baa7fc20f2365478616991e0a9fb031405c94e90a5553d605c80c50a554a4e0e39292a9db061c75d52dd81720074a16809d2233194437a4f0b8172007496e4e9f87f63bfa313c6271d3e01ac88c94ed0b8a3c4c24d85371e1553b674f911929ea53b2770c0c3004e00740148357025e14dc1ed82911dc13a2678b84cb1d1153d624f94fca9db446474f806b1e22129429b8f04a23312a474f86272232171429b806b0956128c88b5083a1021284841511980d6128c29b91188c4f189c74f94ff29ea22044f184970a6e53b4a83c49b1de153d625094f4a9ff3a7ca7f84ab29e953fe74f8627110201ac4f184971de653b60ba85850c6a18ec4eb94ed13a13f6e42887a922d93a7e0358e9f1d363f6c2558fd8a9e301ac7d68fb7035e53c47984fdb8c4e3a7c0358fdb018a171444089e30c6a18ec4eb89d129da16e274fc4a31d3d53c60c6887a9d3f3a7c2af94892a0d3a7e74f849729fe53c42e2950791163a72a7fc575296e3a7a313c497018a02e42dd88750c4e53fc2948e9ca9ff16ec313887529fe01ac2dd84972a0b52fc7885503804e007438686f5277a0f5409754a9914e1b9431a86bf113a18eca5455018bc217eaa7fc497018a02e4313852910ea53f629b94fb89363c22a7cc7f10f0153de16c92928c4f189c43a94f5892e128c254806b0a6e52fc88b54c1a67e53049d546278946189aa6dc7a90691189e43a8497018a02e403594da8c47189c35b8622a9b714a47ec533f81724cfaa6cc1772981535e01e91a6a02340440ae906ca913125ca5f5323802611f296ec1ad013146be34e828090eb01ac24f88751de6535ca6c887500d6127c77990fd00ce404c03490a50a121444287810b02b600fc07893230e561cb439987550e7246f43d1935f21ce53d47c291af29b605e496e9488a9b7127c03588751de6019c809815b29b546be0358069214a02e400e90d1059a46baa7ac06b1de600fc0148091107606240ca829920de0a3ca4490b5053a4342991c06b1de600fc033901302b601ba81cc0b926453d667ac903903223d8a7acc19503163d62a79c755027953c6440858490eb12ac43a54ef80d6019c7f6815b1f6d53b636d949ea58f1b0437d48758a12127c0358f1310ea140c28880c529da055c0ba81771d363b14963853b0b714b1e03580671d6206ec07880691db2030c3f182d9059a3bfc9638eeaa9db01ac24f80691db2019c75885030a22125c44080b90b0a14ec2e08ec503fe081420c8eff038e0dac16c88551d7606740cd8e851d3601ec0789208a9d70824a4c54e980560074327846aa32f0f948cb54e7818a00ac26154e5888212eaa13c1c1284d538e0618eb988221002747c35707aa04841e24e8d9cf63a3c73a818d1d1939eea718e7b03223ae2a71c195031639e2a5bc0c50b71422639092269103158c4404ff380d6127c779488b80d6127c74d4881910242244458ff3027215dc48f83b1296d3fce84494e49117422444580b91102055c10294e3018a019c2dc8ff2a6e700640039372a9cb15dc4bd54e38aee52aa844d089018a532e2dc94caa9c301ac033849f1d61533e035849f1d89222e1e094cf0e1215ec2bb888b111d537e32785f8a9bb0f4c18d843aa9b714244484e9780ce3a5aa6cc5371f99535e25084a721e1535639587df08e953463f08090a99f0eb42bb94ce875b1b641d6945ca99f1c24a6783c11115532e035849f09563c4a445d0890dda532c24f888aa99f247ca6794d0a9a7194c37a54d180ce51bc1e094cb2031533e09c897b0dae51ba980c32926014db621e936ca99b49ac18054cb818a1b5c2dc54c98fb6116aa5cc67f0c4d422606294b92111) (q (ReplayFast.packedGroup 6 0xbf4156817500ce01ac809815b01e2125c15a90f121f6036442485c921fa072426e885707be07343aa813d06ce506c0358069214a017401482f5059a0aba424c2ad05fa01ac24b8175056a019c809815b21e243ec06c80f100d2429402e8029109243f40e484dd10ae21c486882cd24021cac157c81b00fe01ec85a8f8504f20abc147487185fa0ab40ba806700d6404c0ad80f1092e00fc15a90f121f6036442490fd0392137442b80b9083a080c0c4928a90af019c035901300d2429402e839521ce0b641b5887123c52126156817500ce01ac17e901302b6125c15a90f121f6166c43a8897018a1594a1542fd892e05d415682b521e20bf23f5c1c902791d3e20c83fa85fb0bf4061806b00d21d3c0ad87eb08324cfc2e484ab215e438488d82cd01ae072497391c48fd71d3c0358069095642bc870910f059a035c949474f80d6019c3f5450585f6103a17ec2fd0852125c03590f10a0a1bde25490808a0b030c05c802b003a53a4192865308d50bf617e842900d6030c05c8067005205dc99f81fd0b9e174437a83db052209dc255902b21363e54866815b053e21f221cc1ab0de90bf605c801d23ae4f7c8ef83db08521bd42e8933e856b0ab40ba806b0dee41bc21c90650a0a1d3c15a806b092e031405c84ab210e0bf4294474f817200748ef450580d6019c7f680f1021653bc01f8f63019a141413b90530e9e4992282c06b03123d640138186887305d403586f7055a009c42481890a0a05d415686f70872212603580671fda03c408594ef00d24b6c82b47eb895640aa37bc7eb0ded140e2dd85028def212437b82ad02ea019c035902b01e2057c06a929090931bdc0ba806b004e06240c587eb030e41423f5c4ab05591bde37b81bb00ce01ac0df902d0b8a522237bc497018a02e429482ad02ea057c06a803f0dee4adc3bb46f78b760ab40ba815f01aa01ac01381e1031210e4282c1871eb1114e2e686f48873062481c42ad80d605d424b80b900ce00747798eb101e210e42298ec502b206ec09f87590eee0ab42828f110dee033c742942d05f91bde2dd806b00ce3ac40dd815903c21fac0ca82fd1d0914162dd806b00ce3ac40dd80f102b204fc3ac87770172007406e8e8e855b01ac0338eb102ea3bcc21c84531d8a06ec0788159027e1d643bb8497297e3c4406e850303c206240ca82ad1d09140e2df8874855b037403580671d6206ec0788159027e1d743d1914d00d23b6405c805d003a02642818ee310920ab428785051dd621e416687468a07037403580671d6206ec0788159027e1d643bb80691db2009c03f82d30fc6140c37b81e0909302e400e8099053201a40358ed9055a3bac16680db060115160ca80cf0121114e03580671d6203c424b84532a0a4cfc03580671d62106477f81c700d23b642148eeb059a0dac2a280df1092482442a807b1d760674742484980d61364a738f0e88a701ac0338eb101e2151424b85bb03ea173c2e48f111e2615cc2af88771392114c4248eeb0c7618d431e89bd137e53c413b85e129d217ea424c06b00ce3ac40e484dd00d23b6406182cd01be48241b3836b1d3d114e2e784528a8b05dc034806b1db2019c75880b9004e1f240fe81ff1e2610a420c85cf1dd63bfc78880df09ba2154a76443980d61514788843902ea019c7588ef3092e00ac00e884902ae04e40ac81371d8a17442e48f1309ba215c37a889b0ca611ac229489b89ba01a40358ed9018602e444d889d059a0b6416d8eeb21b64d2c78a489d9d7201a40358ed90186017401491fb241e492c44e4eb9818601ac014807f113b0a44771489b817201ac00e80d323be3a1242bc06900d63b6406180b900ba00a421281fd03560f6c742829100f6034c9088ee29093151421c884910ae17442b9806900d63b640338eb11de6030c05c8029114e226c37a842503fa0f641ed819f078a0a4475d836725a63b8a44dc49700d6226c782863d29d2228244dc45108a5215e42484390ae6229c42b870b0c7a228242bc17500d63bcc21c85bb1d8a151478880dd0fd6125c37a88910a162284a7494e71e0a131478748498aea10e23f5c06b00ce3ac40dd80f100d23b64061805d0fd607843bb875910924d7c1b38eb91dfd1fae035802703121bde0c594ec8a8b10e403580671d6205d42e78ec502b2171478985450aea01ac2e28f130a0254440358069113618d4228889d095a188c3f587ed0cae22b489588570dee1bf2747c1e1031206548eb8e84887352240358f1102ea3bcc21c81771d8a3a3c2df806900d63b640338eb11de6030c1d783bf080224a41b58efe9d1f01ac29d80c50b723c4a21cc53b00d6019c75884970172161444094bf1e2210e4a5e8ec4887305642df889682eb125c06280b902ea14a421c469b8c120b3406d938108fa004c00c9498887310e47eb84528c4f3b0c76384991d89114e03581ad9dc2114c78241759fae10e40358175035a3c1476285cf08a7129478841ad89363b0c2e78ee082eb3f5c21c806b02ea541c77941759dae3f5c21c862700d606b478281751d350bf62e692dd0de905d60ba806b092e129478885cd05fa3a1496e86f52a123c2a17ec06b094a3c442e6817500ce3ac40df849701860174014807b019e012417e86f506ae5424a8b85730312068c74782911d760d9c77180f905a6083c12a87810e72) (ReplayFast.packedGroup 6 0x5216189827ca3a30f4c8e85473a5221b92a31c6370c7630f2a16c821281d508e31b863b1685506e0448039025e3aca516c1d91459505e0e993c2a82318dc31c8dd6a8071f049c3c6c1270d4ff61d48394a7ef0f849cf53d382ea265a4afc17512bd4f3e0ec93c387d24e7a9dbc7070de94dc617a840ea48b4914372535f8d9a0fa437e535184d2188a9a5c0e903654cb68b79306a34b11348d24223844608542fd5305a2e21bf2979c0e90a5d4b9e390916ca5bb13e433f52db8bc24b4a866c31321994b56364865f0df54b4e36a861ea56f45941a44dcf8cb6198c6e752ab8272406a949c65b0cc638f2948d4db10a14a2e0a593c8a42b037c94052118e161752900d39322de487a431c8630dc919362ee86630c9947d61f28d38a3a30c4c1634883910637528cdc0c300713f6e7ed9126a31f20cc43586fca23707649cf4fd19f963f4c37c8fd0a1fb197ca0f50f18c6a38c286dc3e5240d43560ba88fca1a3090430050cd84820b1a857c175117142062598622a0cb0fbc90d9057a46e1bf2829c0d9291d4146366919aa073090c979502d838647427f9c0fd25a93fb606c949a8e7f034439f4fd780f652127cac06328453c5627885b886eb03641ba484b8392212a1fbc2d507ed1c7606c871c8127039c9a84047808e024a789c62d282d3c3e06993049e170b8c94b4ee38e164aaa770c0d32659218606e886090bf036c42f485d89c221722d7c1cb0b5d213616b884c8d37136434d4edb87b24f4a42bc5d110ad151602285449db31c34a6e4ed787a24f3a764c2ef28053b0e1f4917c9d7b0394a164ebb876a4f0a41dc0cd10753ae61eb94629d4b047ca394e9f85623a7a481c64f0d0a240c4d24e9f9d3e3a948ef4eb780a2093a75ac4c31d67111429c4ea982de4542752c023004a0a4406384c29d47183c38a4ea180fa01fc9c94e9f817602f4148803709853a3e27f82eb01913a2e27d854f26f53a1611582a69207240c03d807f11ca08ac4d582a7276e4e3a481c651135923fe74588ff1d0a2444481863d1229240e481857312113a2e2b889091207164c4814e858c9e24344818593121215c447f863b0ae6245273dd37304b139de36e839b1b8f1aec3124dc381ae1c524e1c419282126fe0af803f26c126f614d91f48e2b4dcc38a46a7841e1a9a4a9c6cf0d8a1b2c736489d8c7218cc31e8e52910b220c6e986591bb1220e32f865b1b9921f631586390c6e374243bcdc91b8e370a33dc03d0cf521d63ad8140909317a401c46eba1a2435435ac44326051a9638686a48d3710fc26284ba8a63086c298467b819a4ff40374679820648522a3c3d712a515061ed842b8e16446217ec03f27ed0ad6109826e855b19e4063867a842307fc8a981fc83cb183ca48417582ea019c15a82ad092e031405c84a303ca14a475941e5856a53820bac2ad09460bf403382b5055a151c229887710fa39dc03382b505fa0ab42a384530b9e171475a842b1d4616ec0ba8027008a033c0ca81e505320f6c9b881870e6e3a843b2948683cb0ad403380691d4e0ab430484e71092030c05c81e51d4a0824a7591b31d520b6c21183250d323ada0f2c2b500ce01a475382ad0c12139c424805d04ee3aa434d82cd2932150429e874723ca0cc410886b50ef21c9c0f2840706e1151e24b94fd1d150bf603382b505fa538475942b5856a05d4281c10b0a710ad644e84970a06212415681750216031405c806910ea0ad40ad85470dd6220c75e8ec70c1214a42af85c5137e150c7644883892e01a48788edb0c1227fc31e89fd29d253042af85c9137e150c78c46eb82b6125c2a380f100d601a430186230dd6220ca7494fd29ce3b1c78b84e1088222142af85c92a1a3c62442c0691db6161499f853b083211f478087e5038e0dac8a681428dd7031405c86eb10ae3b1c34a852e9107056c24b8547017201a40158027003a1bd423585e1293e17ec36e835529c60f1421283d51d7a3b048eb818706d639ec45946eb8b9a174476345478dd61ba424b80690ae6158c44085430a8e26f431c89c329d253041d886f51d7a2494a71836b1d81151e06280b900d2527c29489bf0c123b6a15ac503055a151c2b98563056a22022a3c50310ea22740ba80f1055a125c03580670a8e225c2c294a910a221643df88190b86166c0e482af0b2a15743ab86df0ece220c456817f2436221243ac87502ea056428194ae90eb05d40ac8503112e05d40ac85478a060ab424b806b00d2157c2b98875294a229c2a185470c46195c4568e79a31e1bea44ec49f0559215e216933e8a0715d42b282ad02ea212417e94e710ae05dca678175055a212417e94e710ae031428189b90a86532a42bc49710ae05dc0ab80f100d23c5c76d8ec709c211040dd889d027e1d7c3f4860908f9227629d85431e3215d4a5b489b8376036c3f1487d80fa01ec03f80c3004e00a443b8e791cfe0a441ed818690ef02e400e942c90af15d4a5f484982ea042c4248e97055a125c03388571d56128487894ba90af21240ba815b02163a5c24b90f110ad21d62af8575112921c62ba81fc90930bf442488579fe63bda424c497018a02e4294855f0b9e019c17e8eab055a05d40858179112a150c2e28ef885fb128c15642b58a862252157c1c90a8604fa156c17500ce01ac17e9013055a056c15a803f092e43c487d80d92a26)))) (q (q (ReplayFast.packedGroup 6 0x30cb1c567d89e614a2b3dc33d007159e62788528aceb1a0c351512d8d8244b2380c5b909fe13c435146fb8df61c043648d3f07ca363a73cc6c11cf1543e031950ea1af04acb374223844659d43515075a1563be486b9019108241d2b3bccfd07de3282b3ad31b052d59ce1ff83969ad335a42c98d80ace30f9437f9237079959bea358363066e00e2b36cd430cc634fab35d1070df243aab34c12b06c9599e32782eb04460a5ab32c6df2cc70cf435e51998dbe46620a4c1490729598608f8364acbf0f9482b83ccacbb0f941f48c86acab4d7cb2a86fcacb70f941e4565987c229cab2bc3e92cab0f9464956539bba142470556518f6e21a2b27c6d92c8d040608086bcac231b04b08564d817a0812b25c6d50c4959260bb81b6ac8f0cf41cb564583d60322b21c3b3072d590690f83e5265958fe1958329191158f610281aeac770f9487e563980ce58de1ff83949c4b1b0c7125027989a142461e50238db61882757d0271d5e12848114a759a9a325409c8a74ac6b1b043628e2cac671b043638ceeac634f9c0d8562f836e58b60729352ac5719549db56298d92388ab13c0bb080158965fa822b18e5588e9a98538ac43089c13c561f88861242b0ecc7b0c7230fab0dc5db0c8958663178e68ac2f0ed49d7561587d21022b09cbfb045631eab08c6cb0d9a3322b07c3b908695836a5886fca50f0fa4943935eac171fc43ff47298b361ca2b04c593188d581e2c98df8a49303cc92456058e1a0c4421d56038c763082b00c6db0d7a21262f38848ab7b17a4ade522b8d9604e4761922b0a91218e3608862aa1b1c34a8655ffa4424e1e9c38868935326a4a0755fd904245941a4834302161ac4af2d5e50a7157ee1198243007157e636e82690bce120431255f785da188aafac3bf275d56ee36f95baabe7179ca9c47378fb21cda9d6c6c7275957c619085230d4557be36686d31c3154261f4865b2a1157b63a3880f0b5157062bb8c34a5274a4cae08e4aaa3b08aca8e55eb82f606c2af4c3c128c946deaf091b70e01579e095835eabcb11442f955e39d8645c4a74518fa31e57862ed8646abbf45ecaeed3d706891d863d48760858301ac16055db8b2637d2aecc5931b3d575e9a38494abab195437a473f841e1cfaae9c54306e9574605e85b8a25b44b437255cf87763b6a9cac3bd27295736093824d06c5572e2ce92d4ab934b5cae3c053036957161e186ecab87196c9af526782ee499a953d2a710dd570632c8e40ab7f13dc261555d82f65572adec2630c4956ee1d79198ab7317842fe55b38dba56caadbc64f2a0156d63278600ab67121431255b183ba103aad7c64f29b94b5e0d892d703694fb62f093ecab5b091c30055ab8d9a1bf2ad4c5dd0cc6191aad3c3290d8e0dbaad2c4f70b71568e0ba888eab431234311559f829e0e52acec1752b3725e42c9897eab3313dcab755978a1a143c61847ab82421eac9a981b4ab2b046429c5593825609141b155918bba19643235551aaa214e2ac7c6250c3e099c33f558d8b26312aac5c5931899562631e8c3898ef31dc31e8c3aab0f118c2c25585816e0814a1c5583817a4d4aac0c5931acd55fe2c98a96aafb06c40da80e1040955ee16f8290aaf3091c2fe5577889e00e28dfc113237e0782abac5931c1955ce2c98e08aae3164c703556f888a130aab6c6c1232555ae32d92c6aa435484261556984e61bb2ab3c1f1086d54660909518aacb1b7413485e10c41558e3278a04a9e31b74a7854b3a9661bf2ab0c6250c42557e27e848caabb07340d8555b889a17e26e2d55b0c6e18f46e2555b9cae18ec6ea5559a592157257acaf50b2e312aaabc5931b4555562ca8b7a95f7165457d555387d24882973c10f03a64b9aaa8c1210b09553e36e85e90d79553602780e30131552e1949192aa9314e40859472aa6f459441083472a6e17caaa3c4452a8b015c23555439afe55062ca8b34aa7f179411a85faa5231b941139290aa7b2dc42cb8df8aa77077451855398db61af2a2bd457281d54de2288502aa6b318ca99c59515f154bea97953196a2164c5b3552f8b2e16546f7552d957e159470f54eb81b653aaa95c3e9224e4f0c42785bd1bd344ac8be4b4b9bd2164c2ca8b4aaa5337c46afcd5f0b2e2caa6f8c5930b2a2c9a6f4cde90b2e2d7a5a9cb531be2165c5b44b538b2616545a955279c7231162c98dfa95d72bac622859715dd2bae2c9859515d52bc6623859715e1549602c952380aa14e2a90c64f2349547e33194cf236e507aa71c64f29c554768b294e8a6030fa4980551ba99e46dca8b551983da06daa8bc6630d921bea9d6c329108a4eb2a88c59d0df5543618f8432aa17195ca775457a8ae0d22923d2470d515426a59935ea4a7494c35455078dba0e6aa82c5e1297b1b74a5e54fd845646468c89126a43b0ca490e54f58e0a20fa958c321256120fe36c883ea9e309a49524b9784562e5aa77c2f50d4553b611594e986520d0aa71c7050d3d5386a80862304e21a8aa6ec2272a01536e1158348a99f17743318644a99701448eb54c1865252a2a5fc2f5057d52f61348624a9770c5ca4752e787d24b9aa5bc0e523ad52be22685eaa953089c1a154a589da130aa4dc3170d51526636d861ea923112427a84c2a50f4a1c437548f84820afaa44c17512fd46461949190a90f489c1a283291915) (q (ReplayFast.packedGroup 6 0xf64ae651b98e1e46e2b83c65321a1011e0688046adc7194cb71416781fa059aa28c08128a1478e03091e287eb06f41fa570583765a9ab81c4a7008601c2b80c7850e6201bc0038256a6d705747f684a1229a210c00b800526d5509e03e9426adff0c5c18cc23d05050c2618c830901915bf62f3848ca7a30f5c9e856fb8bf254fc22f56f987ae1bd2b7ac0e924315bce32785faaddf0cacb76c10f232557761729296aaf357749095253a4a61a7aa4fc33d06761b74a4f85e12bf2117cabc967aadbb193c0cf83d9048a17ec35d939aadb30f94a5956b58de21aa2b55c14b07355a561cc8273073d58f60428083016e58f2b39c1450735599e19583e50e41088e18786770d45067e327819f07b6090418b94bb058e02549e09667044556762f093638dba09a4ab0519b8bc611842fc4e9987aa07d49d74701850e4c1a0cfc64f2a7e067c521919b1f461184380870b2b3a1aa2380d19b1f4611842f08a43033e193ca9f94432d2259f401c8e990e01466e521819f0c9e54fc9b1870b0d421aa428e96730bf2178c29c8683023202fc8cd5673833e193c9b1870b0d521184521953f2b3b1714b3e5363833e193ca9f93630de25ad29b1c64f27565b94ace8a432ce618042fc85390d761adc08c9362ace7067c230864f27565b9452196ab0a6e06dcb3981eb2d225a52b39d6ab036e5b6405d96ec9487193c0d1c4692b59067e32781a32a0209dc1388235044e0c847d1935308d211842f0831f05ea14dc0cf85750abe558436e96ee833f068c7d185372ce6193ca80827704e208d4113832126a611a423085e1148655842c286b90dba5b9cb6e819f02de0424a218038adbb06bcb1bd3e702f1290e18f81a31f4614dc327950104ee09c4113832126a6178418782f50aca1b6c3128555040a58dc52156738c9e068ca8082711f4611842f086f50d2e5b74ad096bf0ec713ec2c441a3ad76068c3b193c78bca08d4130833b04491d8e327831f061e068c9e3876308d21184b3996912296548434193b12d5b17142c456738c9e4f029e3c6010bf209c413b96728ec7068cb5d830f06424f1cb7a85370ec54f1e2348461061e0c7c32780c1018a59ec1ff96ad018a118423480c12cf6452cb7985850dbe052c9e396f784ea0e7ab79c3af028a5bcab7ac6830a524ec2b79c39504e217ecb78c6bb0d6e0e623b1c46908c25aec190831f2dca5bb41d796392cf61d8cb56c5e5046a0984112476388d25b9423096d48347193cb568247046a1d8c9e096f10bf2178c29c8119229654840d156f1ad5a118413b87630642091c11a8227063e0bd429b91df0aea5bbe52185c92cf91d8eb568235048e089c1878321063e193cb7387630bf2178c29c81190242452c01c86830a524ec4ac24763ad5a089c18f8277048e0c8417a87630a6e477c1028a42addb477cb69c205036d1d8e3278321061e0c7cb568247046a089cb7384610bee159437096d32dca1eac3b18038ad5b0c3c18f864f0bf6179413796ed0aea5ab2b76c3c504fd5ab6187864f0bf6179413783210c024d4c23484612d5a5b4e37896d32cf95ab6090964904fd5aae8ef809d2d8558a63b3872c948706bcb578a4297ff1b04b144a738c321af2529c3d503ea06da521c1af1d2605ecb568bff14e62b2c52196ab14a52ffe8c1885110b62ffc3eb84092c2a29561f28a54a7570f549d556eb8b6e0322b74c6dd0c495b9e86a93d302ea464448f50d788d2435ab72d45302425612b71c5e5047217eab70d22d2dbe1882b39c6bb0d6e59cab6fc677052d5b76327869d0d2e5382b6dc0bb04095b66b26925d2ce95b5ea2196d5ad2200e2b69d6790d3e13fc3415697ad2e3662712c2ab052e02ec06382eb12a714a4351467b8cf63bba206c9531c490c2e917840c849b0b14163830b052d045e1268116a60b0cd49f74fb387ca4c1490f4e95850e243a151c287054516c62d8858a9d273a4c75f8fb31d29068e2c781a30a7151eea3d8646ada311cc71756cf85361022b66c4610a715b2e14d9306ad93164c68c56c7a5fa0812b62c6f1036d5b0ea4586a2ad530224b5456c18de21a825c7c3e907ca2e3a640c3e50795303eb3d947497ff1efc3d48c0f2436487c5ff4c0f981e46446404c0d87c23032b5fc6232046451ab5ec1850b155aee16f8292ab43408cad056b9850e0f22b5bc5dd0cc640cab5ad64129161a82b59d48b2c813c3e0248f0ead63085414a56af82064b22b56ca711592294452096ab850e4802b54c44500715a9e078813ead4b0c6c16356a385d20a5ab50d68717195a7e0a7839a8e431c841a1562992a658a2924c2d52491045e1ec8116ad3b56942c75249878e4922b4dc2f10d055a6627d848eacd759ac5fe53bf8d9a4efab4bcd4907c233c2909c3e50815437e90983949ddb3bb486f849d21c15a568a580390a52030cb3a5693a67a52343515691830a59f4b47d5bf0b1d59f62c4858b098606148a55263a9d2498c9df56418d5259f435054458d8251148c149bf937e41da11dc2872c81045e11d967f022d59de36e967b0d79595eb2b9676822f045c1af568d87ca320ab45cd2f0b3a348ab44c4432cfd4d6e9ad8178ad0f30741438c78acd739c41438d48a20b59ac8825685893e12ac77956838bf61aec2f185e506c65a0608b8038acff0cdc19c8038a1af0f6423090d6acf70cecb3d563980d2) (ReplayFast.packedGroup 6 0x1bac2fa86f3165657a45b387030ca20c7c3278add16be5cf4a86827b04ce09a4201470396561bac2fa8b652bd22d9c3818b5f118218f459d48c18bc2118c2fe47038c6e2d9a2facb2b044e17d45af870316c257a45b388c10c6e2d92460c70316c257a45b386f30dde23041068651063e2b7431d8b3b2e7a5ccc219573d87520ed458294fd15dd5cce1ef831f275e5ccc35194a98cae44b2381c6f30dde1b242ec862b16ca0c7c5b18663295218b42198b6707be5cf4a7a8aef28ba2c1436b832916aa1c0c1a154a9878218b45b345f58de61bbc122864f0bea2d8c5778b652e7e2d84a54832b163152a61228aef29521eb43d388332256119c96a974389725d062cd8588ae7f091457782272bd22d9cb9f919116095cfe1d482690dba5ba431084fd0cfe0b941fc8432ae7b57a4379831f2c2e5434a2e86b906be05cc8a881ff2d3603a435157338a3603a4b92c0c905da0a02a60c5a50e8d3e161e897248dd72cac7c288510f525cccaf48b6129822d7c375972f0c562d92b97c31f2e691bae7c288510f5253045af95e916c218ac5b2831f0dd60f4cb9754c187820eb4a2e8b050d721adc8d085fb29822bbab9dc3d1048a5c92b99d73316555ce6134827aae672d9c3608f85109e44ac428882f2e662d7c31b8b650e1a0c7c35086570dfa2d8c1ef95e116320fbc1438b0515ba0ea41e98432ae672d9c7c288510f525ccc5b29731044e0914b9c57338c6218f45b0970d16753e167c2973316ca5cec5b386310c6e2d84a808b5eae7757a41e0945d16c21adc2fd973aae673e14b988b5f063e5cd45b3862d2e662d82b9ac3c105055cc618f870d2b6e1aa435084f30d065cae177827c9f0b5cacb99973516ca5cc4375c31f0e1a2d841138add078253d4a2e86a90d422c1435b86d70a02195c5aa973d16be17e425a962d226e2cec23986eb1f0a0a7485a912105015cf636485d92e5e0f4458c8aef06560fbc90f87038f4e44ac3d987190e0614fc1b85735ae662d843188b672e6a5cee3158b5eae732c6490f8aeeae6b089c1228aef075a5cd4582886721fa5cde1f78b18ae6b1ea490f8b18ae6757a4b98572b87a60c4cb958b5f2e5e5cc68c18b66ae5f230410695e907821c245b08433087618ac5b286a90d425cb617896f4ae570c4c1e98241057e5ca45b385fb0bc22d84318863516ca2cec9e2870d0d52146c95e5729abd20f041d6912104f55c9e1d0918aae4b0e849985723a40a0f2ab8fc0592d51498e36692629b870b346e151678d9a459c8be52af81be4aba93ec05f24f9588601f80f303160354a73c17f2c5201c2a6cc08705ce0322a61c4e1088211d2a51c4af26ad108607981b902fd105621084150de94bde0e492f6a9131714b3c547992761f4299fc2f52c414a4606b8072a41b1b148ca50018a0646527ffc3df2e293be6231865328d939de398807093d303142dc94e70b11278e3659167244127760bd8906929b25341cf49d7a962484a4e8c22704f926e6197947892c7164c4b1497f81e214d42a44969a032530c77c494d87be218a49dc7bf120d24a619496ec920f0cac1e548ad81aa077c9068070912f05ec90d4895915a167444a487987aa061a42bc9250b3a24ea196c7bf079108360ba897f041a15844dc420dae3e278c034820d129a275c42b890710f224a409c8897077609fc12289d1065a18dc4ee432d80d225344eb8857120e083443c89290272225c1dd8281063e27a419683e912d121e636e83a32945215e4a689d71cee24a4106971f13c61b1403580692dd25c5443c8ff907be225c1d489690dca215c42d91930fae3ff60ac840a865b01a44a689d700d6188c32b971f065a278a7ced0a50a8642aa4a6c20d1f3a25344944f9d841a5c7c4f186c500d2019c7fe83af07520e8c0ba889712d2241c4bf912910b61f5c7ce862d13a25c5c35d86b7073e0f7c204840b05ea0564948827c9f3b5c7c7ce89e29ffb5c7c4f18f9d1ff25c7c4f18ffd0c5a27427fed71729113fe603480671fcf1aec35b839a9f3b18c44ee4ea786561c6273bc20d129b04e473b8896917b010c9f9420dae3e278c362806b00d21b94427912b041a275c3118657129a24a4b8a83df11792536034806b041a275c31186572e3e25344f1420dae3e278c36286e5109e20140ba897f041a01ac033862d0c62181c30489d113ba40bc2a697170b3651f42c4494d93d244b41f7894c9cef05d42bc897e917b1bf44f4487980d601a403383af1ced215e195894c865b44b44f4420d80d2019c7fd820d2e3e278c36283af077624a4b908906841b019c0348ea72e3e278c362853b003a00a444b8585092e3fec106810b02be3f9c42b933f29b20ed421486f50a723fe425a846304fa4004127868d0ca22772106c06900ce225c0358fff1d4e02e47ce85371ffa10f4021820d120e0ed40958969040a22f40e98fe6841b225c03380691d4e5c7c4f1887901720174b908929075225a41028fe728e6464c0ed820d065a4fce9f98072ae430ca4a238372ae3f05d42bb897eae3b0cbc1f0836eae371944386831b0d415c668eb82c6ae2f118ca6f571580d601a403386dd2e275ba435d839eae231b74a51564b8bc201ac034964aae1f193cb86c46328d95c2e1759709a8620a5a866c3d321993fb626d8fec87ef070c1fb570582b25c12b30c3d92cc1585e1e89616ab9b))) (q (ReplayFast.packedGroup 6 0x1f4abd0c3e528f2484a12cc20904b15e7e03a92a9a552530abcec0e509da14aa233c46716d1534606994c309925342bcdc0d92e055e662649052af2f29441158abeaf2b4b24019826eaf270fa48b3579196f218ac5be430f861e0994140578f8cee5bd2bc6c6770d4102d606f80b4af171b741cf43cf86560a1c1e75789876a5432a5fc3e12246102414294beaf0f153c8a35785a746163a97cc02325f15e0e32982492a015e06120977f8ca617eaaeec4ff2bb95df62b8846aa43b035c346921caef7036406a9066aef349ac93251bf81e206ec8df576f87de0cbc1e4503589fe5d7a7aad76f206a3d52bbbc0ff0b155dd61d19330aee7021c17596f4aee306bc75e81b0aedf06547aa576da1ce1824850576b85b2096abb4c6db2b7a5ccc01c4cfb9b2233ec1f78c9c9d4713a47515767819a01cabb2c2eb052d489689183e124495d8e3db880706e2152e359854a9f6f52c4a344fad9e623edc0c68fac9eab3d7c0c58f54a06b064481a5761808201c2bafc2f10cfd5d76019812eaeb703e409f575987aa06cababd431052149ae93582fe9fcb06f47f257558c121c52ba9c4af0d695d4622084e108ed5d3e01e8070ae9b1b1c3628ca6ae9713b4ab757498ca22f240468da6ae8f0234520573f830e5cbe010972eae6b0cbc1e545f78bee457205ac2d101695cbe01a846aabeb11acaf8c037006a0cfc941539580fe0b2c14d91aca43b0b2c1814bd78ca617e2515cb61145607745974bd18206053a5e7c4f5089212525e6c60729261e24415863e94ef004c00c91b2944b29dc0ee81d9144929de53b81d516512ece5d98d811506075459b4bb397662da40e98ab8976707740ec8a32972b11342c7858b2b3217f25c2c64f27892d26030806306e528e63ac801b0a665a9a473c3bf2a19238607e81508dd704941b2440f979e067e5ec819f17ae18dc3188bd117a6178420785fd044e239a207cbcf17b2067c5eb8637272a2f420cfcbcf17b2067c5e686c516922e142078bbd0c7618d45e88bd30c9e1784adb8227243a2e548cd9362881f5cd4375857911c2239c5e78bd9033e2f3451c8bb32252216c3eb88590e4a125c34281dd22f6103c1678539021605940208ba781ae533403948e7979e2f640cf8bcd16922e14362954891c32d245c28bcf17b21bac0cf8bcd11c22f443278601044e44a442887a911cd238618f8b49170a2f3c5ec85791472067c5e6862d17a644a442887a911c22e541d4826904f6089c473d21f174d23865e78bd90c5a2d245c288e7045a08a42f7819f179a04e45a48b8506522f3c5ec86c511ca23848949435109e1ecc1b982d904ae1e049d685330a6a1c5a473cb49170a2f3c8c88bd891c70bbc15a46eb979e2f643758bd30c5a118c5e846eb833e2f345e78bd916922e143758b9506522f6c2bc8a39027257c4a1a46eb88ba119447388e32cf61b740cf8bcd179e2f6435e85710dd52b660f683d52be9067e2b08b49170a2f3c5ec8bbd0c7a2f5c31d8bd1033e2b645ed86c10aca28e4b778ba6a667089c8c8517589b214528aec059049d2f3e999915d0ae62f3a8aed15d22ea0ec45ca51758af628e48ae8b49170a1b4c09c83c1176645d41f08ba6a2eb0ca48ba917aa2bb2d245c28bdb22ba1bb436c86d7172a2f34194857b0ae628e45e7813913c657c61f78ba6a2bb2f6c37787050e0e1c245eb8bcf176615dc5de86390c662f445e9946d22ba4cce2b18bcca2bb2f5c5de863917a218cc5e985e10bf6089c5a48b850a761674af18b9508c24d8a5a4cb4917b22f545e893330e0a2f5c31c915ca6672d245ec8bd517a20ef437686d517a618bc8aec57717792f561de824517aa0d7437986f1266617ea5eac6b90d761bb437785fa96932f545a44115877604525ead15d172a5cbc5e886370c762f5c5de973f2be22ecc5ed823304865d1c1f48bd5147215fc5e795ff0ada2f325eac8e311ce54ac5e7851f04464ec4351827104ee188c5ea8291090a1204a488bcd007204e47f990152036190c80257478cae2f6cb92c3e9225957c647188e707a20c7c1da950d2be219dc20155f1abe21a8c28d9724ae7f5cfc5d983d1063e0ed4a86827b2e8b099c201573f972a15e42b88a39179e07742b08bcd027245dc5d357358ae22f3ab97c2450bc217f4adb8bd7272b18f42318bbca2bb45745ec83a70db21bb4378933123160154b9a8bd7066a238c473939517a218e43158bbd17a657e413495fb1fe60e6a8aed15d16932d245e9515d87460cd447188e70dba09a41cb839b2e7a2f4431b863b17ae2ef4afc915d2bf6040c22686bca2bb4574b97573d848a17841ae97378de617eab9ac3a723095cce2f384890c495cbe13d9437861e0ffa5a4c62d0c6a18c45e88bbd17ae0914406c64f08c6180208ac64f048a54fc89c85fb06c2111c02b811500711c0e09593e28dd717845e8863717ae14ec2f38bcf0e0616245ed949128fa130c2ce84ed0dd51c0e2cd85e117a218ec5de863717ae2f6c2dc8675090613c4375c6a30c460bd418f8bb304d252d45ca444d8b16163c22695be8beb50dc37f45a98b5205fc3b3880c88cf2cac37585f50e065ccc5b3972f08ce2d92263c31f0505119e5a48b6316c25cd417a865f075a2c142339737283d119e433886b105e1c8c23384c70d1d5cce3818b610dd65ccc3188b64ae67193c3168b5e8e07) (q (ReplayFast.packedGroup 6 0x17c03f861b1e720b5c25591dd1036608478e81bf3086180c113872b0e66474c4148b911e4a186c79c84ab0d0e18fc9bd97be9723082c16982568ab34704039421d9cea01040738f2101d63cd406580bb0376057499b8f25043a136426d85591e663cc41378bcf06ce14ec03791c32fd508760658e7501ce3c8499b8f2502ba06ec020807f017a02ec5c88f31043a09bc1b3806f23ba1cac16a87551e5a05041c3838f0a76575a5c8c0e71e4239d40ae81bb00fe017c0758f35019602f4250936b0a865d8429d8f370e561cd4397881b100660c416b8f2d1e724bc4342821fa52a16e210ec0cb1cea039c79093371e4a087410f8037017a2e4424a455989b2136c26e8f331e623cdc2ac8bcea66f05740dd82d3266e53dc1b3984d9e56612e8bc8f2cb093055c0ae92c91e394b3e165829b259e5de2c12c53b0a8660922cfc1bf1e42167c73a584785da00cc08398470d7a51d436d826eb08f00cc1768613302609bac22c7df302614848908f310c06128c23d58438ab63cdac20c4b31e6960fe174840309f60e1c1c786bd0c2a153caeb583da64a3caac1dcf2b04e63c8ac1cc01504ad60de25085c51e6960d60c48186b06706f4167881ab06301fc16a91fa82db05b4795582f815202c426d84d909ba137c7988f331e6e3ce40448bcf2bba4504794582d89e617142dc53f1a5064fc2c15c06924ca01bc791803b0426010c01c92831e5d5fb679583831e395e562a88bd08b3f606c0328f2901be0104039872b0fbe474c2cf8f25059a0824c0782551e720d9c27f84f91e6e3ccca1294c30392071429d8f1d27ce3c7a2cfd81b1e52037c02080730e6a200c39587df09ae167c30197ff1e7213fc27c8f371e660204a61853b0a863c740b7979517a20e3478f8f2d03865fb22cfc4d701be4a1479984f91e721a2c2cf8516b053502c73a981b00826082c13c0411f6960960aa8f1cb04710a4795582181b201cac0fc0df0d1a145ac0ec60904ad606e2508e74aff70a6c180528187063caa2cfc4a109d220f4942847b25023ccc2cf97fb1e6d6066220885d0fe647e49f49817894639d2c0ad5d71e61604e1be8f2aa9ff01fca7f5811a7c23c9ac07c0df05b61284751580dae963cbac05c2cd00c646cc8d58207041e0a641478f26afcf181cc0397e6b0133cd4bfe94911e61184679a8603059a601ca2182f50e82136c26f84dd1e623ce479b806b22823c8407691431e5a545478e855b0c22451ac03c00300223d328a0c60300d6186c79282cd288645045888f351cea12acc018f33300e5e1ac01c08109b21d02308c481090a510c308860300d6600c1b3976b23a61cac039803b2ced601e24284fb2855450630d8f25059a180c17586771e4e01fc10791b3300e450479a84d92f0e3ccac03c4fb090a16e42e58f3509b26016a488f32b00705540828616aff713dc04480692b7e161c01a8f1f038606e40e08f2d1e423c74176838d019210040fb92c8a503004c168868b01be136c032874b2502200cbfd57fd8c0a127c34580df09b6600c23b91f92ff9600e34580df093e136cc0197fd90025ff2c01c00901be127c39780731ce95ffe79482d101be12847518f252ffe60061398f2aafff3ca4250868b09b6037c791804100e61cd440197fda55e5fee2c98516aff34bbc0b8c1711e550536bfc8f21029a05b408181531e3e070c79684192c4e270abfcc1b91e3e05c4b5757f783ca3cc29dad3b5120d5fd61ed8095036d5fce09093a2afe30c841414fa98ca20c5cbd24f559eaa3ea2b4bd1f51b1133ee67d8d4107c2339a5ddcce11b160f8469d4baf975e326c1f78cf8975f0fa41f28c8a974333ec1f483e519192e462a986bc971f2e3c5c88ba307de2eea5c7cb8f17420f845d745598ab2467ab2cca552cb22a0a532c2b50505295652a8a64acaf595cb4b520b99320fbc67b4ff781aa482a7a0cff7053e0a6c7a04ff79e7a0a747fb57efa0223bc27eed7ef1fba132c79a57ef899e131479957ed859e49f2970c0d925c245d2bf5c15d02815fa621e93e8a8830334a205175898a45d2bf3c2db0e815f26be482c4a7f70b5c9fd4a57802e11d252aca5514ad5f966028b9904563332bf1c3e507d23222b46d443019110962e280e902ee10941024d7587d25a32692cd2519960f846ba57e183a64a1abefcdc10b2636a2beece932fb72a142c98a88afb332942cb8b00933f267c1f28946afaf09a414057d5823e514abe9c2452a015f46893916922455f3e12295b6a19b194c86657c9803e00bcbe457cd8bc2157c9b157cb87b204aca294fb79f6e3b0abe4c317049d3ef614f829d1f795f1e18b86a0af8b09d415e57c38d721aec30f57c1850e4892b98d06b02ba403aabcc15b1f953eb619595788def128c37b4f598c9e5cc2766c28712b53a0635d85fc9cff3d647d64e7d9cfe3b3473e829b1d013b3614e829f1d99371e35c8dc6af7f3c8c2f88f2eaf7b02fc1ff57bb817e030434157b9831a07829c4c031003e11aa76ec6dd0c493b2e1e993888c4b09a431286bb072d39fe73f8ecb05423b72a4dc6f10de6526aaf2c037006a0cfa357c6af2bc95ede134831704f95ed611e9660af67194450257b187a251aabd7c1870b1d5eb66098d1923223212bd5c5930b2e2c62bd4c2c52f4f038c8eb57a587ae08f415f560d87ca583490957a38d9604e41f484092ec6) (ReplayFast.packedGroup 6 0x5fe40dc8f212816606c38a8e74aff301f4bb0d1e506ce5fe2966c07d038a4afe94691e49d535c2c792976130aa3c9c10784d702063c7c03e83931d523cc427d84fd1e6e3ce40e292be9d534b3479a970b1e4a5d84c2a8f2709ae018c0818f1f00fa0e4c0778ea91e7213fc27c8f371e66071422087470e96476c3fb817f0b2e12ea754c20f09ae040c78f839303ca183c3c494ff0fd207147548f37088213dc79952cdaec2615479384d7017a075c796970b1e4a040c78f8393005a13bc96684f11e623ce479b860f038a53fabb0c10330d63cd427884ed0b213aa641e8e748f43070c077976083af040c78f81c303ae476c0778033052e5d84793478f8ab661420ebc1d70b56040c78f81c32e163c94031807d020a0e4c01a87470f1e3cdc3d084db09b23cc4799855b0feb185c5e747a1806a04140eb81031e3e070c03e83932e163c9403185ab0e8e00b401384d701921e3c79b87a10f0a00cc79a940b256a3c84794840706061a14340860323c262123c7c4dd09ce3cc430b9841291916ae013802d019661ac06484f31e69075e0818f1f038603bc013802d00663ce43c780cb30d6032479a84ef09e213b47988f371e661be40eb87f510ba62120ebd86b1e6a13c479b80a923b6203c0bf85ab031216ec0eb8ea91e411e3e79c970b1e4a181c3c75881820a040c27584e909ca3cdc7988f3322be2f3a3c7c1031e3e070cb858f25072600cc14b8f27041e0f1c3c7828d0c863ccca7f9819806a135c261478f81de1e3c8ed8182ae174a04b85471b89d239d425086050e355c2e082803304de5c2c79886158c2a187435e570b820a00cc1378a731e72040c78f839308da620473a98193106071479b84f709e23ccc79a970b2ffd6066019986b1e6a13b47999819310b0a5c793588394e639d479c84e90c0601f493a58819cea00b401380c901960414019826f14e63ce4274860302063c7c03e839324ea00b401380c903723c84a0592972ffd61fe157813f1e6e14ec2dc85c90b8a60140765879a5ee04f40a18f370a7616e42e49877b0b23c82c13d40b1e4239d40ae84a300ed5c2e798826f04e2180c79198271ce90e4ec3c83931e720b44bbc4b91ae16050a1c9d879059203bc0198b9109e613f427f84f91e6a3cc479b8f3330fe09bc1b3849f07263c742a192f72e17453ca614393806661e4164987f04de0e4c1c68f2d2e1661dac3fcb910c0613e479984ff1e6e13f47989879059203bc01982971e4e0b547968403253a0d9c4258f1c972361e41648027005a00cc06482971e4e0b2c794987d172260eac3ec3210cf929ce3098a72b0f714ec9bd8f30b0f33c941698f27059261560198296a42f0b2490b414d839605341bf8f2c8f9b181c16d82570f12200c3e69854805f17a432b8037006600bc78e815509161b6c242919f2b4100be301802f04c63c92017d87930d6081c017802905b661ec03f80811e4e3ccc16f821509ea3c8c0648e7501ce3c8412b815d23a61cac932587b85b6137cc358207236561e60178029039206ec0e38f371e423cb427d8f0aa7eb137c27484e51e6a3cc47998089108d490e0ae81bb01de00149fa9835248561de16a8f26b0eb071c030986b0e56003c40d82d9059e5de479258738c06186c41e8f30b0e30104c37c2711e4561b626f82dd23f548661729218aed701fc14d91aa90eb0dac43a976ab0d7036473a586989324c4ac33c2ab1e4d5f9e16d97e6b0cb12cc9c6586189566182c31c0d71ce94c2e168930ab0c3137493e585fa6f614e2c2ec4e909d6137c2728f311e6e3cd479984b32f0d616e2a1847ab0b3057473a5779b00a3ca2897ce751e5a101c16780d530023c8cbbc8299053644bc793585780fe3c9ac02c2751e554c2e3448302a5b301aca2180c927f20b2417682e31e4e3c94794820f25b2095c3c487cd2616190cc02585585b6135c27d84ef09ea19cc79b8f351e6612ac06c98030b46145ac29c0d924f9614627e8494843b0b5c79c82cb1e522e4410e40a7894602cc05382c900d2510c22098510c06448413782b51e4e00cc79182cb00823ca4039872b0fbe11d429d81551e3a150c10e91431e6d61460538fb5008260ea73dc4a30c1239eac27c157027a06ec0bb8f20af7f039c9904bcd9e465efc5e65843892e12a424784431e5d4b66a2186090c0e3cc496c8f38afd70b9c793807f05c23ca41778f3900c20b2406f84df0d161d2c3a187cd0ece19bc33986430df23ccc79b85871e3e4fd4bb0c3c703050e7679c868b09be037c30182c9018e14ec242839d1e3a01840e3825d1e4a0b9c793942f102219bc33986430df23cccbb08f3684bb071c030836b298e47ec904920f002a0972a63c00f0022531a1cec48907395d8624495bea42b1a2c90a53379e7213a42758f3125e3153c79b5295837606f48e0cf1d071a3cb25c8ce750416089c30d8f310c06032c05e8041094601cc7da872b0e5a3ccc5c8877b1e520a6c117956f2f7d2e460758f351722136c26f8f310c363ce25c8c0e71e4203ac79a80cb017a1d543ef80410c0601fc5c88f3109420dd441e98210a76005c3988779238202bc16a82d71e5a3ce43098619252a3c740ae8543027a3cdc1b383fd0b7210142dd81e6a52b0e340aa91dd820a1af28e0c05f23ba206c78e81b9037a3c7c796838d27cd2e460738f2101d63cd406580bd0082))))) (q (q (q (ReplayFast.packedGroup 6 0x49fe946875ca2bf0b8c1748f291e4e618ca7f4ec99cea1d741b381471e3a00cc8af815d30ba3cac7908f391d923c941b59273a4e63cb28afd15f015202c426b878f0c06051c78e839301de00d403b8497091a14ec09f914d2e023c9430d985d1e71457e05884d70eba0d9c0a38f1d01de009c395875523a604fc29d927f1e6a1364c178f33259a3c941b5915f1e5a3cac8bc80eca4ff00d426b80ef0162051c78e872b0eaa04fc29d9338a2bf1e3c301875d028e3c74013836b23c23cb49fc8f269cef051c78e8027005a457a3c7c0350f1e123c73b9840a2bf4c540758f2d25360dac7924e77806a1e3c24a92f130d6051c78e81c909ba39d401a878f091e125c24a853b028e3c741c980ef22be04fc3f1914d000639da8afc0350f1e123c24b875d06ce051c78e815d09623cac7908f2f0086270c792836b22be3cb479c9273883249ca4e1c39322423c9c03f927c8f1f1d741b381471e3a0e4c07780350066031c05e84d709f613d427784fd04de3cdc7998f351e723c940e4808130d60dac7968f2b0f1e1f8c0ab915f0922270cc3b515f892e5f9c73a478f89de3cd4c3581471e3a018426b84fb1e6e07241c984f51e66020440d872b0eba00d429d8139092212c479797031ce91d760a38f1d00c20e4c07780350eba135c27d84f509de13f479b8f331e6a3ce40e4808130d61d2c90488030a761e3c248849709623cbc34391748f1f1d7427d8f37028e3c7426b81c909de3cd4c3580ef072613d47998081241201843a588030e92204427e8f390c0639d425586870a2e1674339475d9cea1e3c794915f1e6a00d43ae848d0a76123c0a38f1d01de153c79b81c90286453499b815d1e42502c93f5337b0c6180c0a38f1d07265c0479286150c36041c79c8f1f09d6509a3c7d15f1e6a00d43ae848d004e00b43c780eb24324cda8afc0350eba1234978986b006a1d742478603091a14ec0a38f1d072603bc0e484dd241201f4a638f1f1e4a2f3608386148ebb457c8a687311cea1d747928bcd1e5212c4994d36f1e5d4b360a3803309be137479c8f371d920cf42c38108979b00b43c782e125364fd45e6475d9cea457c8a687310eba46ec24b839325ca4b3479480a90f1d4b3624b8393259a01ca972d291259b001c12a515f892e051c78e8035259a3cb497280a5016207240dd81c11e6e3c8478f810722be3c942a784952652185ca0594a3a5b23ce2994c78f1e520e4c01a84950c06185c12d8f390f121a2c401821ea5cb4b347968497028e3c741c980ef006a009c0168143027a14ec24a8e750c0605749bd84b31e423cac7978f351e16010cc35982f1e524afc3468f2524fa186c1be86a312654b3624b81471e3a0e4c0778035004e071c92b813d0a7612543018e7502ba4dec2598f211e5e3cd4c17804330d61e3c95f8f291e4a1a3430d927d0d4609a449952bfb00e47923c7c1471e3a01841c980ef006a4afc17082e305be3c947968f27038e01fc3c791fb30d63cd4259848d091e14ec30192570eb71d6c35352bf828e3c741c980ef004e00b406488470196039c79a8e751e4205740dd813d23c645340018731095601c28afc1471e3a00d40e481c11e6e3c7c08386150a9e1252754d8051e492f3679c861b30f91e860738f2102ba47123c7c759241e050c97286a68edb1da4907820f03af0dac12a4147806a040c0a38f390eda075c798878f0b15075e0eb81471e720bbc79287a105d63c9c107839330391e860eb81471e72040c78f82f11e5a0bac79383c71d5203bc3a0c7410f011db60eb81471e720bbc79282eb1e4e083c1788f2d02063c7c1c986030f421db412b414783ae051c79482df05c23c9c7928bcd0f02457c30191e0a2bf2f343c081d7028e3ca41708f2505be3c9c10797f703ae051c79482e11e4a040c78f82e31e5a0b7c79383c7020a031c01a849522be3cdc37c86071a812f360818f1f03ae051c79482e31e5a0b7c79383c71d5203bc3a0c7670305051e3a08f31028e3c940eb80c7006a099c2aa84948e83051c7928e7500be040c78f81d705da3cb41738f2730c63aa405d807d072603bc2748749205a1e8c0c48741080a101c79093291e551d06c31930a828f618c3a08f3709d639d4754806302063c7c03e839323f647e43a491bb028e3cc430781e523ca0064003836708fa469c29d815702a5051e754806302063c7c03e839323f61cbc0eb80c7028e5f9c24b8555261d051e01a8157028e01dc24b848c8e83618c1c98035004200cc3a084df09d2620479a8f310c06156c98194a3092e3cbc73a868926de2f34395873323a61e8c414825b060218fc1b382990bda054c79583bb049d1d06c318e751d52040c78f807d0726075c06380350e823cc430797608e83156c24a848d0c06125c3a04ea983ae031c05d81031e3e0e4c013802d014a02c40e281b903863cdc7908f2d22863c2c1768f391cea3ca479292d91e623a8cc078497306e59e479a41d7804e00b475480c9259a3ce4bfc8f3303ae3c8407497bf30123ca20ebd7f91e6660640818f1f03725c2c79292cd1e72181cb858f2502063c7c03e8393005a009c75480c90196075c95f8f2cb0ab606c7518e74aff312e4081858ea59b3aa40eb8f2d020a00d4b4d86030c2e3cc496684c31e654b3601680271d52032406581d71e5a5c2c79281031e3e0e4c27092cd1e6e) (q (ReplayFast.packedGroup 6 0x3cc42c3885d1e6504de0f28f3700323c7c08381471e3a0e4c0778027005a00cc1fa81370e363ce4539876d09fe09bc0648367241206ec0e38f211e5a611c2dc81fb07fd1c6e3c38e750eba3cc4c0297fe826f1e1c0f28f3707ea006478f875d1e62051c78e83930f1e04dc4e18f390b0e3ccc040871a9387051c78e878f026e04e40f28f3707ea1d747988061072603bc3b684ff0e8e4534c3c478f9cea1d7479881471e3a14ec3c381e51e6e0fd41c980ef0066212c3c781bb038e3c84796884d1e72472cbff484d89fe50aa425c1e51e6e00643c18f1e8f1f01848f1874b24c20d9c3f4800904de180c41e478783ca3cdc1fa80191e3e1d7479881471e3a01841c98027005a3cd458884f11e4203240dd85871e66020440d872b304d1e0e04085ab8b0e3cca1fac027005a032cc3580c909e23cd20f2c1e51e4a0fd4c31977887eb0fd42d583670066079479282ed04de4e0c793807f0c06051c78e81c90eba3cc403083930e961fa4c0b985a8b57079479283f505da051c78e81c90eba3cc42a1839301de16ac904875b80fe1d0e9168f268b571d7479885ab0eb50fd60f28f250eba3cc4013802d07ea1d0c065986b30c63cd4794921905c21d6e79c86050f051d0e796875d1e6203bc0a38f1d07ea4bdc3ac81e51e4a07242a1806107264824c188f2705ce1db21fac1e51e4a051c78e81c90eba3cc42a1839306ce60147948f2b30c609ccc0b8e751e4601040398735138649f43f48603264507961fa8f290eba3cc43a18f390c1e1d6c0a38f1d0f0e1e0c1b381e48eb71d7479881471e3a03bc16f82e31e4e3cb41b5875b25ed1e1e3ae8f310e863ce430781471e3a07242a1839303051d0e1fa8f29028e3c740e4875d1e62150c1c980ef05ca16ac3b692090e860d9c1b58f2128323cb23b6c03300fe62123a1c3f51e520b942d581471e3a07243ae8f310a860e4c07798590fc50fd61fa8e748e83183c0c143f5b0c6051c78e81c90eba3cc42a183930066060c3078f3907ea01fcbb28f2687eb051c78e839303923cac3ae8f310a8603bc3f1920902ba0d9c1b592731e41060e9c08a7708f900661fa8f2d005a00647948183004e618c3b680c90e863c940a3875d1e623c743a084db281639d4790928d10811d061fa8f2d03064a3403e87431e4a051c78e81c100323ca4c3187410c060e4c8f243f580323ca43a18f25028e3c741b583f48033006479c87431e4a051c78e81c100fa1d74798839301de009c01682e50b561db406480e701d639d47908f3502ba136c79591e306ce0dacc25476d80323ce40a38f1d038201f43ae8f3100c20e4c26b84f909fe13cc3a58f331e6e3cd43f484410a86127c23a4741828e3c743a18f250e820dac79683670306100a3a0cf2903061d0c792875d1e62051c78e8027005a1d0426b84db0192502c73a88411e411d0679483f51e5a618c00c8f39028e3c740e0807d0eba3cc41c980ef004e00b490485431e6e522c8a143f58306618c3a18f2500661d041fa98848e831d7479881471e3a009c01684d709b60324a058e752a2a3c820c1c0191e721d0c79281471e3a07041c980ef05e20bac7968f27078e1db40c140198e863c940a38f1d03821d7479883930c1e13a400c87411e52618c3c7836b22be3cb23a0c0190eba3cc43a18f25028e3c740e080ef05be0b8c7938f2d078e0dac3a0884c80331d7479887431e4a183c0a38f1d0f0e0064c3187831e5207961b5983d1e5900663ae8f3109d21d0c792860f028e3c740e0807d00c20e4c3a4874b23761fa43c781e51cea0064003847d0272469a3c7c75d1e6213a40a38f1d03820e4c03e87431e4a183c8f247878eba3cc427487431e4a183c0a38f1d038201f41c9836723ca1e0e3ae8f31028e3c740778027005a032cc3580c91e6a13c42768f3710963cca3a1c75d1e62051c78e80ef004e00b401987430f06032cc3598631e6a3ca4170929b24324ad413784ed1e723cdc1b38f330c0a212a3c1c17b0e861e0c0a38f1d038201f43ae8f3107261e1c79c8e750c0a49d23c3c07d028e3c740e0839300c205ec3a187830e8e45343ae8f3101de00cc177826f06ce4bdc79b84ff30f11e0e3ae8f31028e00cc2748f3905de09bc19e81088e8705ec0a3875d0f1e1e0c79a817b179a0bb43a181471e3a07043ae8f3101de009c01684f32dea032479098270e5639d43aa815d30fd1e0e13498051e5205ec5e682ed0e86051c78e81c100fa1d7479880610726136c3a487a30d1a4bb418147438eba051c2d5878e87eb1d7479881471e3a01f40e080ef072648242a18f3723c6055c03087490f061d0c3b39317078e4a8c0c483f5080a1e1c7904bcd82f61d7479881471e3a009c016878f05de2f3426b84db01923cd4a0580eb1e423ca473a8ec982ba44ba5e6c1470eba05ec3c782ef0b56180c0a38f1d038201f43ae8f31072649d473a478faf8604223aec1471e3a01841c9875d0f1e180c76492cd1e4a186c79c8bcd1e3e01f40e092fb0e921e8c408927f1e5a6014794868926160fa4339527f8f1e4b34792826724fd4bee3c792cd1e4a099c013802d019661ac06484ef1e694b3673a878f0c061d741b381471e3a00d41b592cd1e5a3cac05281c9037604d479b8f2109f610649f08f2723c2474c3958077092e4bea966c3931d921e3c30181471e3a1d741b58f2d22be) (ReplayFast.packedGroup 6 0x129c7ee92e1087e608432c872b0fb212f203ad8491e4100be754802f2886181c3048f391e620b94160402f805e019c0348f1d1e4a01d4155892f06d66132155c02f1cea01ac79884a300d23c941fa836705563c8c13b8f2a80eb39d4017806b1e62128c0348f2500ce0fd46e3807506ce1b741cd82771e460aae12c80410ab101d6795802f00ea030c99240759cea01a4792806b1e62019c1fa8f1d00323cb4b8a82d9038e1c54a7b84db02ae61247958f351e4210a48f8402f8f1e3ce4a218e750f9a00bc792862305b60aac94f80c91e4e01d4171807f23c23cb43c2920f23a6203c395883d00ee055c1f58f1d038e0dacc2e92be907b39d42548f2f1d1661747ca8f36805f1f343c78f39288639d494d802f1e6209c479183f51079212e0ab92c8805f135c17094430032211c27d84f5090e122c2418f351e6e3ccc425803b229609ac017484b810239d41709443108e3cd4255868730d6017cc1087330e6a1cbc41488030c82218428b86e31e4216ec2c2861502de3c740e4986d1e5a10741c383fa8f9b1f34754483d9cea128c02084d700323ed40398f330e5613dc3ef8f3708f6616cbf698248f9b1e3c79c94431cea0b6c155929f01923c9c03a91e123a61cac3e68f3109d21c523e6ce75308639d403980431e5e110c258848e85570b6ca218e75018e135c41e87151e62211c79a86870f9a083c79382ab04123c8a38ac4a30e2920f61fa8e748f1f510c73a814305ca3cd4064986b09fa13e47988f33250a1f9c8dd8fb500823c8c1388f2523c2619a3c3c039088611247978f33094a45d23b6c2d123f51d760df8f208b3f0bd479c84ff1e6e0194c3584d70426086c7918f270596167c346976a8b3f031c2cf47579e521a34c3184fd09ea3ce479987570426086c79194091e4d1d5e27a8f3309f63cdc27e8f3930c60064137871b1cea1a9e25586a68e3707240e591c08d4f017c04082d109ae485493e940d0076110c8a546119d1612ac2a78f2f179e010c79998051e521a3497043838c224a540e683671e52618c00c98131e5a101c3538f2b07060e141bc8f1d3056490ca1946a79e5a3c9c0428f1f078e22244a083af086118460ae97ec8b5f140416698630c06600c3088f328b5705bc0a743f581aa3c841fa81771e550fd6c358f3501aa3c848f898631e520354c118f2080eb39d406a8f2130c63ca4c358f350196031c17282e105be3ce47928f270c0e47843c487e900ea3cc41c9843d1e5e173c0b6c4b50a5101d673a98631e520b8479282e51e72181c16f8f2723c21e1440782e31e5a0354790807502da0fae00c814f0a76156c2d78f3680eb035479098631e5261ac79a8f1d1e5610a403a815723e101d6c318f2905c23c941718f2d06d60b9479c860705be3c9c8f091d30e561e148a6986b1e6a029443a813d0a76001403a849709521ad4797439389464fa20a3c06929b23c9c39987a30e561fbc02f944301924a6c17782ed1e523ce479698630d1213949bf930b07d64fea0a1c0eb243102a67908e7502ba02a405880b3028e01a40a18f251e523cac1c98f2d22f20d9c8e24393815202c403481e5a9ee3c920a3d443028e0b9495a4143826e01a40a18f24828f3c8473a8f29028e3c940f28e75026e3b220f2cf211cea051c79281373026100a0a3c13702872104a8a836708063cb209bc2ef05e23c94a8a8f2c80331d7479880191e3e04dc27384e10b563cda09bc0191e3e051c78e839301de009c01681e51e6e1a9c0a1871b1e721db427f80c9026e3cd4a0592c11e423ca473a815d113504de0a181e51e6e0fd435381371e4a1d7479881471e3a0e4c3ab8f210376060e30481828eaf050c38d8f390eda079479b83f50d4e04dc792875d1e62051c78e80610726009c01695dd303639d479487450eae1f9c3f491bb0e6a4b9409a80768eaf1d74798981b03ca3cdc35380191e3e530c2d5471b8286079479b802700323c7c38d8f2925823cd43ae8f31026e3c941fa839330a91c6e3ae8f31026e3c9430781e51e6e050c1fa86a7028e3c741c98027005a060c0dd8f21162239d4c078f3482871a9c09b8f2503ca3cdc00c8f1f028e3c741c980ef0b0e3ccc04081430e363ce41788f2d038e4a3a38dc14300323c7c0f28f370b0e3ccc35381371e4a1d7479881471e3a0e4c307825d25423cb432182e91e4d050e06386a703ca3cdc0a38f1d01de0294c3598631e6a3ca473b82e505be050c79c8f270eae1fc438d46a7826e3c940f28f370eba3cc43c3986b30c60fd479a8f29018e39dc17282df1e723c9c30786a729f21c6a3c3c75d1e62051c78e853b026e3c940f28f3700323c7c0778027005a1e1c0dd81c702763c8479685c9109a39d42c38f391e66183c220878f16223cd4c07883d1e521f9494b841d229a5934c278f2a8f1f031ca154787909604dc792878706ce1e3c796875d1e62182409b8f25028e3c740308393006653fc8d98f2704120a3c9f08f2305560a6420291ad1e511e1e3ae8f31026e1e1c792478f8eba3cc40a38f1d026e3c941b587878f0e1db43048393026e4794792478783ca3cdc00c8f1f0f0604dc79281471e3a01841c991fb241e1e1c79c82eb24963c9a3c3c75d1e620e4c307825a826f079479b813705ce3c9c1778f3900fe0e4c1708f2930c6051c78e806105da3cb40e3874b0fee1c6e00c8f1f0eba))) (q (ReplayFast.packedGroup 6 0x606c16092e500124d143c4414d805e032c0c14147803205c494092c8826f139c3ef802f019639d402f847b08fa1284009940b0eba206a05ac01907c500be0b68f31016a00bc27d814d1e6d00be0b68f31016a00bc78e81c71e5a04dc0e08f1f010a01ac0e48f372286528a017c28d060a3cd409b816d1e6201ac01781471e4a0b3473a801902aa053c1b38157084a1cac8e9924b04aa096c79380070c06021c5e792eb01923ccc79782eb05563ce2212c28d060a3cd40b68f311cea00bcc3183eb00ee3cbc24b839d88861232146c0b502da3cc41468f1d03924bc2146c16d041f155479840b5860a3cd409b816d1e6201ac01781471e4a0b3473a9863003202d4793820f1e5e010c25383eb24fa601c39580810022180c8e98f33271a2f3c12a84f506ce4fe4796836b1e3a15b4964420f816a3c9c04383051e6a04dc0b68f3100d600bc0a38f25059a39d4c31805f0886083c8fd80811e6613d49fc80c91e5a0bac79c828d0c060e74c038497228d0a360a38f250c0e231a107c0b51e4e021c1828f3502da3cc4035802f0b3e083c24793f90192123479682eb0739083e2cf83051e6a04dc0b68f31005e051c792986309fa13d479c8f330d16020410784910c061094c058f2c841f39d402f802f30c6051c79282cd02da3cc427a8f3309f63cdca12879b060a3cd427e8f390d160c0c20280b51e4e14ec10792031e59083e01781471e4a0b34c318e7500be04dc0b68f3109ea3ccc040874b102613ec79b94250f360c1479a84fd1e721a2c18184050df2217c2d68f2b1e4216ec0bb964c816b0c1479a813702da3cc401781471e4a0b3473a986300be01fc10794ff285e47ec301879110221cbc1f58f2f0886167c9c6948d091e3ccc79c80c70c861a2c05a828d0ce210141f292e91e59167e73a83051e6a1cbc1f58f2f02da12c479843eb8086129cc104305826e05b4798806b005e051c79282cd1cea618c02f84ef060a510c06482eb1e4e01fc1f591fb29fe1cbc301936f226e3cba1f5c30502da3cc403584ef2886032417883ea88f306ec7904425826e00bc0a38f25059a39d4c31805f003246cc8f2800706ce0dac8d3884b1e390c161828f3301023ce40b68f3109de04dc01781471e4a0b3473a986300be1a2430392d91e5a0faca28937f23ca0fa43cd930a87d73cb427781c7039606f478e8f371e42156c2e585b8860b05b47989865028e180c840814702da3cc40178f39060a3cb409b8f25059a618c8a3853b04ba155478e430582da3cc427792d9026f0c1478e84d702da3cc4035802f1cea617479c83eb1e6e13742718f351e6612cc8f4938d026e19dc3e58f2087d7617479c83051e3a02c40b68f31005e618c745854f1e5e0fac79a84b301524504a0e43eb9cea02c40b68f31005e051c79284d9094e3ccc2d78bce860b05b4798801902e20b9e2aa814e82db006418280b102da0b9c29d83e382e2053a182ce75005e618c0a38f25059a182438a42ff89e250aa173c16d00ce0bfc27084e71e660b9c79b42ff805e051c79282cd30c6060a173c2e71e6a13c473a91e905fe125cc1b852885ff00bc0a38f25059a39d4c318ea31e720bac3048f2723c21e248e987e90e5611e4004929082db0b9c79a802f028e3c941668e7530c63c74795816d0c060bfc79c871523ee139c7998f3701520b9c79a8587084a05dc0da87c885ff00bc0a38f251e3a0b9c79a82cd30c613a43a0853b0a863cdc2e28f1482db3c7401781471e4a0b3473a986300be05b479c860f09d21d0446391b323ca206c00381392a2505b678e82e71e6a00bc0a38f25059a39d427986090946231c6e191f723e63ccc79b80a90b960bfc79391e123a61cac9b7816d1e5d0bfebb9802b2b7d0b9e01781471e4a0b3473a98630942136cbaa428980be206c8fd927d0e8a1cac907800700ee04e412a4147805e0bd473a830505de3ce41f58f35028e5ffc798414785fe0c141778f39005e0fac79a82ed1e5a0b9c79382c930c639d4255828904ce3c8c9c6814685ff0c141778f39005e0fac79a868b09be0b9c793807f05da3cb416480bf00d2618c73a8019092e0a2479182132ffa3cc417f8f370c22180c242826d02aa3c740e397ea85ff39d402f80190396618440d803b0ffa1e1a144c07f00be010414d820b00e61cac399878b0f464fac14483f505fe0f8c32e881a87d70c141738f2705de3ce401798631cea1a24c008f230f1a0fd4321879f1e661cbcba59328828f084c0178e75060a0b9c79382ef1e720b2406380bf00d200647998643028e4dbc79780590072110c79884a30c0a099c6e6430580d20c1479a91e91e66167c1f58f308b3f0c1479a806909de5a321f5c3051e6a01a41f58f3709e25a321f5c3051e6a01a40178e75288603242798f390c0a0b448fb814d829a3caa182c069005e0bd473a94430956032418287571e625ff479c859f09fe13e41378f371e660d9c38d97ed0a862e44a6180050fd21cd416043059cea00bcc318019060a3cc430d84fb09ea122c79c8f371e6609a4131815507d61a9a182c60309ae39d4255802f0d1a618cbfe8f3909fe13e479b8f33250a1f9c8fc87e90f46200439a981f10c201dc2dd8f2102ae0814202921d060a3c9c2acc2990a610fd616597fa829b05341f5c1c91e390b8e02184a725c100be0178f2885831284c1042ab8a02) (q (ReplayFast.packedGroup 6 0xbc0738f29000a3cc400182cd1e4a60a4c1d400580060b3c79682cb1e4e0b4479c82cd1e4a604c2904003805e02e4001800f1e620014a05982f09ba4bc2002c003002200bc07680071e663c840078f31016a3c7473a805b1e4a0014395875523a612cc8a3938d0a76180cc1c8842800f02d478e84e509c6001a002cf2100b63c9405a8f1d1cea0574008802f01da00ec001800f1e62032c03780130966001479791370d6a180c29d9701229a210a02dd83b016a3c7473a815d00223ca401d802f019602ec93287330f46016c79389bd259e3cb202dc7330f460044794803b0006003c798802f0196148479c86892616217c20296271e59004601d8003016202d478e802f019639d407580e71e6a3c84008815d1e4a3cac8bc94f71e5900ee00180b1016a3c7401780cb1cea0d9c01d8f250f42000c1b3803b1e4a016c26e8f370a02003c798802f017203b42a7982e80b702d478e802f1cea3cd4a0580eb1e422104794403b86ce003c79880b1016a3c7401780cb1cea600479180111e6a502c0758f2102ba49948f783830e561e8c3aa81410a7600ec79c861b0966507201dc02f00223cd40758f2928163c840078f310d1213ac42f8f37307e3cb2008c00f1e6239d426e84df1e6e3ce430d8610801f02d478e802f09b613a42738f352816001e79c80a91e6d000e0018f25001e02d478e802f017639d4003815d1e563c841be874e800f02d478e800708f2001c02d87330f461cac3ef80b51e3a072479b800f00063c943ad80111e5200bca05803b070e0e3c0368f3100ea3c8c3a1802f01960fd4342868b26ce3ce203ac02f281602e405b8e75003204dc79784a7087a11d429d97ff109a3ce2036c02f281602d478e81c91e6e39d430a8610807700bc00380b51e3a070478f800f00063c943ad80111e52032c05d8e75003200ec79392cf307500ee0c381f127c1001e0018f250eb6004479480b51e3a00bc0658e7500be469c01d8005008601048f18f2f1e460d9c03a4003801e39d405a8f1d00063cac0ae8f21083201b2001c00f016a3c7401780cb1cea04f420280030e62051c3bc8f2103763fdc2ca81e6800700bc0658e7500de016c0018006828f1064795413d801e01b697e802e80b700bc05a8f1d03763c84a0581c91e6e032c73a970300ee3cbcc0d8e8b1e61001e02d8f29016a3c7401780cb017a39d402f881b23f6469ca87872b241e001c29d807704ae125c239860309263cc202dc00f016a3c7401780cb1cea039c79081bb238a3cac1b38417002201fcc084011816a3c7401780e71e4206ec0758f35019602f473a805f1036469c3958005008601dc3f18f2f094261ea007c0b51e3a00bc0658e751e5a071c0078f2901ce3c840ae81e52ef2003e01780cb1cea017c05a8f1d1e5a071c00891fb241e1d6440d87730e56003c05e80131e5e016c792836b29ee479497281d7029a180c03680150582495c798853b25d5016e00780b51e3a3cb40e38e7500be00bc065801110361cac0098f2f00b600ec0208f2300eb084c01780bb017202dc73a801904de180c01c96a908863ccc8fb8f3080b7003c05a8f1d1e5a071c73a805f005e032c008881b0e5600648d398491e4205c4a0540139cea010c02d4011801e3cb405a8f1d005e02e400c807f0102000c0088f271e66004c79182152e3e3cbc02d872b23a6075cc008f2480b700bc0658e7500320fac037940b00e9004e17a822704fa00bc796800f00b63c84a0580e91cea01fc793801300060bd406591210c061a3425580730e561ccc3ef87ef0f4620a4c3983030c823ce43518673278624ca02dce7500fa3c7c00180b51e3a00640ae983526c1003e05a8f1d1e5a071c01780cb017239d400c836700b63c940a3807f0102003c7938f33043605b4797971f1e46060ca058f2102ba04f20c1c0811e6600bc03e8f1f001e000c1b380b51e3a02f40b8872b0eaa495c29d937b1e624bdc2c38f3682e339d401780cb095601ca09ec13d238649920b6c147001e000c1b380b51e3a071c01780cb1cea05b479480eb01ce3cd479084a702ba50cc038416d828e01f478f807f1e4e003c1b380b51e3a00bc73a801902da502c7908407306a48d20b6c02f019605b439987a30d1a1564180416d87d639d20a3c367016a3c740e3802f019639d402f881b23f61cac3b98759029a051c1f58f2e829b02d478e81c7005e39d400c8f35281603ac7908f2924b6101c78f98351fed051e05a8f1d038e39d401780cb017202dc00c8f2b06f20e1409b8f23008212ac93e413784264fc202dc0b51e3a3cb40e3802f019639d4a7b8367016a3c7479681c7005e032c05e8e7502ba3c84a0580e71e52016c09b8f2f26f63cc425082890006004499a9290826f010c1f584a724fa1cac00891d304a9016e73a802f016a3c740ae8f2104a23cb40e380cb017602e405b853b0dbe215412e839f1e3e180c09b854f0b1251c42248497096259ec01d805b047e49f4bab9856826f39d4017940b016a3c740658f31279212843c18288816b04dc754802f026e039c79080eb1e6a02d429d85550aa23cc479b84db037e053416c8f2b242e3cb209bc0b5041e05b43958f29028e3c9416680b50a7618242a881371e6d05b600c816d02e24b220b6cf29028e3c9405a853b06ce05b42a88f3682db0b3473a802f09ce05340df8f212816) (ReplayFast.packedGroup 6 0x4e41b947c98ae62efc2c98bbc8f4341547fd815d1da91e6e176826e874f0e9c99847918ae62efa349d17306dd07de0fb86928f1f0cbc422478b89b614523c3c3e52306218c42d85bd0f0d1e261f2878310c51e1e3eb92128ee7459c433886f0f521efc3eb8773244d1e0e2cd85bd0b1605ecbd04773a42620e4640476f84561db67d891828ed712e42c44761814e18823aec3e524411d6e188870d00311d2e31c86371bbd1a4e18e843a87571eec1ea83ab0e964d9c38686930de91d6609485372aed0eae3dd83d5036e0bc41d583ad08050eae03582f107be13fc2cd867f0756540c3488537096e1d621d5c06b00d20bc427f840307563fe4b74969a8eb305d49e9886313351d5e27f969a8d274d9c348869301d91d3e26d936a8e9b06ec0f0474b85e2450c042975907fd1a5e34b86930de91d160af96208e871aec19e833b08be537a3a0c7052f8d1cf638483d12c1d1cce03596888e373c242648f068e2b3d1c81246b581163d047fa82a120051a9e9a3848c8ce702ec0fe409f81c2027a338cd0303ba33ca32ec3e107de356a308c4e3097516be16084db29a906d60d9804f0361014602a8051036916b605b82028b3f0a1cac8456d8c8e3e9c1e4455987a64462124c3d7049259ba2abc04f296d148608781610ec245b2274c3a7231511e6b2e8c96800f001c44e84790c7618d47284479913a39742f6889d2c3110961dd966088334e9c2fe4417adf654fc9d3845f2b590fd6a74917126bd0f8e386865106361aa21d2c3d72cdd0e1674091a0870717f430086bb0de60d8a1c0c3d12799048e19a83a502460d821bec3db03610d1e2429350860b1c9442c43038bce122430f42d3866a0e948cc42cd87ae08f4bba42ab806a0094097428f811213dc064428d96fa043c63d428b8dde1bcc2194289a02e3f3c0ad8ef684bb2adc2c98aa084b30f540db4255a2a216e210ec70f07aa4eca109c31b0865083e16994fe83cb05ec1e3858f0972547a0e5d26d068502ce32985fe815302cc05486db0daa1afc35c81cb1a3a0cbc1f781e5041e042c095919518a5083e35f85390962460c896884f0cae1ecc8ce862283cb0fbc0f2918310a21ea43df921f18a60f64095835f0b0a26e493341e58312089c0eb81e518a5079e085919483cb0fbc197858510c650d48ca81570392012c078874c83af0f649cd41cb816602a436d86d50d7e180c0e581d714da04e4894885110b21ea439281e703ca34aa0f3c5392aa2042c095849702c2058c60a80d506525c841a3944505b208240208f4c83cb072c0eb912910a2207c4a7820d0db61b5422895871a4e503c31d82271a0618dc22e84651a5a12c4b6a86b70d72098c112862304fa0c5c89841d783961b542bc8d030c76349cb6e863d1a59072e05480b3029b460c42887bf0299060e06d91aa82e35dbc90d828b0ed605fa0b6c3ef065e04e4a22414da4360fbc0bd896d10c504f6143976e826f460c1f4885b225a1f5c32b94ef081102d61ef912c81671b7436a86bf0d6e02d466680b308c614e42fe810b0256089ca398c04816b1b7436d8cc30bda18ec654912910a21ea409b813d016a051e25a8538827b1b7431b8cd30c7632a405486db198615e452e912910b61f5c493892b0532194489a870d19323224bf19213247a44b443180db039e0b442d291aa826f02a436e86db198644a442d87d710a220bc31b8cd3026e194489a83170e1a1a8c64c86572fc644b209bcb99026e0c7c351865719a257841438c88826f326464497e3247a542c89640b5821604ac60297e5069102ce65496dd0c7a334a058d63102f102a60588c6507b202a435c9592816302a436e8cd70d7e0ca437288510f521efc1a182270162194c7238be91a620f3c0bd8b9481631b7466b83290d7e02a437288510f5253741a140a99c721b6c70c912910a2207c35c86db0dba335c0548c6507b204ac1b182270a721144a078e4681533864894885110b61ea43df87d7015218dc72540a9a9fa2fa41ed86510dea53a438682271b0252fc69840a78d761adc1cb40758ca60904a80406d89ba072c40d405b81b61db201dcfe3031a3d0a017ca552cb20fa41f78a6680330f5421b400989ba034c264817f0ede476c3fb873d09760024048401385ca1a64192401187a25c9a007c557233d001e43b8f1310fa376a002c0532d51000e001800f1e4a001479682cf2ef100160078f25300a00441b3800f1e4a02d478e8e75000e3c840ae8003016600bc0658f2901da0b4416580051e723c9c7989121014e180c799936d301900460078f25016a3c7473a80071e420574001802f019600640098f2905960b3c0028f271e5a3cc410d84a300ee004439592d11e3d004e0078f25000602d478e802f00263c9c10e986e8027004c796800f1e4a02d478e8e75000e3c840ae802f0196006410d80111e3e61c493c4013805e03ac79a800f1e4a02d478e8e75000e3c840ae8003016602bc065987100de1cacc3a94f28023061cbfa828e801f3cac00182d91e5a0b347949179000602d478e8e75000e3c840ae802f0196003c79192650e56474c3aa82d91e5a02cc05780bd06ce0e041bb814104b239ec29d86033029003e00182cd04ee3ca2003c003005e039c79482cf1e5a0b2c79382d11e720b3479280b3016a3c7473a80051e62001c39598450a76150c4268f36800f)))) (q (q (ReplayFast.packedGroup 6 0x3f96210962923813f7e7ef81c10376071c81b4fdf9fbe06e40e18fea9fbf3f947ef51d9aaf23bba8e5c3d72681471693d81b6a2834a4c7214ded8a6246c41cb4b4fa2822d3c2ca8dec9d1f13e426147e19e461f849aa4b23810e3a3a57fc0d7299a4dba57ecafd15fe2c8a6cfcd9f0b2e2cf27decfbd0005470e7368e730c5639828e0c03f01aa057c03751b380fe0b2c8fd51ad81d614ba32cc8430cb12c9e03f807b1ef1117e3298b272dc6117a8d3c3a327c53a661da8e98a33b1ae435d8620a3030aac75a51798de21bccbe34ae795ce14e41ed83d715f22c841e98b3503262d6c08592270f4e45e41f28b80a2f34814895890702f6162c5c0859b22e71b2c37f4ae787b645e41eb8af916420f4c59a819316b62b9c58683e1065615d429b8a3128921ed43df890702f645c62c7858b09ee3ad2573c3db15ce00d422297ae95cf0f6c5bd83db22f215c45a28b2107ae2be40c98b5b07a62e04365917116f201d4bbe8b712a4a5edc57351718bba0cac59a8b8107ca198c2b686fd03cb219c3df81e51f69457e130827e90531bc437988288d271a4c2054829862e1a841ed86f10de6090441490d0a26f0f843de9136a25f35d46874df189e614ba60fd479081530362c98b4c97772c4c0878a68966f090418b95b50d4220a6b7189d926f220a2593cb270bf12cae0a58108964f4e9c125860095fb2bfc57e4b0f846208fc01c4aff961e2bfc59b4b15a33e1854134833e95ff0fbc57f4ae78c722df23c4cb470c762dca3b9c40b0fa21f4c3d488532749065e1ef93b48327157c1e983db0ac60f5c3c486df0ee645c40c981970b2a1e1cbd58b14832f2cac0c9d17107a60f5c1ed85630f121b7c3b981970326357a0cbd17107a60f5c1ed85630f121b7c3b98c15029a30120c9c19315ce2c620c9d63f2fc62c9c0c992271f5a1e9c0c797228327065c0c997a08f07303460f4773a2e61dcc6318b671afe33549738565156d1dcea9995410a7616543b9878316412b9e0a68b048f1345c43c491808ee72c8457c877316191e26573878916570f4c1ed8df095cf1e2436083d307b60f5c5958cf71776309a3c4c78907b60f5c575478987b62b9c2ca878895cf2b9c2c5859b1fba0f6c593d7ab1a212b9e0bd912f0b36457c573917095df34b43188d2895cf1b041e983db07ae2b9c2ca8597164e2bbc67b8bbb86561594b768a78964f0f4c1eb938717752bbe5938d1095cf2b9c5778b1916562c9e8cb92371f692b9e2c98b270f122b9c7988565143d1e262c987891629457e1ed856322e60f6c0bd856307a60f5c2b2915f2a8654d41f289072f421f048b29227032e54ec5b35199af5634442ca8b14a303158c8bcc3db2a5d45ce5c085951c9945c61ed8b52a2bf34bc2ca8b20851b0a3456651418b26165c5b2513787c25cd2897c58907b64da4a48855ca233518cb0e4b0f87ca0f84587506987ca45ea833d06920ce1a2484650698d1a1a1c83450258d92198cb065003a8063ed23b9c3e1065e1dcc7614ff7a43648dc8be4ff5ae5e14e25b1d72f2f5d2ace16c82d5213928b65168d7b16c6074c5594ff38316484a7eec3e510c52eee60a8c27232e31925d7cbaf17753f3e0bd896c9f6b0f944834f958d725c227a6d42316dd3d0608281549e731aec35c9431245a5d943104f3787de45f2665c6c70d82332a79ad6110da633c2799c0c7018259ec1fd40cf8372033a798c1dd17210e1612283848e8b06e43a24f2f8d965442796c3d52acd3cae0dd8ff69e53137c9574f27838a05fa764c0331d913c9627094e4992f12cc64b45598e1a1562791c4db30d10c0e36d8302802703ac00945f787765ed210cc2190bed3c8606b977a9e3f0334ba74f1d807a5d9a789c6db2e6510860c58420881b1b8c2064e7b8ca239ea712c3d92d05085610a8e248df74b1c37d424d8ca20932783c67509853b2601096909d530484b244e9181ae3ed2740c0211fe51036360840c9cf70f4cb524e778ca652ea73ac33b2a9d370e32794e099a3110c29c4c9789de1ff2640ce912d4d2996532828098f303849bb44af895e4bfa63bc0e1261931a602a9180819f033cbdc4c5f83825d6a625c053088a11aa61dc413083e1bd2175c2eb27212f3606891ed011d2e6624d97e8966304a408c884894ff110c8ec4a2d945a07540ee8b30945b28b453f4b91a42648bc8c14af5a922162253bc6512269299e1f0892694ab1edc1b749c387be51224dec3d5063a07c421d49b9827225061f7832f13c524ce1ed97b2925f1784a4e861f05de227242ec26d11392136426958d18bd213642e884c924f0cbca2448758d960f9491e94b10dfd217642e8874913b13fc33f4889821657aa43ec3a9043921de13493fc90eb15c463b48618daa1784a8095692ac1217e328915290bb2bd442e884d18761b8cb6e863b18d1217662585930ae2317a42ac1d3225248bc909484d8ae631e2425c65307a60c4ca47421387a61c341094843908639a43318e6e9087196c32f8e648cb339b473986591ce12106b988eee907b41dc80d815d1df511f603d805f019a535a0a0c0cd007a01bc39587550fbe01ec02f81c909ce0abc2a191a7002e0504129847c9073437c9644829aeca0af2409c651048256dc95e94ba901f1c3c9de47fd8b9e497235ac6b51e823cfa3fbc0e704091fbeaf293468f9b094417a827a8f97) (q (ReplayFast.packedGroup 6 0x342a062ccb10c6e32ca061c6510e8102e636d858480d7164c6d04069877e10c2033c01d024e5a0202ec0fd029d00ae8ee814e80531c6c74140278d721bb200ec881130a00ac01383d5017200a438781f50dea007402e812b238a0d9202ec01d0056009c01481f527a605d491a88fc803b00ac1da90d502ea0ea448f832927a61b1c4c7802707aa00a438786f503ea007402e4029804e4f4c01583d5131e007401483b508520ea4211817521aa247c363832900bb464c08593df036d00a69e9898f00560c7c8578029114218f4447402982ea263c062802b063e46b4106899300ba107401494a080bb4f4c013806900ce0e5448f86c700ba403c8508eef23b20da40ad812b2326435202ec06700d2263c015831f132603148d6820d00d601748098ffb1d56405c16c80d90a0e5d5202ec20d00ce01a41ca891f131e00ac18f8993018a46b41b590a9005314344bc4027804e157c10685612485009e01590af00ba0cc400e8027025e263c0348313005214e410c827e80530174033833100d200ac4c7801d004e42bc09783331d2e10741ca831f018a030c03580290cfe0cfc35e86230dc10cce857833313d10cc6857833110f50cce2b895a286630ccc01583a9124a05d402e89e9066215c448f433182ea0cc4494898521a90cce00e8027215e017409780b9131e00ac1898099114e23bc4688913021e0ccc001405d931e00ac18f806b00d20ed402e8ebb2772371c1c2898f00560ed41e8805d06ca01a403593b91b8e27ba02ec02b076a263c02e973b1f0a5c444f7898f00560c7c1c2ca0f13fe27d202ed0af003a00ac1da80b9131e0c4c04c806700ba229c47788d1139224dc09c8f43066702344d841d1887a116a02ec9250dca213c42c87b30e4a22cc857887b02ea042c01583b507a20e140e8805d066315c445c41d182ea07340b081390ae225ea02ec02b0e1e05d4085805d294e10d42b8853707be21cc4bd921d289204e421e8333066205840b181d111790e16015820d0a6e0e142ca898f00560c7c4658637118527be122802b063e27f44f889ef13fb18b431b89fc93e300ac18f824513e1263e4c2898f005601a413e8281044e0ea4b73499b8f5251524cbc70d13b1263e0158069076a0a020f4c70f07aa47fa0f1c1e9014a078a4c5c4030515257e24e90869287023415448578cc6463a015c98502ea00ac7ff898b10ae05d41de83a3123e05d44cb895f13365c94331898e805705d485795a321aa220492b810f117205d44cb802b003a00a4b3e81751286257c2cd8fdd1335496e3299134a4af05d47ff898b1102265c36186e510a21ea486a922712853ffe7ff898511024f4a907c23d03ad3ffe0ba8985133601a403586230cae05d44af9725225a3ffc48f51f187c25b3c891517787b60afa857c1750af2483a4f7c63113dd27fe31589fe9243194ca5f4891814a01c243dc8910b2e21ea459c8b30b2e24827fcc1bf03c1215e42b89858ac215c44f448958e16258a42bc85712be01a4033817527a645dc228889523e226149388125215e568c0e987a11fd23fe448f836b273d26164af90d5112a215c9e98175246a083492b94ab1ff2261448f5257a3e20484921c595215d48d68f8810b02ea157c4bd920d128522568bb845110ae4f4c0ba895f0172073444a820503fa490c48f9271130a43527fcc06900ce0e547fc83df02ea01ac034840b0fa6214cb7486e50d86262a44ad17708a2215c2ba8565017222528bbc95f10ae45dc91a81cd27a602e492b82052487019c034839507be05d42af9242a4af257c42b9177246a07340338069072a0f7c9e981750aca490e9d0897aa46b47c491a85750a6e0484106906d03b242ba91ad1f12b4614dc90ec0672fdd45de0ba9177241f15d4acd5177a41e02e410295a3039a05d448f885727a6257c2af897b027245dc4a1520f90ae4f4c0ba891f0d8e1b9442887a900ce47c4085916d21aa14dc0928ef12022568a8f8c06702f23a4cad149858d8e1b9442887a900d20ca41a1933f24892256aa8820290af58e442b48818ae6158c4f4485792be030c05c806900ce10044c2857d0ad6083444088570b06225410281dd0f4221041b58fe8930b030c200895f02ea47c40358069123e266c4c283e92c96483a8f8c06b00d247c40ba891f1336264c1f487050dda1b54907d76d131547c634291f102ea18ac4c551f1818a030c03580690daa52e24b1c6512df1257e4b1857112bd258e4b1820c9daf015cae349258d8a1b1c49243b7863e001a1c0c57b0af215d41c083bf23960f448c582431dae0edc8f8921d241e48be5a786371695483e1df857b0aea0e0412191cb241d48761df83d12316486618f950d242f5d1414041f7877e07da8f8c00723e20c7c14042e985d23e5290ad21519fe143468552158a12143c68b520f876e54ba904c59319fd0ede1e88125076e462c2b292d703da58da76bc3371dad47ee0ed924501ae05928fbc32f065630128f9c13924c547c613780bb018e0bbc1708952a3df040463451ed806a009c8d390392ee947968f28191031a3ee28f2c00303163d9a818d22d057d3d2e6a286391a1937166e28e59282239ba7a3c0850191332e3628cca8f8f194477143f783860fdc1e387c70ece060238acf470e2a3d2c2679030a3c7137c345851688cf164c2cb84669fd734dc6c391971cbd) (ReplayFast.packedGroup 6 0x377c6ac8d0d07fa15d494b481fa34607fa179c13314b20bcc8c1884f251e3f2c8c1884f251e2c4a179ca59018a0bcc0998b47103e2a1c1ef8d0f065e2d1c6e586c70e1a15d42af8a951b6a04e42ac8ca70f6a0dcc128862d1ba60c7c0fc8c410a42073421b827d0de6549412793c5006600dc78397ae994f1ea4a2a81f918812a1e6878b47065e15d42af8a951b6a51243da87a90f7e5154b9a8c4102f6162c2e4961683f30f44bc4406983f201a252cc1332fb10bce09997d91b5229648c18ca705e52966bec9183109e4a3c2ba814c903f16546e042f399e62c4c9e78d02829b33cc589941714d104ce17980c5026605321bec2510cae408a0a6c37d23de05341be8d05103e15648a2481f87aa34248c18851103e04ac29c845123c2503a1becd0f1b9632d46ec86c70bb61b94428881f0f1e0df462094fd0ab22f2a1bec3d502564784357413385e603147d8837d14b2460c42787b310a21b1c2ba85bb0312218c896859b09d646e428e855f1a020cbc1b88f271d3204cc5478a87148a176c29f93ac826707243df816d026630cc2d489069e4f2a2c0b68dac9a0329a46809449065230442c4812b1d690df62ba8d0f06fa0f7c1ea8a9503ea3a646208f2706670cbc09c9449287a1ed408583329f630bcc0628cb506fa0f7c1ea8caf0e1a218c896859b0cae198c8dc8cad0a4a157c2c486f50d3a451c4fa95f7244529661ef837d863e4a120f7c1ef036e15048fe935b24210bce32e8a5906fa05341794ca7a51e213a179c0c50cba29641be83fd19e60bcc68195ff1a0215945348671273d0bce679870b0aea29a4893972510c6213c42d86570b361ecc3eb93c32c2a073417a92110abe1494680813928924efc1b683270b12304453b825103ae27d4b5882f286fb343c6e58d5b194e370489393f710a207340ee87bf152a5cd4090817b03620df41ec8bcb29fa3102653cd0f0aea2a54197943502723c9a52cc65d018a32d46558c83192a3ec46548f312bfe29642b28ca69f634a842a0855f1f614a8664a8c83196a04ac29c8fdd1722166c0e685892e96484294dc287231d4a4609c832f07de4a44a245273996635642ca8dbf226e074c93940c5818a32cc6ef8d0d253642ba947c3ef22564814947917ca53f04e44f1529b865e0fbc2ba855f152636cca24813925231ed49489166a51f166c94751379f6e3f3c89b5297952604ac65983ef0abe36cc0a9892702721edc7d08ead0fa6057c9094bbb8aea2eea062c175018a05343a54da9968e165c6d45295844e4e14bd884b92f5d4a462cd87bf251f5cd4946c17b0b153c9e2af8db4818b5f640ba8189018a001c793874a818b05d406281891b9632ac7938006a50b1c3c0fa8018a3c3089c9c550518e1e516a107c3ef065e1b04b92912727ee2144427885b20a206fc3df87b30fae13acbb7836f247a036c107512f90ce2802793c6cd07de0cbc30186e5286a4144428884f0f7e1eccb9a83c906de03e48f087810ece3c9a3a5cdcb0e96377232ed12f192a44bc32e8cf2a25f44bc1f08d75196946068c095bea50350c414a527f83a61482410c5db0f821f0c4108799106617cc74284cb0c9549e62cb8da6a4eb03a445e52738aea2a4a936c5951869499e2ca8a88a41333fc61892091b353ec66008b931906490c1158fb0a4cb36945a152578bae191a1c0c1250701490e6599129194d48d69938a668a0b074c282521d8b2a36fa904c6c52ddd43ce87985970b2a36728ffc637169d43ce59d8593167143b65898fcb8b2e33fa7c4c307062a03226d2c5971b493e0e8078eef21da43ac7e590e7007e574a744cda70b2e2d12592cb250b2e352a438c0bd03f9080e43882029d0f3e2474384c9098a3e0a743d0f3099e3e1a014c0291d1213142678e869f133e2488084cb21e947be6548593194947a69048d02a3bb15cc81c51c59a96164c6a7519387c20774a4b8926a28b320c5d294fd1821450ea1687c0a1af33446e350d59b4a164c6de406b80d636e2857cda70b2636fa844cc350b2630c281cd5d91b6d3a5e74b8c3e9fff0e7c7a3cbd12af93cceb57957c82eb05d46864f0b8256469a74bc22b17913a0e15b827c93630c744d8401d803a47ba591c01d1645389600e8f4698d300746344b0f803a2c3a22fc01d08bd303e00e8f32966300745984b11803a5cb2507c01d25611d6600e8758849300741244419803a10623a1c01d0e850e9600e83a4851f007414749ff803a4e72424c01d109127f600e96008eb700743ad49f5803a47a2002c01d000927c600e93f093df0074b8f4143803a050a405c01d101527a600e967693bb00749d349c9803a5a324d8c01d2565264e00e9768931f0074bc74309803a0c224c2c01d2de9045600e811492f70074aee4417803a105a4bcc01d2dad24de00e9644924b0074b75491f803a3892489c01d2d5123f600e8c0e822f007408b48ef803a59fa468c01d21ad232e00e966e91870074b3d48bd803a581245cc01d2bf522ce00e941a914f00749fc48a1803a4a7a447c01d252d220600e8f0a90f700749be4873803a2c423a0c01d20711c6e00e91428a33007498a4311803a0c42283c01d2289032600e80c88847007428c4039803a00e21c2c1d3021e42221b4c227240d0cce3df89dd03610cc6a7a8b92863353d464142198bb640ca106c3b506260c620bacd050c6e))) (q (ReplayFast.packedGroup 6 0x9a436e9443254a18948ce84fd141e5f5a185c3af04d21b7495794430afd05d63cf830080d31b8c0348175000e159c18581750c5a18dc71e86e30b2645621a3c45d007105d6034855f084601a436f830b0c761b8ca21826907523c4c78383470e9605d494b9118868f0ea41a34423861618dc31d84231b7a355c185863b0dc61d2c03486370aca2a44798817488471584034c06916661b8c8014069861618dc599863b132a01a413486dd06161b8ca2184230752264495991188847351c211830b0c6e18ec37189910e96355c548885502e915fe19a812310923f2a034c423061618dcb1a863b0dc601a44c88a912dde05d2034c5ef07522ccc211818904d21b7495780690afe455cbd745ef88460c2c31b8b332c6a18ec371857513221d2c6ab8a910bde460a4c8c571166517be42c885b021e074c39287d728e649142058165045a08ac1678ba6884709a436e8b33061618dc37194430bde0ea44c884231e9a2bdcafc8f068847510c3a08423223126462f7830b0c6e2ccc4c883a9061618dc31d86e32886108c0f4874b02ea0c4c3b78bc68bdf2ccc18585ef0c6e18ec4cac5711b6117be599830b0c6e351c2f789918ae23d322f7cb3306161b8c3a085ef0ae244622f7cb33061618dc31d86e30ae21d2c4ca89911aae2a440ba801b9722073c894885b0fae213c89588510f521b148ca921f232e0f9491e85ef0222043411485a50dfa016c299801a9a8f15d459945efa43e17bc7534b33861618b431b8b3323c238f20f3c1e71a792d9627f82e501912cce3718b330b0a0c2c31b863b166636f437182691b621d2c1d7876096670c2c31b857916661b74a2182692bf22d9470a8ab50d8a351c1d48f071a5a5bbc6304d478d8a18dc55a863b1afa44a40e9885910b6491439287d708160f7c167929507463184087947302ca08b41158ba696cb165459943a187421c0a599c30b0c6e09a42bc8d4716660ea49588b650ec22d6295ec8c3256b11949d452b187521b7413491ff0cae44b41ef8feb90ee029c0154b339a8e0c2c31b85791fd62d945178b331e622c7a7f5c30b0c6e460c427912b23fe195c7f58d7d1e5e35c28ffc2690dba510c9a88621166212c429c4feba25a39e41f28d2d0b3a34826a3c30b23fe0c2c31b94430e8238b463e8d47237e48326d6d58b18c12cf62c98de486170c2c2af8b3d25621b8c7f58dad16dd4ac695a8b3d1c3a4ac455e86dd0d8a3fac5b7944304d20ea469b96ef256631aa95acb3d25622af46c38feb16de387472f88551a6d47b608d8038a2af451c96e8622967b18c459e8feb22ae2daa034c3f9061a01a28abc6e31b5b165c8ab4b3d8c7a0c2c59e85711b592cf636291ed0dba18f47f5830b0dc6510c13483a9256215c459e817515165bbc61b92b3a60a3c1a958c57506154abe19e9672a543487c9eb923ca00715c40034feb9fd61b8c9508006927705ec49d4feb8616510c95792b10e8231ac70e9129109e44ac6c38e5f1a6e3fac7e79002a5630c2ca2191ed255f0f541d4870f03ea10d421d83f9063a4a8e94580c888470f540fa83a90e1e10d41fc8423087547b631e86e325421d2c8f68d50a54315c41854423863a108c95080c8a43b0f9490e52a1890646e438d9350a51716cc2c491b9098252928f6d21d07ca3412185c30b1e4e15841858e0f169638d43188e310e82316c7939443225221443d48d27244e46fe085903484d709acb7451a7830a04223a0c6dd1d4a0f6419a9443234e47b41d1977504d21d041cd8f13029d40d673a853908ca11747d8cec900710c2e18584858b2637da185cb4b1e161b8c8df830b075218f4371826925420d1c0ba874b252e30da1a3c2690dba510c7d88485068e1aec2f480a7206a5d7c279928b04fe27c425b52a1861609a41d492a11c42315468f9297a52e1db2950d2a12c111d8636e8760a54309a436e83a9254234ec3b0c59d1cf2218c32b83df0ec14a86362826907521b9442887a9243e4a5e113827e86170c2c8f0c6e3237f164c8ab505182625e2a622c59315350c2e31e9051075e4a5c622830b22ab164c6b0430b8dc60c2c1f2859322a9414631e9051252e4a541ef91bf23c20c2c91152978dc605d43a58d511e622a2a94ac269072a1b74b238625090a053a828c2690dba41449528269233a195c31e86e30af205d43a58d5124e70f94896522383ba102c3e9885322521584710430b861607748f0521da306216c3eb912d23fb1a24204430ba25a460c344830aa3c32b04aff912d154e195c1a351bf9b1646fca548346a37f362caff8d6ca28b09a436e8335072e414691f97d69e0f0cd40088f0701fa0e6a7e5d6e9268e4d8a7d8c2692b65048e12181229e4f36dc31e8e349e0f22e47c24b419b46165c5a04e97aaae36ea680c09708d5329e1df905095af2b5c2cb8bbc950f05648df40c5818a0bcc6598a59150e2d1490e8d0d065e377c1f786cd1b9215d42ac855f15262f246d98139194e30fca1d94ec994f34345a285591792203cba48dd7050e5dbc3e1879910664a541534a8785e642bc52c80c50e1a0bcc6598d0d1bbe0fbc6e48e99187e375c53b8bc929da0a1c9964a5985e642bc1798ddf14b22d149398d0c94b303141798ddf1b9232cc52c8c3f0e1635642ba8a9314ee157c74b91f31b6507be19c81ee94b30bcc6ef8d0d14b249cc5a24a5985e6) (q (ReplayFast.packedGroup 6 0x4a3474a4aa3816a2ab43168aa2955b2ab405a862d0f0e164c68a4aad83f602d431685931ac52a8e2c98e029497164c6f14a258b2e37aa4a6c595181921562bc80b50c5a18ec6e980b50c7618b46dc8d070c7618b405a81fb0f0e354a0fdc069016a510c42a894d07f20ea418f8761275e07ec064851d0d461d5c4ff4761863e510c379876b278a13cc3b0494d80d21f1ea2183a9063e21643e3843109e603a406482ef050121564a683f910aa02d434184ff13ff13e42c4494d929a01a41d4831f2a1a10c43e383d5251125360348ad90af2156a439c3d52a31215603483a9129a0fe418f86a310aa510c1cc870d278a1bcc21d88730dc627fc140838d071e15742c249ff929a01a418f86a30e1a4f1437983a90876510c1cc81ed0ab526566e586351ca926462c584f72f0925361d4894c930306d48ef9758929b01a418f88598e1a0a2c35048558e1a510c42384ef0d420324379927490a714a492e80eb086120ae29c973f0b151f1e386876b08651e2633a848b0c3d0c4638686570cea19dc896831101920f7c79647738e1a510c188978d019109b636e826c87330fe43a0426d872e0e6413694768ed71bccb5a47639662051a3a0c51b0a460322353c6f32d8118961c5855c8acf064c162455b969618ec879430b825a47b20b2c6230c4213ecb7e41618a4a147406441498aaa371a05ac069061601a405a81610ed605943a085ef0292156c31284231e620c122adca450c76292a0b2c16502c2159c05a86dd04d21a9c8ce86230ab62bd2353c069016a195c73c859b0d4d05960b287418abe02d20b2c069016a05240b083410dba09a434294430e82408c8ce86230bd205948c1885b0fae15541cf83df10c644b4205840909d606fc17a80db05a21d8c8bd81d30f1218ec59d898112fa1dca3c4c2f50bd21a14a2189d3139e2d7c3b9d1ab16620a6429c915d04f91d8e3b9876315111dce8c1885b0fae102c2de88628ab7166c2ad894c8ec718ec557416582c2152403480b5029205940ee82690e82188c8ce86dd0aaa0e7c1ef9125044e50dc13e474180d219dc05a82690e821d8c1ff85512f151d8e134854f1b8d1d0605a80690d4f19d41348f130aff130c2c443af80b209f20b0c5610169052613483af2b760524185919d0cee0ffa05ac069061615fc0b0876b016a1896b018c28816b01a418581610afe1dac21187630d8202d438586250d4e147435182f50baa073492246258cae44b41f28305982218ec60b416180d20c2c2bf81610ace02d413487410ec60c143b986570c4a1a9a3b9c6dd225a0f7c2c4858b228e2f44b89476384d2166c73c86570c4613ec3534305860a188c3a5d1470b110c16034870b288619d433b87c682c315fc034830b016a09a43a0874b060a058432b86230d4e13ec312c51d10e248420b0d12d07ca0f7c8c188590e4a1b043128161163618ec589462594de18ec534430582ca1e24312810f03a61dcc1ef86c522520c140b0474b8afe01a4134874b0cea188c8a387628e9701a418580b50afe1c2ca2186a70cae19dc3a58e790b361f1e4ff87618a4a03223a5c57f0c4a44a4428882f0f5201a42bf86a70cae1d2c31d8dd91a1e578490f8287044e5edc5e5474ba252214441787a90d4e195c1348e5b1a76483490f810b044e14e4bdb937b17e25ba414392568d4f09a436e919d0d4e188a3a0c069061615d405a463f862e1f1a2bfc069061615c405a430b875204c618f97d6816b1b8c05a8585016a04c413483af0616108c2bf87610bdf30d431d8c5a8aff30cc31d8c548847310431d8c6e816b04c405a857f0ed6309c13485ef184902d6098857f016a108c3b58aea88471d0462d863f23fd02d6098857f084620ac05a876b0b2a2bb205ad1ff0e96195c05a482b905615fe098857f0ed631922bfc1310afe2bec3b5c3a3228904c613481310ed6159c42985ef1ada18ec6a648539aee18ec6a7476b82621dac42a8d6d1ad635bc8c1859510a22ca4417885290ab1dac098882b1aee35ec8c18851105e357c429d1ff0cae39e4ba1961a905709a42f7476b9ad204c621186e3026216122f7d183109e201489586c12bfe3cbc2ce83df0bdd1896710863b1b69152671c863b1b810596560863b152904c621180690a92460c42d87d702620f7c89684090cae0bd49a884b30d4504c68c188590e4a1b04134874b026205945aa8aa502c3043cb7681d302c20c9c8284165944a2e442ca8b168263460c42c8725109e201489586c1092e01a430186850c4a0594098863f8cae18fa098c6c1100a09a49a8919d08da5e2c0988bd112da153231fd18310a220bc8968e7907ca166c695876b2c35059631f8aaf16be20ac0e9810f0e6a51cc0b291fb269d1d2e13495f9288647fc95e86572f1639e45e8896c8c4b09a4797859d0bdf195c9a8919d08da5e2c098854c8a93108c2a483df0bde2ecc3b9840b0fa6214c8948aad021e2d722f7c3df00d217bc3128e191c8e44a48ff88510cae19d4417961b0b721daa312d4430c4a2ab40ee91bf0ee51896894885b0fae45ec2c98aa28bdf38e49118ac08a93108c2bf8bb30a9238642ca8b5c8a9309a43629129248a214442782f50f52201413e822706861acc193978b02622f444b685488aff57e4a2192bd0dba510c35e8b312069159e6ad863b1b15108e0348423075e0c3c1ff4423875e) (ReplayFast.packedGroup 6 0x218e1f497251a9a218a0f7c3bb2b9e0f6408f81ef08492fc66c58e5b17e234ec6abc2872fa1351e6a38ce09a9b19a4893885b0fae5c9427593c32c2a06fc0c14d3d80361b8c179863d1b8a33745f68d371a17449c8b4813c91cf036caf647858c76055c301801b2306214442787a90f7e1ecc69e88e7175e44b44318d470f0a342c1824785a322569c1949487292650d43c281c9229a5a9a6a3cc8b1936301c5468b9a91cf0efc4734d3d8c7a18ec00d86e31b8a33745f6813d1a6d342e1078c2891cf510c473831f0ed61a9c4c7c98f086131c642486209847309c2c98c228833510c29b81190831312669e86351a1530f62f09443028a17e25e3c6350c622f1a58bc0bd06491f1e4148e768bf7354c3188d568917353431e8d7083cf1784a4e84432ac1051623087c68037006c0a281e70916118c1c18561162e17ec318857112f331742c98c488bf7006c2458463070605140f38c4d0ae216362c98c608917079c0a2801b0dc6163420686dd04d25594245959d293a195c23084871a8e357cbaf930f10ee17ec31e8c411822487461045fb983631f49398c2c8b1b09142fd440d881a18c4ac4440d987a18d46384383848a0e0a0f3c1450036079c4bc858d08c62c5c2b8840d0dca213c89586311ade35ec2c9900115dd35ee6fe8e031bd61674ab54d6f9bc6164c2b88e10972b2e542c985970ae22d825cacb4d0b2a15c46f5458d92f2079c31e863100362e5423484612b3a374c6d0918310a2213c3df882f225635bc6e98dcd110a55ac2cd967d1a0e5b8c2c68bc2972b25e40f3863d0c6235ec2068b949af7006c4bc81e70c7a106c9f68539044e0c9c085956d28e61b146da4d47a8861b742f082692aca4d8c20d949d26ce00d424380c90a720b9493797d692f3079c31e8631028a006ca21848b0ac2374c6a3846908c2368446189791adf165c59f4d478d822e5629c810b232a341a0f3c145172a35bc0f396351a8e382c2c985711c95351e3728d471c0a164c2b88e429a8f2144427912b105e533cba1951683cf2e5400d846303cd2e560a28d7b1b4a351c0a28e631cd6006c6ff918310a2165c5bb87bf08c211a4a218ec913ba091c69e9781172a2fcc6dec17b079d36960a281e71af718d46ea8ddd0cc6460c73c88510b3620bc2c484b9299d35be2b081450036510c6b786350d8635ec2348461118636944bc8b429af7051429c810b232a342a6b7cd47028a006ca2181e708d211846ff88c30b2e2ddc4bcd4750bca25e20f3c1451a8e39ac36081e70a7135a62cb8dfe9abf15d4aa84d47828a006c2f0848b162e58d49b1841b08c2089caa4458d850e0f3c2c68648962f559436e8269293a13f4baf9443293e4a9458b4d2b8e1e44ca689c3df043930c61229774984b0ea4606c31303d12f0632991528bf717ec37997749723164c6ff448b8dbe510c2f082692aca5274789848b2cca091c5c8867e848f091c11a803897230b94b954b5faa0254fc1238038962f178436e949d0c42120c58b4383a88617f41c185e30bca0c2a5aec0bb018e14b258bc6dd2ebe00acbc5492f9d1624ba20dc5e1288656e4234846113d11046208841a8f8f178423489e88e874d9c6f841db90e217520a2c1450ae2076a190c3d92781076e371801b2dba0514385864f0e861aa434f81db06421f1c576c4ff040617523e3c70b0c9e494c327919b2f991d0e00d81450c9e466ca5296ac882f0f749e043999862165c57441db8e16510c1d4831f170a1f1c4ec82f116221d8421d41458036193ca2181db082e118caca81db0036193c23191392886105c1cc814515da14e21ccc1db00365c5c35b84632b6a193ca2184172e1e00d43a1856107322d741cd8277162d2d761388b178d46614425b439983b6006ca2187430c9e105c01a84632e2e1adcada96950ac20e64a528b16966748b413e4b29a6f24ddc07196c2962f46242c44afb89fa12da2fdd53f28860e8c19a82450bf60d842f1830a95e728ac0e981d91561076e00d86e32dba43cc0ed801b0dc65b744a6c635129a1d22576c0fd025e01545124aad8b7254842c44aa3a9960b0a512d4430c0217ec4cbc46913b9265676c94432e360f8c588821283f70c7c4cb41db80363e8cadb80590bc2193ca21919b13d102d65798597189101a62cb8d628037076c2b8806903b628942a080b503f6006c5128f0b132a20445518635186e2f045468d0495472fac6338d33151b460c42d87d710a21efc1f2876d2d9648f2512c01b03b602d42b889890c6a367a4c4cb6b0b2e37ca00dc1db03f602d45128f0b0aea2a8c2b8862d118e18ec6e989891aa636bc5468c390036341a551c55f03b5289631d862d03b602d42b88855967e165c6d048119b0618d46a8478d8c7643c2337c5931be5076e0fd80690d0a19bc408863510aa38e46bb8db7144a3c2c62d8aa3155e1584707912910a2216c3df87d71a4e0f943b68b91247a44b498381db0cc61e32551c66f10aa204431a85791b6d215633788552a4d28963378b4a90ab2154337878713ab164c68948558cde07ec8aa48118cde02d4699866f016a395405a81fb1b0638c47988abb07ca57fc2b28e1a8e9328945b0466f90aa18b40fd80b500d22a8c6948d791c822ac436083e513aa231c3428b911fba44b437281cf03b6166c275885110b61efc3eb923d05a21d248d588110cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0493282fb1ae236a2497c30500361b8c0628963125d2346a2188d12b7124be4978305003628bc2af857515be1b8c0628b1f148b29146208c3325223042497c30500361b8c20b8a2f15be0f5449785850036108a497c6e3018a42242b286db0d8e552c08585392b9224bcb578af50ab92b7e5178305003647bc60081f5172632bc1ea8cb50d822bdc6414423877e108a517c30500361b8c0628963060a0e646d483050ec224a436386e52a96213c9478bba8ec30c141964417891656dc122830509161b8cb6e8761082e43ca3b0c48b0ec21b8c24596dd12530c1487946f780360bca245c01b060a0bce37182f2866719d4351432d80365f62182c48b00ea122c19683050c7a18ec00d8cdd0666361c893884f0f6615d455e855f1c3a299c69b433380363374b1983d306261bdc1068c6b12522dbc0fa928507be157c70e83331a6d0db6128836c8917006c517863d060a18ec56f8b2d0dc60cb42ba83c52c662d642af848b16da21345858b8a96db1b9442787b306524644113827f04a20dcc1b78139005d2d665ce8c9f181232445468cee965b1784a2182450706540423484610de6232c47782258616098c11291311ade0a4a585cc2d1aae306a245c48b1a422f746ab8e2695bf395c66e8bed1a6e355c6c34a2f8c7a0c1431d8adf12c60c141968a2f0c7618f456f801b165a2c2a5abd4472b4d2cb658f884d1716306c6858c7c963f07d41ea8fdb2322042c11381b72b724d4c05d80e31637100c9424b0b8c7a0c141968a2f07aa07d400d963319d22e746048c9115ef4654372810b10a206c43df8dbc945f2c6c4b183050c7a0cb400d857516162bdc2af8b2d16b228bc58f816d16fd2cb6363859712522a7a585ccbf0b2e2c2a57bcc4d0b2e2bda58dc63d060a18ec56fcd3d1cbd1bde2ba8abc865b0cb403a86f6953723441c14425848a10924b1d44307063aec8d0878988c20cdc18546f7860a18f400d96330dee2f946698e431a5a392c14386e522d25dba37bc01b0a92006cb1986e50b26213c68b928f1c1515262c98cbe890b0914375442387aa159409080b183da02c2196c3050c7a18ec2428f26860b0cb403a832d060a1c2c328863b003615245d783170d42195c4b18575225a338421185411b4a35ea2a4c6512e360f8c33a85250ee50c161968075065a0c1411e832d060a0c5c5998fa8835b1bdc0d6431bad0a3bdc25190fa860b0cb418d8317003618ec3718baf07fa0c1466586e510a21ea43c482270a92554454d8657225a3384a74842295371a8cba9862304e6439c2518eee8a931e2400d8baf062e19442a4912d0cae45e4351821505860394a6547898036332c372885b0fae21443df8baf0ca21e2432b912d1b16338469d854907b652fa3c4c3170ca245e435182bf058e039491692ff0c45152600d8d8b0a922dcc88d8ce0860b18ec196831b062e1b8c00d8baf0aca0f143c286c70dca213c3d9828104a2569c1b7832f06090c6e19687890e1a29dc196971b0cee0f8c18d83d30ca208c411f8297296e0b0a3c4d71b0cea0f8c73d80e50a510cb619695b70f122a6c12284178c9e1b8cb6e841695371e241968761ab6e193c3858fa30abe353433b870b0ec21bd23c4c6e3065a5b74327919b15363e8c2f087888ab716542ad4aada3222baa54dcaad0cea2a6c2c484f109f6370a54dd491294a370a3c4c6db0f1255bc537c58f26ca1af22adc59719710cb600d863b0ab62a6c537832d025614e456f8bf107b204ac36386e510b61f5cb9286572c2a4f0c17a81cd2c5e1a8a196c55b0c762a6c1968575003629bc36386e510b61f5c42787b315be2fc400d86e3078a18ec30183e92c2a083c17a828104a2569c60b4adf8d8e1b9442887bf160e362a537cb9b19b6338436086e510a2216c3df87d71a8e04ac1ec8c9b19c22ebc645840b2aba3a52196ca9b0ab618ec301801b175e0cb43c286c717e21b9442887bf160e29bc56f4b07976e361409e8cf88f0b326c6668ce114be3cc4645432d8f0a18ec00d8baf0dc6510c2b2832d17e22c1cb928657084a573c6af82430e665f0a583cbb71b0a35dc6b68cf9244248dc09e432d80362ebc5cd8cdb199a33846628c8b2b9e48841438327065a219a3c2c01b07fa18ec5d786e30c06351c3638bf10dca213c8958adf24421e141e285850db64a048598b0714df4e7c10781dd14dd2c1e5db8d85050e33e256fcd77041e349a54dc55b0e0215d431d8b0715362b7c5b68b2d1aae2c6a54dcb570b2e2a6ca0b8dfa96af165c6b047018c762d2a2f7c58b0b1e16cc8c0455b8ab6006c18f81f9076a485a2adc63b0e021b1c37288510f7e156c5c4884d084604f460b455b8e02156c2f78af1863e1b1c372884f0f664a141ef95a704a227448c845ef8c762bc4b0485ee95e3156c38086c707aa18ecaa5810b0a7257240bd8af12bb638ca578c6c70dca21443df89d5079e2f824eac9d51a4d1c062ad863b00362e6c18f8af1250a0f7c38086c119c11c066038cdb0dca21443df870119152bc600d863b145333342c98cba8ab718ec583855b15e20c7c363855f0dca213c3d99191044e0ca42ba8da516ae28a409c83731b6b094413e4da58d8e24a42cb8a9a9af72dcc58d83ef22592c1e31d801b160e165c65d4d7187d25854a588a00811705ec04597589adf031cad04d4d8d4209c434f97530c45) (q (ReplayFast.packedGroup 6 0x44ac3d98783065a2c1c2f7876e8f07510c1ec812b0732051c29c86a308ca117413b88ca8ee715e405a45fb88ce04cc05a94430bf61d841969183109e4a3c4ea476f97d634cc09e8e4e865b006c316832d081e164c5f1432da30621443df87a9065a53f409e8c188bf7006c05a94430bf61d842c9840f180632143b78cba8ec30ed41cc455b8c6a006c2ad862d17ee399c6c88d571a811d2600d87850bf618b464e8787191917ee00d85fa8def006c5d7862d1741119e23386c18ae202d2337ce5529fa31d231ac01b19c218b4673446788ce2d4a2fdcccf0c5a3332233c0b50036119c23183832b6a089c55681f688cf04cc233801b169654a40fb862d2a561d22233c133080a2d2c233862d1bd616545a645ef87d24d7c33186072b4e21322adcbf119c1146e18f828305020ad417782ed10b1122e9b293a306bd04ce05a857102650c461ec812b091504ce09980b5062204aca2183d9091714e4232845d11963b2445c439982560f64938835f06db119422e88ee862302d4b8786030d0a006c188836d2a4e0e64206856119961b9442887a90f7e20bc1968287270a12e42c7817b27260f343c18c2286db02d400d836d0af2122c611820f0f0e3012245d183109e44ac42887bf0d82006c2458b8f0dfe3f3c483448b8eda460c42887bf04562a34583878486db27541b6848b184654ac60a448ba306213c3d986c1065253f45a48bab11ba218c5d1436d9912164c6424311826602d4b87801b28860c7c09b856119961b9442887a9105e0c44a938399081a0cb414395e10cae0db2206cbdb0b262fa21cccd310b26346a188c01b016a04cc2b09443026e0c7c188836d8d46146ca2180c90b72099c18243338c9e4eaa033c127048608cc033432d909a08ac8c8921f191d0c1657a8622824f0f649a18365024e23ba033c3d900ce23bc1af41f98ee619d49e24137817602f40f884030eb504ce05a857116a604cc05a9529003607dc2bc952b03f2289c1f486c10ac21b9409b972516aa213c259865702721ecc1b6862283f354ac2cb9417153107de2ad8304826704cc05a801b07a2585c1da81f903ee15c440f41f7863e1c34a2181f70502099c3a08333019104ce05a970f016a04cc2b88aea860b2c0c2c98b04826704cc05a801b060a0cb42b88b4a865b02d42b894fd081e164c56e43059606164c2b88b04826702d42cb840f026615c4a7e8b4a8267165c2ca80b5003615c465c41158e821a8a05ac305022a02d43718007026605361229443153504ce08a8399060a045405a86e3000e0914a218a9b0c7a045431a892e822b045419680b500361b8ca2185ef02650456a218305016a1034196848b048a5bcc35d91a1022a17ec5a08b251b5205346ab8ad68bf7006c19697d889170cb418288550c5a367a196c305016a1034a21832d091617be3278245123e5bcc35d95cc891702d4182840d065a18d431d801b19b237cc2c9878d1d32122a206c01b07bb3ea411e8317224209f2196c6350c7602d4182801b28862624327919b034623bc8d0832d0b2e2c245ba8ae1165e355c58e432d9bfa258c65e40b5860a006c37180b5065a03143b086c7081a194c12083dd07b61b94428885b0f7e1f5c40894bf0bde454c2fd440d860a0cb420680b50ec21b1c00d86e3018a0f742f788d10c622f1c6ea866f0abe1bdc6d848d1860a02d4196801b0dc603141ee85ef081a1d843638dcd178619bc2af8daf0def44a4aa5885102161efc9ed817b079e2042337d443233654fc0d18fb08bdf01ac31890d487bb0cb405a8399860a234493285970c623682196c305065a02d461c862d186e1b8cb6e832d016a0e62196c32d0dc65b741ee432d860a0cb455183dd816a1bda196c0b50cde2534327832d065228943858ad71682177437a8a450b2e15d42f78b1307ba05ec5c286572065291605a8b390aea2a142af9208944b02d4879432d816a0cb24a6c66f0c5a02d46cf466f816a0c1442a40b5860a1b8c31d86350cde103463396dd0c6a02d2337c6350c7a18ec182866f1ca2253452286530482466c7648a24948b18f431a830517e6398c00d8ce3148a36346ab8c48948b18f431a83050036338c7318bf3172238f436381f507aa2bdc624494d8c7a18d4337892f860a35a45bb466f860a24bc4a685410c6a18ec37196dd0cdd253649786e32dba24bc4a686350c760c1400d8cd9091618d431d801b15e233624a6c92f0dc65b744a6496397a6358c6ab8d14929b18d431d83050cdf19bc3c6492f929a2914385892f12c529161828a451547194418b882921a2090459482c6948b18d431d8b6b0b2a1e324a6c30512c62534522870b0c9e46441138f5907ba1bd2522c63500362c242cb8cbc929b0c144a64963860a18ec31a8988925f194459b492995460afa468cb3f0c622d0a408cc490c62341a3b0c01b195a18c4658448b8c6a18ec1828beb1c9e34cc6ab8810860b0c1403a848a882f03841614305860a006c37180c50ec2105c12288d0882f105c182801b0dc624bc4b189290aea291432e83c50d8e46445ab8227145f094413f49638abe24a220bc929060a24bc371801b082e2e4c6588c9505f6157c921885b0fae19742044929860a24bc00d91e9211247bc36386e523222144427885b0f7e4a3c3eb8d5b23e22f2a3b0c92f060a006c20b89290abe5d343b08ad7164a) (ReplayFast.packedGroup 6 0x2a8e88391010c8642e254ec3810b091cf62b9873c9537150c87f473d87021c241dc83d115361cf48f3843295370ee41d683d1151b122c4ea858a889f1aec22745e78d76179c2f48a4586160d7a51ccdcf1bb928ae09c8cd4908f211c2ea4a2989fe16e2513c5091c112896293910693ab16e44d2c0c70805268e253906c932303a42964989aaaa39122a3cef7095243d2124c2490a8d220e4418dd892f31b541de86ec91fb277447e496388d24ea24a6c85b088a163a497d3ef109227a248fcfb51fe6489a471c3ef21f90b16043808305892346328808701065f2416148cb88be5b7245cc3bb2795218eb66853908d2232a1f3c075154504ee1f3813b06e10e969368ae8846f08dc1d2485bad1e162a42cc1d5176921562f0953890a3277c2ca88cc909f2ac42868a9c822f49c4be58461022d20a6094811913b916be21e85ae902748a49df48118ce621ea170c2e104dd1e363a086a88f0f193c89c41a38ca609040d180b28ec3466c248406994562bcc034424988c211a429b82488d8b5f2c3b041ef9d4a07ba312c6b90c49037e06f91e2815b1b1479a40ab815a02aa3a7c0d50e9d0e061e8838087335f2c1cc4785806a3b221c4c3891e811e0e07d8a388f03017c9f947739052204a3b7c6d32ec516a60e285a88b5f12842d742499d720922055c0ab298d1d8e06d983280130714004412785b63a8a08bc117024d121665b859319850e061da848507011d260e994688def0b1c1628307052d1b96bc284c30d8f4e8c4c846c18dde5e9233bc325050519be23088ee84f75aec13d463faf96075e938836d03ad186e1ec96688bf7510c4fe45ef866a1b741d182690736052c9f788b88bbf1ccc4fe454b8486015c1b24549861622e41b245338e2257521a3c1390a965122188c7110de90ad61208313050507e60fa8a5301fe5d62099c267113a556205ad20f24e251ac19b8465068d02a605a857103f204cc318801b015208266678593197902a610480b508c656e411382d9056a17840fc801b046a14e40858119067e1af435f80a928e6164c60142d98bf6082605a8571026607e431b801b145107e605a85790d8207e409986310c6e0b641888209188a2aba104c6c70dca213c29985931bc237d462389a513460822299c6c70dca213c62d89cf13a638cc7078209865246447ed804b021a0822188c56101690b6605a944306221b04099863703f22d2a12bc65b1e5d02c61ea83bf016108263d9813928920dcc10482d904ae1e0438b85df0a661c620fcc0b50d8215242fd81f90af2158423195b9044e178400d91910a72046411a833f0d7a02a42c98a471886304c0b68c508a9302d409986310d8217ec231863f12f104ce05a85790265103e37786f1057d04ce099801b0d82152405a8561081e04cc36086771b5a17bc30d801b0d8e19dc37183c52322089c19486e510b61f5c42787b3026604e41b982510cde164c6b2827b03ba4dc2337c6c70dca213c3d986c1026635f45338d2c881f04cc36086771b5a17bc207861b956a164c54f440f8d8e1b9442787b32322089c7ed810b081e14e22f7cb3d1c29103e19486c70cde04cc09c837304a217bc2c98df729fa521420745ef8cde1b042f78133016a510c30d80a908ca117425895bd1f6119dea2180b5062217ba337c6c10266006c33785498a92334a337c5ef016a118c93881330d8236b431fc5031fb50ace15993dc8bf702d41c1c46307050ad636081f995d60ad431880b50bf607e230dce350c5a38f22fdcb9508c6006cadc933303ed17be05a8571056910361e98313194d0ad60998b4e84632b0452f83e914f507e69178133803604cc0fc83dd03f204cc32880b500361b8c18b823107c6526c351866f0af20f144718280846304cc2ac8133062e07e432882990d0a02d400d86e3288617bc1ed840d0cde08c40a3857902320f14587845d05020ad43cd82c90ede433c8728aff1ddd17be05a8133062e07e4328801b0dc6510c55185ef0bf608fc118861b032619dc0a391630dc2040230dc133003602d432881f9062e17bc2fd82310a465d9449445fb8cde09f489082ef057a09bc0118ebc8bdf04cc05a81f91546148c18b865100361b8ca2186a70cde17bc11f8677028e458c08085610dc107e609983170ca207e4a4d86f7026602d40fc949b062e1a8c2fd86750ca2088c1f1863f00361b8ca218635047e08c42bc83c50c360254064461ba88615e42b083fd0c06532c33b82012ba20a040a9861b0c2618640808e93005e3e0a33bc579025e00e422e853883f304cc32880b50a461d240fc86768e930f5c3a44677816a04cc31f86e3062e194400d94430cee0f6c2b087630c6a332c1138231028e042c08c833f0dca1af442780a90b2651ccbd68c03251e314233bc01b026602d429186e328861dcca65878322f219dc3a047838a460c5c32885fb125248b48404773862e15e41e282828edf2ebc316855a8e93194418b86f7847a18d2337c27d22420afa31ad03104f917ee18b8651058e0b0c11896de8bdf008c11897188ab72e8467d44678bba40ca099c0b508ce1034099432da8860cb2206c64f28865c5c23181a3834656544ee432d848a247a099c0b50ae2119c099832d0c6a02d4a21855b0ec2549c206862d0cdd0cb605a857108ce04cc05a85fb0dee1dcc3a49183225a214442786570f7e))) (q (ReplayFast.packedGroup 6 0x472c10681b726ce4d4a212d27104910836b26942b0b11047e124820d168215e476d85f7066e047c2129271271215943d5869727ce0a040bc82ef04de19d449b4b4187021c44124820d0bee1094aea4b3f85ca0c92106c249041a2cfc1248381025649c4a4593532da52cfe59f865704920e641c082490152595c1fe80b90b0a5b740958f330aba166c51c8ac9148229c455f8acf050e46da59fc24907320e041248527029a0c6c52c4b3d849202240338b39888a49c223cc4791a49295636686fd14aa21a223cc47907de597467a40138c46004c14046ebaf520afa124c2490aea1baa59bc0a90cb239b46c7935f19c92cb676688f28a1b447428646eb84921bac2bd952e8e033accbd746eb84921bac12283810dc615e43808a58964b3a040a8444b8896470a0eac1d503a635fa58fcab703b22a02124c2490ae22af62bb878890af39b471f859d1c451b9e44190ee86bb0d7458f454999da04e4715448b9c12379c6608bd91c1a359c17d97a28913165c5184365acae1964877435d8c7a18ec55e424984920d941af85390466090c19c8b388493092408d835d030e4f621aec2490ae6157c1c080a907fa2384b2b884107a10c2e24e906e8493510c1ae91cb27a20cdc18596ff07020ce412484890ac605445118b2d2dfe149a244d3d1066e08f41c0858514b20b842448b2486bb1524054835d06be1ae48c2952e86bb0d741a98233048623bc122838104022cdc51186e70916152a373c03507fa02a42b189fd165221045208a71159e2afc5648ac3050e1b9a1aec35d0a911b9e364885686bb0d7435c91850f1115262a48233048623bc01a86e70a722ce648997ae8dcf15241228b390172001c37395d481731b5405c4b398a920d4c1198243152223ba59bc035259115261ae833728d615241b2838125962cdc511c3fd040219744208a22966f0d942938b2c962f031c58b4b2d86361124bc24b298ab618bc5d749a393463afa579caf314f90b86170827e964b149c18d4b13aaf614c41404af59c8a1674714444ba35218c431b8e54876b38342cb8b8087030e041da43d19462165c55043b5876a15c408b43b5876a112c08b83d106be510c1b68538889704ac08b85770896006ca97444b87a20ed422592190a352a361978953850e198c2b6444b92a6112a2a5d69d0b1504ce099830288970ed42a5844b07a22bd4546843095eb4d6412a858a953f38042cb8b788d8b38dc2ca8b708897045c362844a924b2cb449249538d8a045a3cdc42f2eb1112e3cd94430466090c1da83d111de1e6c08b85610aee0d4c4a9848108961b8435e495388ba09c418e84b712a61b84548d4832f09254e31184f30a591e6e08b86c5076a456c35c945d0f1302a4a9745e789e650a22a5c561022f045c1d085e6822f1e2408b420d847a186a08bc5e7076a045ca2185e7076a0f442a5820d0e1a10cc21d81f1134a202c4a9420d8bce0f441da95e7066e1aec35c94430bce0ed410683d10ac649c43cd8a910b6e563c003454ba886152a51cd1d9201d152e2f383b5041a0f44938854b08d61114186831d1249179e3c485e693272fbc31c8bfa903f3d2c69c47898abe08322f3c20d0ac6179c1e88c31103e001c7c2820d288617ba1b5d01721d60dac85445e78bce158c10645e7a88628e41e883b50bce08cc12188ef0886207c12285271625179e2f38789061a0ed44c94a9d8a6e06b251cc3b50f120c342f3881f132609142938a389327456c13f833704dd179ea2183b5041a0f444c984890bce54e419c83370a91264ea218789076a08341e885e72a720ce419b8549004a2a741388992953b0f441da881f0a4e0d9429b95b914711e261da878907a20d9411983d106be0ce435d86b906ca14e44f78a6e8f131e241da835305052a6624e909a8f13046c096944307020ed410683d106ba27f41198788903f0c7c40f4a918a961cca40fc38107a21c341da843b041a2c1c8a881ff24ba02dc40f833528ea179cb3a481f87a21c341da881e901f153c57a44af81d612ba381c703101e1274253910e8e07443477e84a122151a9638d86a4898f129c25090dc8773220c41e420d841a1c0c1dc84c724e11c0e10683b5153a07a410e870324b10b8617082828a1b376c6d3850d1b7d08361da820c948b2a44542850d1511203e77f84991e011e6e2a58089088a23ba3c4c28115be29943cd870f14891cf654f8ab50a162a62263c3d128ba1ae429b835e841b0f44106873d164a456c1b29443101e2ca43c484c70ca92ca65928b2904fd2cb626080c896531cf4592915b101e0f4435d8f850e1e0834594843305da100a594c31f0bfa1952584cb091da92c760ad901295af3abc56b8b1c964b2c9439e83d12c2e1724245858a964b1cf4122820d0caa203a58fcacd0c722afa58ed4fb1d611cf61c0873d0b092916583843094730c6c06248839472220a477c8ef14892a7e284850f153d2c4e2a380c496170bcc54946099616181c30490fe9617429430290ac9613429425090a88ba7174c94449a3934641ca511d26714452c1e05d81fe960b19542294b0381765c2257bced11da612647674af1807e00f40014ae19dd212647754a39910a28e256fc2810f3610ca56bc4a7093a40aa40fc43b103e10ca321cf1b1e2e190c772439d89f60e721acc3590a712ab613995608a8f151c25584a51de1) (q (ReplayFast.packedGroup 6 0x2a46ca8ca1177204f467e41d78702003c1de8027017e075c121c00f077a02a401381f78ae254ba0edc5710a65047e59085971a31009e00783bd004e001a014c0c704dd009e013800f00520f6408f81f7047a076ca2983630d721aec19b83390abe3ce4121873312265f0cac784ff0b11090e01280972f8a55820fbc11f004e00a41ec800f07760ef41c081db0abe02a41fe8a592cae07dc119972f0caa27bc37a85c70b1107de1b1946b1e72054432a86f50ba207dc1ae41db825600a208fd271005300a408f974b2d5a009a08fc539001e0ef405480270abe0e041dd85df07fa595c08f834e80530e0400783bd077602a42ef8027005208f41eb82430a6e157c1b186b90d763ce40ed8dc72f86563c13a93670d822bb20edc44303b6558437782750c69090e01385390abe06b408fd1472f0900a601380a9001e0eec1de83810bbe00a429b83fd2cae092412182732d62047c311835d26ce1c0410181f6849300a4007802707020ef41dd80a90bbe14dc1fe96570abe0d34378946b04925eba1a6c1db1b8a207c4c98287069a48b486284ab1dbd0d3613e862326ce2bb492a41db9d16076c9bd40298a72009c2af8381001e0ef41dd80a90bbe06b48a383fd2cae0d641a6835711c2185413e86552a9a1bd42e880288bbf2c2c6ed8b451ab2377c6598dd70cb65f82245c26304f9026635a815b1cf900a60d6846d06ba122c38a802902ba02621b6c15f1d590d865bd85971c0d0d7e5868597198108667178acf027233c2107cac9159a196c5674027801e0ef4013800682672c7c5184027801e0ef41c087110776009c1ec812b24e25f2c2c280b90dea5cbc97c8655241e3ce409981b728c259347c44133847a003c1dd80971d0600e42ef813283ef371440f8993050e3f1482d8159200d009e1c0800f077a009a033c24916c5009e301952f2a522d4c0fb820f2331004eb5d86a6801f003c03383d90aea15ec3c4400f804e003c00982452de61aec1b0401380260d7c2bb800f0ac21b8410c845d28860db41b086bd046617aa1afc0670de6004c10c83d906be4be4b9782e113de5eba1afc24502350d6e054965686a327c41b0434f869e3bf4251910a869f12a424d8efe843314e4007c537001d046ea9f82e0801f019c1ad8013001e15cc2af86e104fe467c170400f80ce0f6455e83810152019c013835b07b2080408d95b500260ff413f828305c200dc007856302a2124451181ad16521a644208b3d013228b45d9866315e5026683c84a91d81003e1fe8a592cae1614007853b10822b0c317952c8027004c2b882188027019c0138219013214dc2af83d70de225e41ec86f307020d44122834f1a9a296433a855f07024dec539801306350d46a80824911dd026610c838100ce1bc44bc80270152595c1fe853907021bc44bc878714b2157c1eb80a907b20d441ad812d11c25fc413f80990a620d7c373861f27610d7e5208abf1542115c50942198432019a013c0270aee0d7c2b8802686cb02a45fe80a91ce235246cc8fc719e1009e01385730c360d92337c4690cdd186e01380670de60e0449b861b2fa6296230dc06707b2186c381482b848a08361068b630a7108361248538817f02a405f80c104191c0e03386f307b21c0c41583d90a6e23be1b083392f5d20aea80853704911c0e03383d90e065e1429c4703804e157c03386f32a020e0449b80a92cae0ff48a385750e060d743738701ad5e4bbc2c546e78b9e210230fca7304fd009e03383d9004e186e122835b048614e4235972f0e01086605483d90de225e4a97402780ce1bc41af8219004e0d8210cc0670de20d7c4bc82ad07020ff410c86e70432019c30d83810de20d7c4bc852707fa14dc41580370c3d20ae03386f106be25e4170421980ce0e041ec82188c3f1244381461b8ac60d7e03383d90f110926acc882a84332bf4a948b530b2a5f8a0f7d3472296575a08fc4432ef9019e08f824900ce186c122823d03de187c5928243070208642b983fd0152595c095835f25ae0c9c0bd8a3914e22b245678a412d6e2b0a10cc61b048a08f408f824900ce07bc30f8b25048608cc1c083fd015224dcb2b812b2f9623bc668835f25ae5f0c193817b1472195c5388ac9157e0864520430b9d7e0c2c83647ab83764722033c11f00ce2f543d591cb2c55019e0338365855a0e0405483fd06c9186e30d8248942742fc84a829f1f19019e12480672bcd0bbe5648a71157e2b3c94d8a4080cf092403387ab19a25f0c6e382ef113a4b742c449378e0e25e2033d7cb00cd083633f820c8f5704ac124461f8abe047a159c0c70801047e1248381023e24da106c08707fa2824479895b1436284cb2b90c8823f0acc1c08249041a1eacb6e8a59023e02a4b2b83fd24e2110c223861f167a2ce43178b419c7e164c7004b3da226128c781461faf86187c76d80b89673398472986631cb117deb368d48884b5934a15420d849217dc10642b387320922106c249029a092408f8381167210942238b3d004a04ac30d91cb0caa1bd438885630af60834b629353056602ec5324b3d87024b4cbe1973d0e224f44aea4b399672092208fc2490702047c49bc0672faa561208fc249023e17de2219270823f092408f85f70f57461435c95e68bef047c2bd85f68d2f34c46c083e119ad17de08f8381167a0924938812b0ac6) (ReplayFast.packedGroup 6 0x494736474995ea39c239ed5751c991cce13495068e2b14e42c2846508ba457c01c470380aa093a370d50701fa5a7a1dac287076a0f3a360c08701060b0a35acb0f21ae27c234bc2690dba3faa33cc03306760984b4f4675857e48b413c466f8f521efc30d4669a4823c72333c70d14ed189e8e384348c3f0c4c1aec3d5077e0d7230dd2271112241a0b4c1690cf206c22f7c05525ea04ba2efd2f922b90b3616686f68b5309a42f5408d811a3a12299c03112490eee2b283ba815b14ec05644c7801e2c521a3c6d3068d09b619e826c883304643ac43dd80c21e0a15dc2bb1d050f5e00792e2877b04a420c43bb8af6357a1dac22b10410e8ea2692a280cf15c416c8067069d0e0e05092990a71075627581d487035794a41437d91821b74adb85e104d256e4ab281e72cca0d5c05b8b3f04f90d96134827e86c7244c2c4435f88c211a4a2188c30f0a277435e42cd809e0b321aec1ed08750d669168f95052e00cc86f435788d2118447e435583ea0f544c0435183ce56e21a7c2d90a710d36916977f2dc65a8c05340b381660ce64148538866f468c9a9432d901a5b7217bc653058d0b6615586e485a7439c87584a11ddd0b36375923301760a5a11bc70f0de908ce0e48c80826b02549a54123a506048a096c64f1dc5048e8a4934c80a3014496b4027af9604ac29c846508ba08dc01c400f8246158c00781230db60e0401383a3066a09a41cb81352f7a003c19a83a304d2541c0a5812d13f904d61c0800f0246009c1d1826905a60b3416c93e3277617bc05b88d511e6256c50481fd1ea5048e0078381026a08cc01383350dba09a41cb97bd07fe0bc417b8123255e31c217bc3352a0e09be5e8854a848b1a2415142338aea009c00786dd066a04d413495072e7a5a7c02e826e841b014c37b41f79dda131c5704125ada2377a007c135024a3c2c00741d79bf2164c71b4125824a15dc0fb8125826a003c09286d9066a0bdc007832d231504960928135001e1b7c19a944305ee04d40eb800e824b08cc09a800f066a049445c820c846704d4007833505b2053411985852746162c2e2831b1d1108ce09a800f10564eea0ebc335277608cc12281d6865b1bc441f4321ad2e3982106c57904190bde54886e485df14dc2ff42c19f4a5312137c5711fe909262af952e83ef0b640fb423d8e7a2912020c0410581076e7de8fba823f077408f41d78a721af48b18350826b0e8c013411f83a62b72013c135023e009cbe783dc826b0e0400783bd004e047c12280a92cae5bcc35d85d70c9e54fcbe795b507fa0eec14a81350142075c0ed8bfd170259ac706808d1eed076e1e881db047a2c346758ce503a6409211ec23d065e09245bd895316f108f65cf824915c9076e6498b210bee5f820ebc0a92cae2ee46c78d95194236645468cfc826b5734196411f8702047c00783bd06b5047e09a8027112a02a409a8381001e0eec1de811f1a922b3c7308cf12cd60d9473887c10f861edc4198927270a38bc25c935c823f003c1de80a903ae04d4013811f07b20c840ed8c93173e33ac143823d039a15c42af812b24e258449ed81b702f6312cba09670847b102c3e887bf1d2a04ac0bd93da83b7003c09a83bd015208f40eb85bb077609bc0ed82ef0abe4a444e389cb05ee38a2177c55f25222f7a0edce5917de04f43e087b70abe076a137c027001e0e041fe8135023e0ef4054823d03ae0eec137855f02561c0469181391d5a057c7d0426f877a3edc943859b0cae17dc182858924e209d4ba586a2823f003c1de80a906be08f40eb800f077a02a409a85bb023e09245bd88cf11a62b9417b8b708493074c89b423d83ae02a409a85bb001e0eec1de8a71148222a453188a5065e1b3411e818915920bbc09e82870cd2199c3e087bf244a1edc3e882f906e21eac205423d801e0eec1de80a907a1075e09a8027112a0e0400783bd0152328467e8d9907762a0409a82490f821edc493855f1ae504d61c0800f077a02a4b2b8027077609bc09a8e4d047a0a147d4966a826b09bc1c0800f077a02a4b2b80270776075c7228d2f19aa278471b8ab713ca1b3419782f717ce3ea4142976f244a463c3e087c50f7e19a433387b710de1f44a24837122fa102c09a88e685ef0cbc366813d050e1f043e29225231e1edc43782f905ee199ca24837122fa04d4af641d78702003c1de83bb0152075a137c381001e0ef4121c0a92b0235fa11ecd49159e33c40ee87bd2245089634b97e32415075eac081d72d9255d42c98aa103ba44da0ebc5931981075607c85a8817f075405f81dd16cd05369c685892d32504c9f240bf9502075459a40b58c4e420c253895e804f003c1dd83bd0702009c12280a9016a39bc5668d9719da39cc3668d45017e19649af960d10ce21bc0e987bf0fae2df409e83d912422fea05fcd4519da1b342f0807517f604f43e087c50f6e21bc533971d2caa0df471540b5804e0e0c013814d001e0ef405483b50702003c1de80a92cae02fc1dd8225016a43f443787d70c66075a112c0a91ab218cc6c740bf804e091400783bd070254042f095b900ea1bcc05f866f08c2089443140b581522cdca5880b483af2a4c6598749168902d65618ce50e922de2013c02703ae08f41eb8243288602d20edcd39157e337c4938e1e83af0e04013800f077a075c1aa81da8493)))) (q (q (ReplayFast.packedGroup 6 0xcb41018271098613e41824239849608e401c46a581e21faa34bcaf100e1080e2e9864f04061bc49d8924709f21a0a101c32d046a193c8d2832d0cf2130c05e94910dea1c3450295250b0e174c04480392cfa080cbbb81030a72118c05486968d3f167443a469784ee05e4749831b15250cb631485d32de602a4a3e94e3065a54ba340c6b70d765bdcb7846798c9e469426184f70b1518a62e980890c9e1c2c4ec869f09f2283a2e9c64f294a5d2caad452582ba5e6a273cdb703ba3542106c059041912de13496e90886283c1d789e8892b2cc429c44678456119a243c22b065626a223fc22b0656176c0bd83cf2a6e1f02233c00f1815113e520828714e1112e26c84c510c910ee24c878a883f1d543ef854309ce295c1574419808601c4bcd80d520b1104e255849f1dfd0edea4194a48747593492e439b8fee06da16ad64d25e50ad605d931a84f73ee4763815b1fe1084e02f80651de5050610985850db253d40a088e704f61b8435d8dc7233a5584243975e84f71b6433c853904fe2494b9786b4828303b4109858504f61b6433c94f506ce0ad416a8537073604a408c80392d3e113c13784c1072a149c15683ff0b724bf418d83070b16220c1029075034242b477d90ff203620f40a08f8a85ab1b6433c853905aa0f6c7a383951fce598c8c4923f0b1227bc13c42d5924a0b5215ac0ed04260ad42c2439b8db219e438182d584f248fc41542b58db209bc1ca839b26ca46242c5427b8926031c1ff882a8427084ca7a8584842709a4293826504c203b4109827b0a6e151c13789f1055a0a5c44183ff1df642f487f901b220e43bc87b804301b201fc16a84db0517071c93e427b831209a42c286d90dda149c132826113e214e418d972f07fe09ec41083631452574444182051df6436487789bf1fa509ee3788f470fee5f72109c52713e20c6c8794161a022057424e9012826313cc34040ed80ce03b410985710752118c4c0970702c204c4b58827a8427006c1d4806701da291415a8281063e0e8c23340ed80ce03b41d482b504d209842b88b1302c204c600d813082c30ea44cb4131875a0ea44de82ad0cb2264cb5090bc81db006c1d48a4507460ea40338a45056a03b418f846681db019c522826501da193c9e081610ed503b61d48a45056a119a033c0ed0ae2019a076c067075203b436e82692fae19e4189827f0f7a093a076c13101da0c7c189828b076e107c109865522650ede1d4826f07290a2e18e831307520edc1ea828b083a298a1dbc313075209fc2a58a59030d04c609880ed04c20c7c1898067076e104c32a8c3a882704a429b811900720c3418e83a91362017423f96f1083227d425b43b78d8e26c20f7d797148104c60768271075a0ea40f781308517588c0db41ef8a96061438a4131875a1e22076c3a9050203b41c7838704c2019c098828b0252046401c81ef0a6e520c25b83599e2a1622145c13104274e8c2a5413181da0e3c1c3826100ce14e435e845d0bd503b61d4828100ce03b41e983a904ca0a2c21881310426069c1ac82c28427454415585d3092a48e2098c0ed075210c4132826f050608fc10983ad028e14e422e8b0f1186469c8a882550d02006c22586c5220a3f443d59791051a043c315884e81db0ea413089210505019e34b83a900ce1b74522870f01da4f540988269075a0edc20989b108763f9c2928b050ba9149627f86288877053c02e8ff4876f0ea438793d50dba19e4134843b03d209e4113824f1d6e008402a814f10f23a4c7aa8a31144228cc3b68a1e81db019c13486970752107414040678d2e29141d68067076e0ea438793d507f222940f480070d4a14941c180ec80cf29140fa806694b300cc010824e8d2f0ea41d68a590d2e2a32548d0a509ce42aa546c3a9076e10c252cca450752173c34b83ad076e2962531c39504fe3a040a74a59948a1c3c1d483ad08661dac0034a45875a1612516cb2d141128a65148362944f118c19c85f89253479481d91e51eb63eba20bc4171251288e58782bc91ab1b7c46a4a13867a2caa352c0c90a3a1a9490849f1a7ca2f3c2c447078e0e20fa233c95f0e1e20fc2ba834f0cb225340bd89f10b2e2dec5bc8b2115f2119c57249f1989e34647008bd91c0e119e1958466937b39347248c6317ce3914697832b137a260471f49bd8cb617742cf9033106605ec435896d25a9265e327870d063e0c3c3c64993930219645a0859310522f6468c85dd0a960cac0bd903293031b74a4f85e10d7925e636e8fa304d2079a4afc5e12aca09a4b7484fd12be0c3433f495f84d2178436e95652cc65ba427e9739048e110c2fc975f05150a7e14f90b092a7265c19c49378db21bb4377946d2a021784134949d2cc6110c12349258db2158c33c8921849e4574a9146e18dba1b82479c86f2441000e0018fbd05423f0a477c05d1e8d239e13483952c9e0b9c76e42a995ca043c520408b8f5a1e9c3cc92050552022c48348d5867a5aaa45cc31f0e1a5acc9e248a58dde1bcc21d488997fe1bfa431c1291dae14e2415d64f2b3d20a6ab88e4490435494141481faae639221d1c70f03d226f418683a2901b09bc1349507072a1eec8ce47bd84d21194a91827e8e670cf407e87328f5731ec3158c728f0f08ac5f14783a12e42642508af68a1b14347248a271bb51d66a1886ea824b) (q (ReplayFast.packedGroup 6 0x3efa39bc5371f7d15162a28fbe802744c400946ab8752257a339c1f11c4915b614383c98cb60f242b687c50d5621bc500456b8546513c3cb41e586560f9433185dd283e07942b6451990ce073433744bd8762160c2b5880c86db1b64b2141e38bb6463c356856c821321c43398e2526420422008cd3f002239b20dac2f5050a078a096d207120e089c3df82bf0fa24632008c4bd0022363c1f2812d243e481c3d387b10f5205ec89587d110ae146471f412d8e6e0bd41a080111b1e0f9442193070f8a1efc3e888571c7e06d41b68bf52c4a0bec7298e69025a5b721b6c0111b1e0f9442193070f8a1efc3e888571c7e1cdc90980db039a1f048b292270096042c113818907b606c454387e70abe06142ba9203029e0db45614843844e1cdc142829b0fce2fd239bc0111b1e0f9420487d70e6d1f9e1a080111b1e0f940da83db0fce210c3eb87c52426073430d4843836a00446c783e510de1cdc17a81e310861bf45a0855f17fd06d61a081b48e6f21bc0088d8f07ca10243e887bf0e6d215e0088d8f10de1d7471183e522f6159456147e78022363c1f28c730f4e44ac9028737920e05ec5a085198b6225b444441b58022363c1f28c7316f20e141968ac310de1594444857510ad004669f81b50022194c1e987370a322de23cdca272db91cde0da80110ca634ac5a040119ca61cdc732801119ca39b432c86cd07de1bf443387bf105e586c25c88970b1d1cde2ac81b5953e06d425e46b5865e04f41f787c10ccb1edca2441b597ea004467286651ca654743e08b4117ea06d4732466596822fd473285750cca1f040dac1b51a7d19960088ce515860ca450191650f6e53a48b682270216294c2af8e2328920f7c695928527be0084029852d92a617f21d0c6cd0d6900465a0857516822a7c1d08c7300221c3c0fa8e650a5a2fd4308c3a927a914b654f8d3f244e45bc0da40119682042c0088a03124114662ca82371c7d12f60078c72836b0cac14383cf079205ec1ef81f507aa4a140d980e3036a4d2223ed1091536406a1d5c00f10990e4e21f84cb0c221cdc048425b89e203220f6cc610c56316a0f1c65122ed077e6138c6105f62e1a0edcc2b149a077462e4127989e164c63140038132000c0ed411d80465d72058c07f263901de08e83bf063e0c7403b8497063613c4058821d235901de1df831d063e01dc27880b1043a14b2058c519289a249203bc0b100ee07b41df8ebe816301dc1df80b11de6047627d943f136102c608e8077077e055c0c4830d063e101444e81272ea202c43f287791dee46d40de8eee824f181477d40b1877e047403b815703121014ba887e50fce1de48dd81271dee46d40dd80b11d55049e0ab8127236a3bda093c367015e06ec12d8eab071a3b52058c5510161047603b8993077e3bd203bc99303da0efc0ab8189063a0c34202811d132e01dc39887790726077c0de81b903c64134874808526421c6c27d91030aa243e409380b1071a429a0f1c157077e07b44cb80770e621de420281890726078c0ef81bd0e561f648e9811d06260eac2c98f24875716ec1df855101620d9c2dc84fb21ce0e348d890a5249642d21c9c3bf03da264c8388157077e07b44cb80770e5a1ce40c483ab280e0e4c23e84ff1362020c7af447d83da0efc83b43938312055c1df81ed132e01dc39687390756501c1c9906f1ebe13ec04189b08727055c03b872b0fbe0e4a058d31101610eae1df81ed20e504760f683bf06260c740bc811d0756035406680d923be3d9a1d5c1ed077e05e44c9815703120c7403b872b0e5a1f7c39c847d097a0eac04281a113621c6c4de84fb20e21994a0390728ccb0e4c7b143ab897a11f40ab80770e5a1ce4395899303da0624189830d0f360eac4df89d7139219924ebd03b280e3d424e4c9bd00be07049bf82d705264174a038f5c937f07b41df90708f3707b41df8179023a0c4c18e91de897b055c03b87310ef20efc0c4840503be3cac0dc8fe302ae01dc398877903121014795847d0e5a1ce439587df03da0efc0bc8993063a02140d089b10e3613ec80a84bd1e9e0e4c7a444bd807a0244264901688fb055c03b87310ef21cb439c872b0fbe0efc0f681791326062418e830d080a272427d84ff08fa3f7c0d084bd1e5606f47a2901f280e408225ec9bd097a071c7f786659fe2501c79d44bda0fa41ec1c9c441072511f61df830d063a07b44e484ff09f6135c0ab80770e621de439687390e561f643ef817900be264c0c4840503be1e6c0d089bd08fa41f483d907f1ec24dfc22097510992199425e49bda1163da401e9405211911f602f82dd08fa4dfc7b2479b877e0c740f683d5086a05e408e83130f35145634385148f37477c3cd499781aa03648394993811213dc4d84981815233b2492c0c10a5924862af80ec923f050c27f85d491cf07c406447cd844e1f323dec7bd0152376a441d32d244d21e6366836f2ca245f2427c32907d2577a410c3ef253d1fae2f086d515591ef62b990d48f5707743c5c7150edb158c33c471593ae1d72381d4151ba11b861f7856c8d8f0a1ca3d92268d8b0f044ca46798cf2366c2c985731b551ad609e83ef20ad19e60548db28ba730041158b92865b1f5c3d887c5123d09c66ef8d5907ca3432125d2a11a19080e2e982030d46193c8d28e8e8407193c8d286790b0e) (ReplayFast.packedGroup 6 0x11c2808b0901e601f4852843d01b2136c039927d20a61e0439a82c9098a4dcc401887b214e145c27c86612159011e00480e720aa011c04d8fbe808f3b5402390a3094e0364073905502b63fec2aa85ab006a023c5e79851214e42b4262869b2c161452047c15701ce415476a815b1ff615540a985ab011e00240418005090609b4048c8810501023e5e89147261e13ec2c840478012039c82a815701363efc0ad8ffb0aaa12c47458bd1228e1642004c047214600242898ffa80130a047b780d30a02039c82a815701c2059c0a9814f17a23efc1b38033005a40fc02281810322002485280651daa2c240488679012616142e490ab038a087c1c890a1011e032a10fd1cd2c8d024e0a9882b0ae6024a048c4970012039c82a80e11ede055c140814f005a06040a980050036024485382e30c12188c008857d012620aa048c4c901210026073905501c2059c7df8f6f02ae2f4481f8191029e03bc02390a309624d5c8a390ab0012429a070c5551ede039c82a815701c20a04964802d0302034c852806501ce41540ab92cb1f7e0114b57903f03224b240778033043e42840e1902d213a023e16f808e843f4b24016841d05662202070c53b05023dbc0708fbf008a087c0c4855528860014852849f29a2429c76a83750c120b8e17284f926410a2e2af8092843f3efc46a836701ce41540ab800503fa101420e90a11072061c19d903f0322492491d909c81c3011c4de4091807a6084396873901a6024482981890b7607fa023c4a51ede133c024804701c2087c04490a7087e116a10fced5099e0124073905503020fac829872d0e72165478740e19daa3dbc3ee80e0808f3b5484f8f6f1326133c39d88011076011c7948299053a423c85682eb213906362d58ffa8303137c26e90ad12f642aa07cc5872155039e76a81cd02ae057c3d08fbf01fa0b9c0e68545152242940af8fbf0f4203f406a8157029e14ec29b90a328ce010c88a931281c70e4c85340cba13a2acc065408f80f60a44bb28299215a023c16e871e81c31cd478e40cb878e01f40c083f723b65302002c92501ce227442b90a901c20a2c82a805d000a428c76a86690832010c395872d0eca1ce407c903f01c63c3c45680cb1edd038e07182e281f30014851889d10ae0a2c3348ed508321cac3ec90a90b0e16ba071c0052146227442b828b0cd23b5420c872b0fb24154854818d0b5d032e071909f080e42841c4817f01f23fea002c0051da901760de81bb21420e247fd40058516415439b8ffb037619a402f80e710ae42a40658e8b214a136c02e80e3213e087c39791b3213a088430b808100fa429c81f81070009185e073828b20aa3a2c852805d01c6427c02f87371ff606ec42b90a909b6032c334821f0e5e46cc84e861705d2428230bc28b20aa3a2c852805d01c6427c42b90a909b619a402f87630e56185a39bc66900be0a2c82a80e101ce227442b90a901960e24082815521420cec39b8fbf007e3a2c03890a50e56136c02e80e3000a427c85380810ec51cde07380e1020a05ac0a746698516038407386bb0d72055c01587a08517038407386bb0d723b5433490a30e6e055c015828b1ff51cde33490a3016e02f405d888f213e21ec7b78ed510ae42a439b84c92b32429a39bc89d1e3e1cb439c80e70176510402382990e6d19a605d80bd10f63dbc76a80b7111e427c073866905320a8439bc29d211e427410b82908cd3215c85484cf0cd116be34d90a681c314ec07090a310ae42a476a854f214a010c2d740e190ae42a407084db1d16429230bced5043f227493440e18a76039c42b90a901c2153c2a890a51ff6144c76a821f1fda41548a685c918be40fc9b281eb03e25b1a289ced50517056c39b40e1a14202dc05e80bb0a264154447909f059e03847b78ed5007a01ec44e80cb0aa20a2c7fd45139daa215c10f90a881c3215c85480e11daa415410fc54f0e9e4292073c21f1ede039c8528ed50c2e215c85484db113a032c78e803d0e5a1cd439c8803012216542894617924a087c7b788572152132485384cf2b32428a02ecf6f1daa215c85484db113a032c0e6805d0a8a1ddc40086170a26033c26487e7a07e161c853461790ae1704854421f924a22740708ed520aa151493488572152249407390a51daa038482a874f09b6227406580bd0e6a200c30b821e8e9f14ec2a8874f1ff5185e071909f10ae1a348544545a0aa1f9c76a40e781ce0b8e4cb8f6e81cf02f44928e8b2146153c44e88572152032c26782e3213e039c76a85450a2a42b430b8bcf214e45d4342913a8a2b137c28a4545a0aa20043ff872f0e72257c2a242e3924a3a2c85188572152133c2a7868d1daa26fc17184df214e1fd485649bf913a215c85480cb1e3a1a34a004925924a215c85490ab0b7e415407382808cd32274334883a924b42ac4cb8f6f137e249485349bf9daa00f442b90a909ba22748298857215202f4267956f214501760e6889d10ae42a48fc872f1e3e055c3d0815f1f7e017429d8f23137b14dc851499781c60a02020ced50082423a4c9c72f1e39257e44e8f1f02ae1e842aa805c924b3b5401e885721521374bcc889d90ae42a42558ed4912f127c8524889894642920c6c18d0b0e40fa42bc0eb0501210e0df81bb21563fec2a8982c901b05ac02e47e782ae1e840af855100ba))) (q (ReplayFast.packedGroup 6 0x8e4117908e808b42a406980431f7e01140048ed5019a429c9ff9406819b3b5406b90a900863efc0228009002e027c58480cc81bf0b2406440d7a15200248518ee11da9033626880d6813f12c48a3406d800a4ddc004855f0ac2312c2b285632dba5e7404f40178a760224004800500f6033424b84b1096a429476a82132152036478f84db0e561f7c23a847b002e182409084f91ff61544855806d2641033629d80431f7e002406680fd2f0e15548558ffb03925a9c8a687311e3e3b52066c0cd215213b4067c0cf0ffa4152066ced501a6225c85284db00863efc022853b001201c439587df08ea005c0908ffb0aa242ac06680df20a903360218fbf032a16fc06640df8a76429444b80d30012010c7df804500e2136c39587df08ea005c0908ffb0aa242ac032807b011200140b780df09f20324036c80b059201b485040dfa14a136c00480431f7e011406980710e56019403d90ad01be428416e806c81bf00240218fbf008a034c038873510061cbc145909f01be3f5c2d18a94824300247f6914d18be0abc07c903e81fb125cbc390ab0b16125c27a9147000a03f444590a881fb14ec0218fbf0012001426e85551ff608cc28885bf01fa41547b7819d26ed03f603d80431f7e002400280f103921f8c1648e2481c71c14a2f40e1800a4bfcb3c8f9c819f3b5406790a500863efc00480d501c61cac39887df0ef203840c481951ede4de42c394672156107c9b48ffa81c3001407e90a3173242b442180e113e903f62768009000a12d42c38529215616ec7fc40e3808647047df40cf80863efc81f80f3031606e40678ed501aa010c7df903f0372062c2768009000a07842dd8529092e1d12070c00905ca0bc484f90a101b64ab2067c1670ee902bebcd92770895023e007812e808726f40478ed5019e3dbc00480af215217148558043214e138c21f84cb01c603843f940e38976429a070c72f263d010e047804301c203f2057c0e100863b5405784dd09b242acbc390a6819f0014067923280873b5485280432152136c05789bc808726f404785cf20aa17148558ed501aa2a448528009093a010c038872b0fbe107c9898ffb0a762032070c571011d02be067808f0b760024057979b24ee2192067c537214603847b781a720aa068481f81b9011e06242dd80091daa035407140cd819a002478f80cf0e6242ac3bc8ff881c303844de40fd8abe451a073c1c100121d543b2881b23aa05f416483ed06ce0fec85040e181c2033476a40e1811e039c7fd81890b76002476a8ee12152173c82a80e10e99039e04781890b76002407e816b249e42ac76a8ee12152173c82a81bf01c70784070c7770e5e497a06bcf1f019a4caa067c0dd00123c7c39687310e721de4a0380cf0fcd016e002805b059e42b438d90a081973b5400492c2815f001426792331edd027e11e90a8811f027c04790a9015e023c85485372146032c00480d70aca3b54021979b0e5a1f6c0e8845b214a10fc8a390a681af023c85485372146032c0048a891daa010cbcd872b0e5a1d543ed81d108b6429400b843f214e451cbc38a950a76155485585a3027e3fea065c4a71da9027e04f85372146023c85480090af215842668a96813f023c854853b013e02bc00485770af202a455040af8a6e1334851409f8a6e428c04790a90012027c85291471daa429c052c4a700865e6c262843f0149027e29b90a3011e42a40028499087a027c090816b02e648cc7fd90551daa3dbc0218525099e0296a64872c813f00240028a850b0a08f42678f6f009e48cc49991de811f0014047809f2cf2162204fc08f0ac20d62047c009000a13b429480418aee15e4054825c807b4aa478f4009801242a4073905502ae00142e781ff0312039c82a80092152173c0208f6f1daa023c0d48537214646bc01e849709663c7414090a50e5610f43ef93e90bce42b201ec0411ede3b5401e80cd001242a4002913f0a5e42ac27680e2811f039c82a80092152173c29c84b524ba0024854807389e213b42c44047801e03b40a94041808e039c82a8041034e3efc0d580092152001476a803f192e429403985290a4e13b4279869d214e42b484f86051d2101ce039931904fd01ce00490a901ce415402081a71f7e3b5464b90a5096a428c21e849702ae056c7fd804701962a440ce903f01c200fc03e80f30106427c06b878124fa4dcc16489850c11011e07390550012173c8544041801242a4073905502ae001495c400980e600240739055013e055c002807301ce415410f81fd011e0294057870f080a002402390a50532084415c82b7213e49ac020408f80e600240739055013e00140ab80e720aa0024039821f1daa03643878405008e429426d80650572084484782b1056e023a10fc07301ce41540ab800503fd01ce02390a509b60194004850101ce41540ab8005034e06747df903f1daa2c240ad803f1ff601cc10280e1012614e20b3c76702fd03860ab81c52156032e2a8826e8127101476a80d900fa024c20a84272142427c16798528127014c002927b211e4d4c9ef82b1011f427c9ca909c80e7002407390551daa03640ce903f0356011c85284db00ca00142e485d121561bd40e280732146014c93d93df23be010484f82b10e5e46cc84e40738012039c82a819d207e069c7df8ed50b9242ac0e285bb007e) (q (ReplayFast.packedGroup 6 0x405c80990150242180c38e8eaa82c71c2411241119a3a322409c815702221c24112816182a6403a088cd1d191204e40ab963f06821b4c2bb8d0302222c64a2a810f0a421e9c3d7813f039a1ecc39288e10a6e0aac1b981632022058412884a726060daa088cd311a3a09bc2c58589201e40648a382250df211f41ea84f9086610d41728672800b58fc5368c891a3a04e44a783df02a651243da87a928aa2c644ea91a3134a0ff438483d50b1603f445380c924b2189c7cf900505da402c0ce8111000a1cfc7a141218e1229b46448d1d1a5204e44a7813f021e2c641ea8153086610d4213816712f6406c698865f024234b20b3d00f1a52406469886f90242406c4ff913a827f29b46448d1d0272054c7cf41218c9e349c0548d2f021318bc081c5771a0503f61ea819b0c4d03e60ce881081eb15c429540ef9a4629c409c8c9281cf28ac70b409181222e7a020c571008103862c98a6a81bf291c2c98a4901be15cc52840df8dc602a452840dd8c5216242d994430e16283c2e289d881b3045c42640d79d8a056475840d5801e30fa069c84d0cc631fa067c3fd0cf211e403840cd8d9252ca065c6c90d9e38ba058c5e30bfd02be5509747146102965d68bfd07ca2ee204fd7950b1102462338cde80e3104c88784a31e0101be1ef887c80db31342c6801b18fa157c62b8c09183605b42ba8a4e80bf013c07f81a1025d017614381e280b70f940f14045806e009412740438bba198c00a403d94ce512c7e3402d87d252ca00bc57907750056143832f0dc100260c982f6800b005c76a8005002a429c00484b3096242a405290a2802f027c0028443002e14ec24684fb2abe011482a8015005a05bc5e88590805b001427d90ab1daa14ecba990a901b242b426b80431f7e00fc00a90a7010200247fd81c9005a427c1689260805b001427d90ab1ff6072476a80d9215a031c02f804520aa0054853808100863efc004802d0e561cbc3aa986d0d4a42841b39418805b3b5406c80431f7e00fc004806e802f00140229055002e325c85440179daa00142558679002e15547fd401780123b5425580431f7e00fc06c80710e561d5439785012886001402290552d4e072485584fb0121001676a888900863efc01f8005002a429c85280092f3d001601e853b008a415400b8043000a16ac0b7802d020a011c084403d8a76011482a801700863efc00481891daa00fc03680cd207e152c2e485cf215642a458481c501b2539a00bcffb214a005485380431f7e002476a803f002e00f402e94c2807b222476a40179daa005c7fd90a5008a415429d85432156172401e8f15161100f60218fbf007e005485390a5001200f485480d900e21cac3ec8f24807b011417f9054802f010c7df8ffb01e2005485390a509c2011482a800900b642a401e90a31daa519c00b90ab0b9602bc29d8f14815f0134989805d8fca1fa48a6873511225a9a01ecffb00b642a4852805d1ede00f476a40938b9659e201ec015214e011482a8009096a173c07084a3007901767fd805b2152011482a9379035612d42e791af0a4d016e00a90a7008a415426484c51ede428c0298c7918ee062481f805b01b23b5202dc1c10a02010c7df8015214e42942708065008a415404080091daa2c2401f80710126039c3954045808a166c00a8588808b42ac06990a5008a016c24f90a880b7035c8554045a156032c00294890012010c7df90ab1daa00fc06a80710e561cbc05780d3214a01147b7805300ba3fec0dd805a80bb42ac05780451ede014c04180cb019e19e406990a5002a429c27084410012010c7df8ed5007e0354038872b0fbe11dc367872f00ca0204002805b037201740de903f2142040c9f3871b072242b4941860b0072081c38980f501ee20244bf405b8106005485384e100ca0204002881b0592016c064909f09fe42b40589421213901160218fbf032a011206bc00501965222057c00501ae13c406580af0a51035e06590a3015e035c39681cd0012106476a40afa146005485380090b76171485480af1da9035e00a90a7000a03bcb3c90a8819f034c8528015214e010c0678fbe8197032c06b40cf8a761544a6180cf1ff5032e24b8015214e034c852844109c201940218fbf0012001425a90a91daa037401f80712886032c39587df08ee182438d90a1037a60c4591909c81af005485380d3214a138403280810012001485180d709e23b5406a936d24be510c304872b1086037c40d40d781a6428c00a90a72152131406e90a501ae10ec3ff80ef8fe21a6a06bd443000a1a34343909f16ca42b2069c0430a9e13ecc2f40cfa29e5c1204fc0430a7102468548ed501b2017c00280912142071c1408181114260c484e406d80863efc07780f10319005602180150a71005e15785430ebe1fa4989401580863efc00480151ede005c04f90a500da42a402280d3032a064482a903f1daa2c2434b872b019a3fec20f80f8819b040c2d5406d802a3dbc00b809f09da12d4067401580863efc004800500da014c8eb81891daa00fc00a8497096a42a406c80710e5a46f42bc811301e203cc7fd8bd1207d0056029800523ae4d4c625925b002a42a427685cd0a510056002935300a6475c2228c4b0bda010c7df8ed5007e0624036809f214a0a64044800909420364038872d237a1dec08980ef002a) (ReplayFast.packedGroup 6 0x64c2af80c105624dd44c8856300621584235826da6ea022404183a91d0e26bc4da8637134d03e62af86ef032603e446186c1085e0ac207cc6ef03261594136842701f22c1c7ca841681f31bbc1368415084e1c342b180f90ac209dcb6682b710ee001a15bc38b050109de07c86ef04da109c20a8193034e4d64161922d072a15442c5426d8aca1bbc0c9820104ee069c13642778aca080437781932afa31dc136c2050fee02ec13640f98dde0cec0c9842d0aca09dc10086f7013603e4abe42b1adca16b213bc42d0dde1b7c0c9856504020ac4abe827718ee0b0c5818204856310b42b28201034e158437781930ac609dc16182150e210abe11393fd035a06f400d82a99ab209c461f8dbf03ba1c82145cc3b0d0104ce18b8710817f02fc099426f87521cca136cf95058509ae1548b8c815b58440568e2e84ab02ec9284239924e19bc3da4233817602f429183232ce9087e09c81bc8053124424980370051084eb2b82d2842318ac31787bc83ff2ccc15e41fd84ee1a8a0f6d2270009078e007811083bf40a4786815d2109076629c8c4b0b1d01c6317832100e1047e08f8a1d146a076451e411f823e216456a41d1a43e00120e4c5930221071e9498e3a81f303e40ce887081c307142b980e0838b02a453841c3801e0f12070c0e1000907061d8800f0ac615dc0a041bd837a15ccbed41218bc204820dec0a9152506ae1f795aa8353077438a413587b604d2049c0e9012506562f4826a81971b0c065406d80da31ea0c6c61d098d062e03a837c82771b4c09d4137816e04da0c1d29f0d6648aa0c0c64f0e0a3e8c230886082db019c0b6816a82fb356417d8bc882db05f41d8857b030220fc377953f0de20eb436c870702da060c1209707069a1bdc15f846906be5e9a0c1c5630cf21ef414a8183000a33cc5d28d0914d2095c17d8671254d060e3de818b03062efc5d887ab146d062e6dd8a8f0f5635520c1c65b050e42f461e82ac83031c1cbef417d82fa006c0b6927913320d042ba89211a1a377c6ac82710302042c91393b50f4e05ec895858b0b62166c8b9867883032d144b189990f7a5b342af88c30cf24fb436580110e065834b1d94b3039a219c17d866f15ce2f220bec0a9215d05ce2c9800482db53d4b6e80dd21e505ae652816b015232ca0b5c5930ae632a2033d0390abe05b4655816b1aa2045c4c395d91b6e15d4033416f924e19e20b6c36705e647746e4416b82d6341465580c502da36dc0b9816f0cf105ce6db84051b96159454584e70f1505be8c9857b151505b62b980c482d740e400d87071b91058e1d48eca827f0f8cb8d84f30ee504460b580d18222034463086c50211034608480d118b604fc63180750c62317209fc10901a2316c088831310960904b9440d181520344631411182c6318409f8c5b0c7230d42b0816318c204fc62d8639186a044462e816d180a12f431b8c6282db3194629884d02c6318409f8c5b184e18e461a95c310d21edc0028a670af229220b1c16302d702a4631416395d624cc084413f8222317403a81088223044400d8c630212242ca7a8c6103da18cc61a845f0f0a2baa088cc65180a309c0848005027e4d7c43387bf22460a140888c630c6218b463087c718b5044660291f70c06042408883c302c65b8c12082e082234d7c43487b707d2037ca24811082c7316c3178583186904fe00291f7184e301463283e90da2042448289090cbe19ac336860710f20fa414c971d0d261edc0df87d3030648f2090c6d503ce17f2084c12118c221340548c630212301409f95e9184e077ca848c64821302a463185770152318c0b1857b0762242c08441638152318c485813f02c630140b3c3b1126d058e632884d024231840548c63027e57a40ef9509184d04fe62e812118c202a463186332b810486426813f18ba00140548c630daa1c145c394f52bd257140908c04827f001442680a918c62e1ca7a8c0500863192090cc2701be00f4088c56318a5040e327879a81fb0fbc2b640d18c725702026c22b0bb60cac143921f240226a43d687a7009a1e6441992051d0a0a8c323864b260e03440c884cb05ba13940e1877e8077173c16a4005800a15dc01d4005800a00ee0548d2e800b00ec4a780fd000a0ec449b8102800b03f40078c15007634b46818c8902221b54af4857b00ea33dc5368ba91a22149c17d850b0ac63474002813904de403413b827506a1044607e81211a5903f601d87050c9e158c8cd886101f900ee0078c151a4e0444697803b022234bc6938d0329ea18e469641098ac6050201dc57b021257a401d41119a4e18ec6814109820603f607e8d27021234a207ec56301fa0442081cd291a5a2bbc31981031a5d00ee2b18a6d1912347409c813e800b29b4002803a827f33dc6448d31044a4b9c9df8b190e4e1edc43787d3027e4d7c20486891a5904fe67b8c891a62498c1158933175104862bb8d030c6634a2088c57b14d903f668e85771a06253c327870529ea466c64488611a5211cc0078a432a7e305401c80fd0f4e51543c28b1881fb003c60a8d1d19121ecc402834707be00ec1e0822480773474644813902ae04440a9900f02c6089407e8b1904aa043c7f48435086204fc1e993a32a9a00ea07ec1111912347409c815702a6403c69883f307e208940b185b90a963c5427d84f701fa))))) (q (q (q (ReplayFast.packedGroup 6 0x589c22192c91d2606f401782d2800f002429c80071299002629b81930ac2001c431812b0232158c00d800907fa468c4d2866700b214ac37786530626510c04786db00e227f415c833f233e09f2047c0c5035a154c3f7848e801314dc2af81930ac204ac08c85630036002433380590dde194c29380c5062610dc0d39443035a07fc2a987ef18d101c600d86db13fa0cfcaf29431144501662b0855f0cce14dc00385270326218c09581190ac6006ca2180590d761adc4ee80c5035a1fbc04a8c692909016600d94430a6e158c2b085f9018a15842af86670a6e001c293819310c604ac08c801b035a154c3f7803918d2467ca4240098a6e157c2b08565000e04ac08585630036070c054965721ca3bbc00484a7093a43ac873813525fd00260de8d591bbe36fc659884f187d001e2b180070256068408c8129010a158400d805900121b6c4249539067e085ca1885670ca60314047880f0635002604780590012001c0cd856500365abc2b08071012d023e2af8009011d01c603880590a8d025e15683b9037901c629b800680b3159400d81c3000e06842b090cd0626002408c808500b2288c15e827301f101662b2801b0386001c0d090cd06260024095819b023202140c99383086e1bbc8e88059161e09cc789856100360cfc14b80c50176031c295814d1539002618b80070ca206840c982c700b20b0c2ac801b226a159438281c3044e4f840948119010a00e4095817b01520a14af297652cae57cc03890ee800f02fc2ac8539001211840128561017e045c2b1855f0036001c2b280b92be900262b080bf0a72158c2af856500360c4c04b846b2dba090429396af001202a40ce850d04ba048e160827a812f02fc18980972a4a07fa05fc56500365abc2b08193017e006c05485632cae048c2b1855f0ac2496cb6e87108247006c1fe85630aca070c0c485610532058c7c08a390cf502fe2b180a90aca070c2af85392d5e118422180bf036e5934b6d925d0802084c06240bf833a02de749825c813f02a405f408f8ac2149a043d05d1f92411c7f28ee480b34934163401b8ac2016404386df0036023c09194750a72157c2b18193000e1944226947f013d023e02c823f00364fbc36f80592292159404385630326157c2358539026631a48a580b70a52023c13695848267006c9f780ff10b501662b2856100b204cc13483a904fd016609980870ac6064c00d80590abe4fbc29c846b00a609a41d7839b0f11058e68085388267021c2b1819302c50166043856300b21944003826900b2194400d8133101e188ca3a947d04fa0c1c2db867e8267021c02c85630ca2001a04ad347233e18542f54059810e006c36f9475012a01648cf85a880b3016436f801b073e51d47f380950326157c04385630dea104438881fd286204ca0fed7b70bd5025600d947500b2064c36f80370dea02547f3839f08225a8c099d23f081d025600d805928ea157c2b181930dea48b404a840e80b304cc36f819300b20b32099c5510265058e1268006826704a40a5808700361b7c35e85fb0b12162ca57947f2862159a059c78315ee129c54c40878326194c12082c5010e052c1ab8600810f064c329801b28ea090416285e5010e02cc2348357142604ccb5181850dd504ce0c9801b0ca651d412086810c6902ce12080a90326194c162856301660922043c55f0326090404385630a6e534c1d495b50e21021e00d94750bca194c0c98241010e11a429c804f0ded021e00d94750bc6064c3298241058a23f42af814b0ac6534c0438095851604ca043c653048219d202cc0230eb1006e35d801b17ae158c2b0856502c6006c2af8087067a0cec19a83270dbe064c0fe9439025200e410a827700b209941408f1306f60ddca38854f056a0aba02cc08703fa058c094833b067a064ca1c803904ee3e5413c809505861944407805884f3021c0fe816302520cec19e8193287214cc01c421582c607f4094833b067a021c0c994390072085413bc307062a14ca10ac21504f9093632883170c6908561bc828283fb0cd400d834e82c7006c29c409f862e0854161401b810e006c18983a908620e1c1404059856e001a00dc537066a0cf40b1808306ae093418b855f00b20cec01c845d0886159448980870d760c9c36f8a6f03b20d8c2db8095013e05ec2cd9679019212dc132827706ee006c13e4071802217dc90080d2803753d4228822703fa195c13c801b055201c4008427981be0d0c3d3912b0df62b044d48aca84ef0e54749827907be037c1b480e0849b016419d833d12261aec36f8a6f02c6025402c833b067a020c01c855f0326158c299871104ca0aec37a4163832601640438537036e0cec19e89130d761b7c5374059810e0cf419d81930abe015c02c846500a609342b18527036e02a40c3850d125254c2043c08702c6014c13b4163810e15942af82bf0dde54940ff81630fed0afe19d80870326083413b42b79b8e5f0c42e862482c7009400f833d02c60c4c1748a2284ef021c012853902521b92043c55f04ee1594b6d808681f33c4c00340878ac609dc07c8651010e15942b0964d0ca619fc003833b067a0c0c01c40f984ee03e489a82b18aca080213bc33b067a0cd42b2827711665eba13bc313010e0cec0f8819301f20ea419e803908660fe429940878326021c2af82b11096) (q (ReplayFast.packedGroup 6 0x412a055c1330b0e01f403f80ab12ee257410983fd127a0f8482140ab8266161c03e807f015607fc49f807d00fe0ff448e83ef208502ae099858700fa01fc055821307fa246c1f490428157166c03e807f2ce20f9436486cd0d96410c1fe83ff05da410481e837f01563f82099c14d00fa01ec03f858b026605547bd81a503da25ac4f58005042e243c38294590f86274c419938f13b507b603f813302aa162c03d8f7b033a417c0a681ed12ee06b40ee90c7115e08cc1fe41ed80fe04cc0aa858b00f63dec0ce905f03da24fc0ee888704660ff448d83e9218d08ce1d990ba83db055403f813300fa07b4365967104660ec485d423380fe08ca0f6c1ed0ac6259a119c3fd123a0fbc86341ed82aa01fc03e890f2ce21f0c3df86c910661f440f688c683fb01f403f88eb11be237447a81dd2ce221fc365856f11d105560a6815511d6164c472415582aa069e0028593129105560d38155118e053403e807b00fe0f343e18799106607f410b89db271e0a9cad789d283fb069c03e807f079a1efc3e881fc842b01f403f83cd0f7e1f443e1879900f64e64909840903ba27142b7823283fb16f42c9840b12c907b6040807f03da192c32485d70cae4b4c2b18577228d07b64b79069138215bc44f41a78266162c0a68563034e08540d681ed03fa09320d6c1a5034206b210ac59d0df208520aac56302a907f603d807f03f907b64ae897700f601fc7be87bb1eee0f840fe893c82ab180c099858b029a01ec03f8bcf02aa08540f689cd047e2c9c2a184731e7e26742c18bd0847f25dc03f81a5034206740d6823f0f7616f4830423f80fe416c86081dd08e622bc2c1899c83db01f403f859d0d92252cb2f8966835b01f403d807f12ee23d44ae83e1035a24f20aac603179e04cc2c5814d00fa01ec03f8155034a06840f6823f0df209344bb88f512ba06b627489191d4248043e1822b0f3227ec9cc9563035908fe03f8605218107b6099858b0c062f3c0aa81a1029a4bf4b11415580f601fc593860f1eda05549188f7682ab01ec03f81a7049a150c0f68bd11e7d04ce2c5814d00f614c48989203030a4a0436b86d90daa05545e788c7047e04cc124824d1ee2183c7c7424d8df225dc4ae83e1127909267c98f991e9e150c23c423f829a0a4c05d81a12c4508ce43f888d05f6228a10bc07d00f601fc4b589eb000a23ac4ef890f272e4e6210ac07d010201fc4b589eb000a276c4878fa70c91084e03f807d03ff0ec482041fd87623dd20f6c07b00fe0ecc7ba41ad92e228541f28954834f259c4e683e512950536499814c8303164c4b241638f8a23ca0a6c14d00fa020403f896b13b6277c4f58931106a1f144878004829b164c03e808100fe25944d689b7135624c441a87c5026b243c4a441339ee63e6c3078f96822b236c07cc6cd2ce101e603c857301f2026e04d88d281f3281c007891501f227dc9c788350f8a3a844ac40f981f201e4387925a81f323c450380f907be01e40fa83d50e1e01ec03f800f122a04543c982a505ea07a41ae83a9115224e4194855f139651243da866f12b1045603e9205079e256207cc079250a0c4c4788a1900f24a1417a808100f601fc18f8a11054a1e4c41680bf9262281a04acea1016d01e604b800f017e01e42bb89450c6657a4463407980f2025406889eb125647dc75085630af60fbc3e089bb0cca226204ac079012a0cac2c985630af626dc44989a11042248a04ac709012903167d3893080f315ec2b1807901d902fe05f80c5001e020403f80e501a227ac00289db1d421f0c419864d271e231c4e980e98aee158c0c040e58b2a164c45d40c590a202fe05f89df0b2626b205fc3d50e121bd419997b3001e23fc05f89030b26276a05fc8ff1206158c2c9854b000a274c23f88ea812f025c4f240b7801e245204dc5971365025e2c989b2812b23fc8998058811f0fe4064401f803e0c7c386828305025f5c133944313164f1435486190c26263c0ab929d16224ebc74983d50556007200fc995063e0a0c28d828104c2023c00f97bb170a093a047c31f0502146c1878095071a0e3c0ab808f0506265438680ed012e2e1435086a3008a2294074825b2d26157204bc51b02ae03b418f8281061e02541c6838f0d061d5c27e855c812b0c7ca86843128861dac4c286a6811f1c34119851b061e265418f808f278a5eec3c6408f8502098418782830c9e093c8ae801f019204543a08afa80e302a400840598b2a22c202ac1ed022101260b68c3e80130024003855f0561002600d80590012001c2af8565013d002603880070ac200242af90f30ac2551c83684a91d7d00260048f5f00e2158429d829920e2012483984c9012a015483787e1012d01568398055094a41b202ac4432a89012600480710ac2006c0c98299009241bc2af92ff0a4e03acb1386850ca2418c163906b1d7e0b3c02a8a7f15fe41b2024c0091ebe01c42b0801b03260a642af808f0092025e29b906c811f149c15a840120d6023c75f40958152369a047c6850d3a418c16784a3174d01c600d80070abe15940e182010e0202a405b4009800e158400d80090136155c03885650a6e157c04f89a3018901c600d80588013006c00480598aca070a004c55f000e158400d85650402002404f80c513460c2c07292fe80130804041972f25f24de402993770072) (ReplayFast.packedGroup 6 0x32cc6ef81ff8d9a0fbc337912e83fb035485781fd179207fc033822b1a1a487c3d392050656377c74482031ab208ec6eb420383fa2f244cc81f52516375c3ad83df2d7107feb6e8e8883fb194474483db1b4e164c9e08dbe83df036c0aa407780ee0d7200cc019288626c20f6c1ed0e0a0374327856303a6574478a850683db080c2c441d3818216e20e8c1d10221072e3c288ca838b07142b98070838b292c70841ad8782007a0d3d1f129d106962b5800481631184058419984d253c45e8978a80631784355803126c5065e62083ef1821016602c91c883230164a75418180b249820bcc0592bd9058e02c83dc82ab01648e7414d80b2226a0a1c0590fc504d602c8716826701643a3411580b246aa07cce0717b20a1c68c40e58bc21b74a2180e504d2598ca4e8481048d03a6749817900fd0396adc84b12a090316acb9026816f050c31140b382c64c1a057d45f0dde5402055c1cb223d026e14e82a12121025e38483d30626299456f825f05010206366906480ff0974550848900fb01f4540870f03ea01fc06e8acd24b62b3c945800f01be2904564807d150222ac070832b0ada0f7c4d8801880ff02040858abf00fa2a045508ac9001e037c455928b00fe05ec07083b514820c240cb928480ff01f45408abf00fe003c42d894d0b1e162c22485710b8a06f4059863903de15645664081957e020403e8a810ab22b342b886390379020603e8a8107aa07d40d8817b15922afc550800f01be29041da81c480ff089c00780df010220943d8807e8103020455f8ac9044e503c550845700822a4a04ac2450d8d013602c804c8103089c04a80810f5a1e9c3cc9205038a01f4540870f012e0f4ca694097801e037c1958ac900fa2a04520844f05460f3cb5c82a705ea0f7c0c8928514610206113800f01010256113800f01be4adc03e8a81012a0f4c329807d046e2a0204ac1c5001e037c52087c10f2e2b24113807d15020cac15196b9050e0bd41ef82a7250a02ba040c0df00ff487c070407d959e071400780df00fa29041e8807f159a02040f7823b15910206455810280ff29041f2800f01be0cac2b68ac880fb01f41e8854104b901f61e883e5159a003c06f800707b62aac3658ac9041e01ee50080798a32583202cc0a900f2016404d80b680b3016404080b7015616544754059812e15ec05580b700fe01642ca889880b302ac007809500f60164088407b816e074c055809700fa01ec08781990ee24594a2a859513be53d4495407f815602dc03d807f27321e643ea85950a0a226205fd17f247902de04b8573012a02da040c081017e165c4db40bf8102025446b40b781ca22fa055c573012d020604b80b7017e02042ca80aa810302dc05f80790102031407c859501d103e603e807f12aa243c4b840e980fa01fc074890f12d6225447d40e991f2225400240c5810202dc05f8ea10b2e2522040c0b7017e025c040807f0f8620cc9c7864d118e045407c80c512aa03a44a84115af0627cc2ca889513a503e604a891100b2243406e8110818b025c06285950ae6274a062c07d00fe194ca808227240102fe04a807d010201fc45a88c9119a03e432887c310664e3c32688c5118e5404bc18227240222c205bc095010201fc05b85951192031407c40b7810201fc05b8931106a1f1405f859701f3025403c807d00fe22d448788b6817f02fc03c8964817f020403f8931106a1f1403e8134816f025c055c57313b5026e2cb8964812f026c04ac0950f26481403c80ab12e601f403f8a19121e256204ac0ab012a23c404b807912e601ec03f9399142203744fb8e85016d025605589590156025c04a8a1900fe1f0c419818915ce020421580bf1421025e04b80ab80f215cc0c080f90156053408a83b100fa020403d807f1f0e413485b920321d20f940d6411581f21b64055814d010201ec03f8005022a0f7c09983b11f0e42dc0ce853120e20e5c20382212af6434a099c07d01020ec4826411580fa020403f8115208a480c8274115810201fc08a9203076242da08ac08100f63e44874819d076641f40ee80e081f3069c0a680ab01f20ff403e808100f601fc08a88f5127a0f84b9a904f1f221f0c0d2879910664e6450a870528b227ec9c78a0a822b053405580f907fa01f4040807f121e0f943e290c310de5d0437f86bf250103e603e893f12ee24741f7921b0f8a21bcba0917c815701f4099859b02aa07b4055893f123a486c91b8f368157003c0f681550266166c03e807f015623e407c88f681570534099859b02aa07b408a83fd0156161c03e81fd000a246c1f48fb7209607741e1888683fb01f403d807f2ce20f9490086c90d9a3d5c113822b118e3a7ca80892c822b01f403f811511b907b60aa81330b36053403e800f030207b446e88d903fa5e820c0c18112d507b60a681ed29ea085a0f6c155029a02ac29881330b0e01f40f687d110ce53d40ff895505f61024ad883df110e0ecc1b69049044255ea0ffc3e50eba08520f6c07d00f601fc3ca87bf2732243ca7a895482ab053405581330b0e27ac4bb88f512ba05540f687d10f7e3a8448c96b107b20e9a0f6c9eb00f601fca7a8a1505f64e64ad88793115e48147528ea1123105564ae88f512ee01f403d807f07fa24f41f097351eae1f0c74f8799273228543828439206e0774457807d0786))) (q (ReplayFast.packedGroup 6 0x1f2a0fdcb97198902567398d4918fe39845fe80951ce10756773906102ba402204ac5db244e1eb43cc822b0129070602686c6837b0efc32780dd278a1c340fd831f09e659048d18852836b54941eb41ad863600b20cbc46108d2230a0c7c65b109905f619483e90e4105c611381b482df18bc06c416d897e13520b5c45701b1053636683ef1e6e012490d86fd03aa0dc209dc63300590486285802c81b315c4016407b8f4e1ea489587d123fa1bf2037c0db037e0452035c6330c7a0042033cd491a8a196c6a140498d960fbc8b5402d82fa01ec016806b00de01240338d530ac615ec4c680d1801e03b2035c06700d601bc02483ad0af625840e0406b81a201ba033c02d00d6019c024806f0af603444a381c080cf01bc0248067044e0ec41b280d880cf00b490f87a90fa201ac037804900ce15ec06881bd22f6267c0e0406780de00b46dc8203024230f40334121930601bc02485ed0af60702068c5ed001e0d9c024816702da2402037c04901b257a48e297df009247bc0a6806f1676003c06892e7042d01be024856323de01240a6800f01a20ca4090818912fa0364101867900b21ea403794e929ba019a02cc3e90f6a1f444339161289204ec2048ec326be0b6c06d85a500b101be8f78049029a003c0688121039a1ea43df94ed177e0f6c0378004824305348f783e901b2012420587d10fa61ea43db800f01a20ca4a7493bf22c2089c128816b0ac60484033416b809253b45df80070af6087c33c414da3de083c0de81dd1f6e16740b8867881b300b403540d58a7e0532016c02d01b20124384820322662d1c2ca80d481b300b406c820300925f7c9db83db1b5103660b5802d001e31041b3804929ea03620b5c02d196a2f2cbef802d001e31046ad804902d6019c0f685810f7a15a40de82fb0cf2197491a8d0e82d70124a7687a70af61ecc2b481bd0cba05bc687402d805a05ac00781ad180100b610a816b005a080c024821103da1ef432f88e30102219c434886f001e1efc3db87d71706065c9098241297e063c1ed8ae884230fbc197816b005a1b240248067042205c433c800f0af62e0c0de80c30272195c1b89651283d05c62b1804882d700b4024816b042a08cc0f680670af606f43b685d907de0ca4364892702721ed439391670f521efc3c7886f0b4e53a4a2a93070a6a507c11482d70cc605c2119c16b042a0fbc3de88e310d21edc02485630cf2249c10bc57b0379085601680490f9243b48f483db04064edc024416b809208543de8319005a08543de816b00921b24a7a857b0d8a030c0de8c950cba195cb06941f070a07344338b0107b619ba0b5c33100910366108816c80f3197c3648078805b03640b587bd005a0856315816c81b3003c0b587bd0cbe1b240248c110426158c33c80d92b9615cc08840d990ce20bc2cf80d884270becb6c41ad80921c1c844416b805a012400794f5180205ac1958c8282d70124a7a800f0af606f40d68c95053207b403385d318020d0c3d3912b0ac615cc33c8ca91aea4882016c16b005a019c108800f06ce1b24024857b037a06b461094ed06521e9c89587b30ac619e453a857306e6353c3038f2e82d700b4033800f053201241f4857b037a05ac9af928710ce21a40ee87a90f6e53b4084856902de30420b5c00f009200b4033862b0f7a1c141f486c90406195c30386a105ea10243e887d30f521edca76971d182100b6364804903da1ef432f816b05f600b20b5c04903da1ef4109872710de238c0b58cf2842701240cb816b041e06f43b6832906ce1974a24420f8af601220cbc049001e080c6108709032e30442b186f50cf20f5449382170749036606c8d54840705f4007908902d6083c37980490426019cab187bd0dde534c10a82330b2608dc5e28bbf0ad215d40b68679040606f211bc2150de6084c03380492ac61ef417d816d2a1215cc74b4233842a1bcc377821300ce534c02495630f7a368c5de82fb2a1205b210ac6f30092084c03395630f7a1bbca698bcb1bb20bec10a97c11a1d085e2c081bc842b05b4109c213042a2f2c10b8cb529da1e9c902816b1ab637647e38d0e842f1bbc10b421582d608546a5821504262ef41158da3047633fa03cc3e500f258ea10bc83f00910856109816b009208543de94f50b2615ec0de85630cf205f45df8d4f195208ac8f94215842a164c3778049107e084c024879105f608ac9509301190508562c9816b009215cc6a7421382fa3a5c0be97df02fa084c10a8d9d0de60124bd987bd0ac619e412b857b10de06f43eb81dd242647a210ac2130bda05f42c989830de60124bd987bd0682158c33c857b037a080c65483b10281080e09c8202842705ac107c17d2389080eae19651277d05f62b9804882d705f410187bd009257a41e08885055a51bc36b816b0af619e40be81bd02a64aaa101c0492bd207f61e0851a82fb0eb402440d58ae6370203dc00f21110126054804880df0f9430d404981aa01246ef806700de35640fe87bd00f62f240be822b049501ee6ef9279168a001c33c86cb07b607f40378d590f7a34341388dd70cb601ea024c5ed1b4e0d042c98dbf0aea157c0de86791a1a377c948804880df3a248578117187e34340fa870f03fa375c1018ddf00de18445e4406f86561ef4037856c8407375c08b8c3f1a1a07d40fe87bd07aa) (q (ReplayFast.packedGroup 6 0x44ac87e8071062a004c18c802d0a161a3c0078657109a559413c8329296a45842cd808e86330c54009810f02d209ec0d7801104fe096417d84090f9e44ac87e8071001e230442682272542085a18ac16904f60ac42c98277061f18e406c41af802209fc08783e5042d05a60b48259042e0ac413881030026004413f810f0b2609dc2af826d0d960eac1f2832b045601243909207021607340bd8571035d02a603a8070808702a402140138152004a073c0a901cd0256054809480cf02a403340f9815203e2185c0a92d1509ae054826a81d302a4074407f815201fa056c0a90159049e0548126812302a404843098152207a077c0a901dd034e05480d2814b02a4052412581520492183c0a914590c1605496a0860702a439e42ff81521d2217bc0a92c250bce054850c843302a410c42f181523d2a175c0a915cd0a36054828c85d302a432c42e781525a1a172c0a92cd50b8e05489b485bf02a448b42dd8152233a16dc0a911d90b6605489e685ab02a450642d3815225d2167c0a914350b360548e2a859302a466442c78152348a162c0a91c2d0b0e0548c58857f02a467e42bd815235fa15dc0a91b2d0ae60548cc0856f02a462742b58152379a158c0a91c0d0abe0548d66855702a470442a9815237ba153c0a916a10a960548b7c854702a457242a181522dea14bc0a9185d0a2e0548c1c850702a4605427f8152365213dc0a91cdd09e60548cea84ef02a4722427181522822136c0a91c510996054864084c302a4650425f81522fea12ec0a917cd096e0548bb884b302a45fc424d81522ff2125c0a91c9109260548cd4848b02a46cc423f815239ca11cc0a91c1908de0548d48846702a471742238152393210fc0a919e1085e0548d42842b02a468c420b81522eb20ffc0a91a8907de0548c9283bf02a44ad41d9815231fa0ebc0a9166906ae0548b20831f02a45c0417f81522f7a0a6c0a91719043e0548e7081e702a457c408d81522d6a045c0a916190046054801102d2006441440118152350c5fc800f109a0044009822b011603cc2b8921f0f5a1e645bd8e070aea0e0c4a1808d00fe0d3c16c82f5021e177c7de40f381522622045c0a901160f7c10a83a9043a20a2045c0a9011607d4414408b815220a405483d50312003c4268bf90022004c1158d43065639c42dd870f0cde487c3da88670f4e022c90282f503d20d741d4807f029a33aa008c0a91a86003c426816901e607d406e8e6f02fe33ac10a8e710d9a0f54195866f0f6a219c1b790fd22fa06ac12880110b36195c2f091b921025afc2c4417f815203cc06e8e6f02d207d41ea8d43001e21347388a09031e0f7c337886721fa05fa0c7c0f310fa05a20bfc6ab002105a6054836082bb18bc01640f3815220a2064c0a918fe063c03640b581521434512408f84a20c1203ed6e50205017e24a86bc8087018449a8a1713c2271c4a0895680332f042b881f50e1e18441899285134a07d4387861106264a148d18541005a30341e081f50e1e1844054801307aa003c189928507be001c00c807d289a017c22b975f0a56454c06482ed00860aec529405f9bce34646608239189d010e00780190a6e042c8dc8c0d078207d438786110152004c03e802d000e0f54189928502d20f7c0ef804300ce06cc0bd93b50c7201b2021c0a9005a14e40ef805f0b1e5e1c0fb8ad7016a15240ae868b1e110066387861e802754f400c80131cc234e4003808e8027398470f80431a721b2c00c8d89001e31b41f2832b00261bfc433886f0f7e1f5c1e5840b039a085a009c00f18da0cac00c8d8907ca06242d380130f521efc1a283432cb60f2c079804b041605fc3b4877d045e0a6404740138b3600646c483e5001e31b43e8840b039a3f3c9da810b0ae214e42c585891896004a021ce1f003236240078c6d1c6e47d40ec92210b3a337c43383291f6e1efc0e68d39042e0f2a00cc00f03ae1014021821f0031010e0ff81d6803336240218c6d19be0ca40fa870f00fe088c1a2810b0a72294c94583370031088e66f832903ea1c3c3d387b30abe4a2c70f89c30031087e2028043084507fe69c821f03fe398210fc85f1cb9010e6c48c251b1234ac6c4821f1cba010c69c421f8d0a19520ffce5907aa07d40078c6d03fe309466f408fac0e2fbc6c496971c6e15c42af8e1f0d96003c6368049021614e4b9792f9011e05ec60f9207017e073414d80132ce2014c2cd8362811f15c49ec81ae80934ed4913817b0f4e1ca42c5404383ea396473083d513f2157c70f821f03ea2fbc4fc8049237216cc3ad80c9011e337c0218223002101260fa83d513f2147428f875b011e045c1ef8cdf18da19bc19787b515b2012455f421f817a04dc1d488bc83b347d471b8e1f244221bc3eb81d922f62afa0ecce3723ea387c910886f0fae219c3df8ea518da102c0e68d39042e3ed2009cd3902f609640db8d8907b20f6c6368bef0026397417d8e61017f02fc7da4013836e0f6c12c83d91cc22fbc6368d891a7205ecb4b90db1f6a1efc3e8840905ea0a6c15096970d4e004c3dd8f76835f07640d742179a721ea4913810b02f606bc10b8abf03ba38dc2b881d8842f34e43d4922708421da4079921f00961d440c48157022508566758d4307de39c2108c3af07ae09f2107c20f1aba15cc2c98d6a841f02a46b942038da6) (ReplayFast.packedGroup 6 0xcc0a8c571012500ce01694432e5e29fc42494bd02a201240498575003200ca0a8c02d004229fca21972f109252f4007806d00260bdc4c0832908a2083205cc0930067070c019409380420bfa004c55900110086024802d04125d2c010826903fa0ebcba9855f095d008625a8209005a024c05c802102a102e609480210abe15941d181c3259203a2049c0530252008418f83d515b2294c1d781b70b0a02e40c692c901261572104d443096a00b4104826704d208c436d8211006a11140a8831f15b22c6c05c415186b60ff417581510aea0d620a8c07f02a2070c42042eb81261622118c02d041209a425a800f288657c4108c10308d50826a21810314fe07f6a218103005a188c32b86990d2a1a448998a77002600442ed84510422274435f86dd281e0d6c40e912b105a191c37e82e4832b05ec2c74183801e022c10b8342805b12d401680ed032a0c54034d6dd009100b625a802c80b316741f48182805b0c44382856303da08241b381950a021144007857b03fa01a4175802d154e2b0411880df14f62abc194859d10f2578ca5a8251295900b60168c2918de044462a83e92aa606bc09c876f10d100b63688329005a083c7078e2107d207743498607250d00b60d7802d1b1638e48c98d3a805b04e419483191aee273c1f492e7277e01643b787b90f521f4c3f680550816057c016431982720ca41b38baf13c50bae0e28e551c62319c55d8d830b3a0ca409c979280d305740e280691b222b1472081dba3263502034c0691af2044455892e702722d849318a770f0d01a62ce81db00d2170c40b88150f5244ac7618a7d05d6515459741db8b3a0d9c53b855b2442219c43687a91032170c0ed8329253e53b451f431588c6149a104c31529ea07f40ca82090af60c6c2b181ed0632326c6708cc514be077438a8c8a86330c64104431b83da333418cc4b502b908260ca8209032a15dca7a8526862b06542bb85268623065417fc4b50a4d0bae0078c2a85bf297c0ae8a60851b45b41f4807a832b5d2cb5640ed80e2057400940338ae6157c29b85cf0aea01fc74980ed00e20654010802502a21b7401941958ae6510c2af85750b9e14dc03f8e9301da01c4ba9814508d63fd42238151125e0e2cb744145828a054a076c55f0aea173c29b857300fe3a4c5e897530276057400980dd08d20b340079771035e0a347e640338abe15d42e785370ae601fc7499753006603b4010814e81db510c01c81050d7a1784bbe4033806606540a840c9819203b2132c49704c900b6256802c85bb11bc01642b188e200b2151c49f00590a8624e802c853f1284016427b895600b213bc4a3005909c6252802c8427126c01641d7895200b20e5c50f005906be239802c835718e4016418f80320d520b7c1ed2db90426277933a803f003c00f410383da040a079c0c1123d036609380d904da01b206cc12701b209ec15b81c90516194c0ec80dd0ae201b4016855f058615d403f9291050618cc61e807081db0c14008806d051607641d0828301e603b403882972b5220cc435941f07be0ea402482b7043a164c08440f3851600440ec80f3021e0422079c06d05be03b414b86ab0752004c02e8d13009103b610983e50d5a15b2046c32f07de0f22045c3a915b2007c03f406b8a82001a026c3e5051501260248597001e0adc0c7878904e201340e582ae809b003c026944302de03b43c4404d8092165c00782b7031e1e2415c8271251e1e9ca2a81ae8093003c07981ab0116075c035804d04ee063c0b7808d0d96510c3c482710092042c29c8571028a09fe016827b8c72004a0ebc1ab0116510c0c7816f0f1209c41f281d701db15d407641ab82de02340c787890aea01fc94881aa80b30fa43e88059081509e606e8013045605ac106c9a9002101363c481e505460374009800f01e608ac15382dd002205aca2b804d035505be2af878880d71e240b780dd04ee15c4035802c8137083404d8f7905363dfa04dc09b053d05be038801302de1e2213bc2a50b2e0aaa0c7c18f0b2e08e2138c2150b2e06aa136c8950ab207942cb8239056e0abc10a81cb87ca072a12cc4570059085e195832903ed05ce0b98214833f09742c9819e841b42447b5829d21250796175842a83270adc115819e80fb14240164007800e199c03e80b3027e023e33380070166023c333800701660f6c093830302d305a40b8c593049105a61ad81890652010c2c98005226e0734337805881670d6c11c82b705520abc10a82b505721674af1869f02e202ca03ec07d024d043e2c982b680fb0c0c33383db021e090c03e82a9042a0f943ae85190e2901f6328807d0022199c08786cb07b6090c4688593000a1e140f283e500e2012436e8e75021614e48b8820d02f62124b70812c827f164c15e410f800e02a615a808f8b260b1203ec13f07ce0f6c03e4011811e05a4054801107ce09ea008c08f02d2194c0088685021e09b42af81930621043e05482a1002209fc08786cb04b2085c1f286ff10de0cb41d542598a760bfc1d5810f002209fc10b83e501520a840e5c385035f15d403f40a982d2023c13881cb04f6004492d87110ae200b431980a882d30ac4047859705d605a413d86510b264f0413b41698b2609dc34285711b89023e1588259002209fc0b4827b05f6043c0d784090fa61f543e787b70e46)))) (q (q (ReplayFast.packedGroup 6 0x260405ac24904ae0b22054c0090466086429e902e813f00cc04f83028143164c11c409f85d201c400885dd2a2e219c4178647050a212c009803300e2026e3158308812700cc17482ad077e15e405a4083801202a203ac6b5042901a6086815480af4af402f404f80120ad48c98040808b496c024403f853e2c747e6402d84ee0a8c77b40238012034200fc6bb0d72188427e8dc6803308ac12e40098ac6157c00f80130ac206ac18485630abe007c2b080190012008c007819f002600b40088171007e08ac0e4403fa81e20943d894ed03b2024c145402d85720854007832f056e064c10640238026114412c82b90472003c15b85390216085407c83ef1105007e2b2880f0032158c01681c30ac2007c2af802305e601fc293803f0246510c2148117008a013c03886db0bc22154ade80752932371c2ae827304ce13fc43d829111ce000c135404f8ac2157c0118563009d00fe00c8551007d011674e82771fb100feb57858a805b158c03f8561003e157c01182f30a4e0a2477b82770aaa43ea011c5630ac201a200fc5610ac600642b2801f0a6e193c8cd80dd2dba3e8c45c81c30402027c022906d267a09c401f401f8ac600b42b0801f0232157ca218953004601c4027c13b061101160e18201013e41b483782a11d7d00fe0e18201013e41ca016c563077a0122011c0190db62154080914906a60cfa00fc5630091006e0088283029a076414580d3002900662b1856500ae008c231801100fe00b436f801b00320ea400f809b062a0bcc85c83070d560ba401f4023804601fc016800f0106007c29c812f04de00b41d4855f00ae1584022804e813737b41108294810700b41d4856100ae05bc2af80452aca013e17480b4808b0ea41568743008a1aaa011c5610142020c2af801b00ae013c011829508d200b429382f30752026c85c94911d0e03e2050ca4300ad00b601680a102520122050c02d0107015c2348538805b015c36f801b0ac21594041855f00920624b6e85392c7a149c179819701425b6cb26835727da052c96f8011250219f475a802d04ee190a050c0570aca020c2af80492c7a14e42b096dd05e6149c03f83570296048a041c0830232012204dd0f51dee0a8487d408380ae15842b2800f025e5b74085855f0022006c2b2807f0ac2015c00786df0106149c17994430612164c15e825d00aa001494083570f5a0a1c865879909a64e6202bc00f0ac6158402b405b80220534145829705ce0764069805a80af012402b8129288603b459882691e2627a2041c2b7042a0aa415781dd1f5a08e200fc3a9003d015e02b85630a7211442af8083002604440028095845601b2041c56300ae14e4228810f002608ac2c9821500db0cac10640578ac6157c00d819e808f0adc0c98342808b020c0448e8705c500fe1d480710bba003c15680b50276015c00c806d081a028412f40338aea00660198019008e00fc0f483a9250a46e48d189a501e9006601f81e907524a1402391b90032003c06e851d08060bb413e80450afd00662b98019009101de164817f046604f416340478ae6003c01f859b00ee0ea40248057250a0f7c8d1818f02f6011c0ec82831fee0a2a023c047276a1e9c11b8de903ed01de01f857303d20122023c217068900fe2b9803f01720c34024821d00ee100a01fc55f007e02e404d831d06260c7c007857300fe015c38785710baa14ac06080f301a2011c4d286271d26210441e89690de614dc37c946d012902e604d82750852510c186870f136203cc31184fb108d02de064814c813715cc03885710276026a050c6c703fd026e18f831304be003c036807100ae07fc00882e90bba1b1a049d143027901de3878077289a0ea40f489b10b6a034202bc10b0ae6015c02485730abe07d41ea857503622f440744087810e421c13b8ec6810f0a8c13d8ec480af042c29c810b0066294c02980190e1e44cc9ef91df250a02ec8f5405184f60a8c06b403f83ea00ce2b98048805b3f64788902b007e03c40ad81130ea61cc48e082fd210e4384b6d913c803b510c0b3801d2886178436a846108d2118c010857b2bd201d410080a10ac6079c13180390d7a0404082802d0dde54041fe87eb1d2608f401790ea805b01d436a81e7288614c41318039020a041c2f081012bd20804a2f87eb04ea00b4246955f09ae303c7ef80331cfa000c13d8f2115e2060404382d721c500ce100811f171e419c7d58ae2805b0804016803315ba2b4c5688adb15aa464c50e401d80ea178436a86bd00ae178436a84612886024c37786f12a022d7c00e810700a1024eaf4857b0daa1184231856310c212340f386f32c9a52540c640578daa1184234846328864b6ca4e95bd007214dc2b18a73020e572437986f110c100ce73e82770135008601085730ac63c54ba58588805b3a3413b8e7e804300b4010809300661194234805700a6157c0099753001e06ac166806d0aea01fc05b825104d2260405c832914a6080c152899b0f6902dea2180b7075d00ce019802d0bc21184a2189e9006600b403a962d08c611840499443028a03ac0fc80390aea054405c41f9846a122a0a2c0210066118c01680752c5a17842308093288614ac27784f30c46526413180390aea05140fc815100fe0d6c0e186e683f3024cb1682b302a307e40244033802600cc0a881aa8067) (q (ReplayFast.packedGroup 6 0xce007806a803700cc13680410036005405280330022013c02180ec809f010400d8013047208dc12c848680870054052835b07be00c400483e5042a09e4193819927de216a020c015001e00c400980090aea01fc021804103b20b0c06c814d0d960044182805b007a463c03882830cae1b74134862302ca1d2a020c0410472010c1958033009206240f2827904990106021832b006601240c4800900820ad40f2827902fd01060218033009215d4018804d00fe1a1401180130a82011c11582db009e05ec7da87bf0081013e365858b00ba166c433886910de1ea440387d7244e3ff42a64047809e481a021c0330092003c38580310026002411b82c7042a0a2c36582590a82082c11595fd0fa61fec41888690816102437f81cd0b3617542c485010972135414e9385002100ce0078047008600ca023d1190025010e021804700620f94009800904fe0b3417b90db009f57f40bd886900b9011e17880128087004c024857500fe00cc17880d900620f6c14c800904fe0b3416a804d00820f943df866f1f6a05ec9ec40418d960f943e8886724261bf437f80db039e0b442d28114806702040094031809200cc2b88013002a00c401981ab0a820aea019c015048500c600a82af027e00541578013001e0a5c2b88259002a0afc04a825a804700540118053008600cc1a080490012010402382af01660aa415c804f0061011e01183030082011c024804307b6005401980090b2605a415e40418092010c01180330682001c23680490086008c034804102ae0f6c00a96e5001201e413486dd297a4d446e38b310f763ffa03cc0230066012400a804307b6090c0298071060601e41844083a76a0f9418140698046010c01983410092001c018c0230061011e04180238aea011c011801500120d6c1fe821903860582011c009008615d402380690ae20494009853908a200cc029832b004602060d5823e80d3002402480430aea011c11982cf002a091403f80530066062423680130216489c3d387b314ce087c0f2823f0c5601c402fcb312979011e03f80430092004c02380150312079418782ba808f014c024804300660624009800903ca15c402381ab0599011e1f2804680a701b40098049008606240b981e505e1010e00a80490066004c0048043045601a411b82c703be01b40d78071010215d403f80890dba022c0b581b501221ac419385f327de017c412846b10b61ec4940805317a2536c04c923f03310246115820c811701a410a4089802a0afc00481f701de498a040c06902e501b62b8817280d301a403680778ae20c0a036c0330656004c021822b0022084c4d440698066004c021822b00ca010c0348033002608ac00a806d04b20aba034c033002608ac00a8065055e164c2b882bc80cb08ec008405d8d9625b437f4043802a00cc0098009014a096c105817f049a010c12e857500fe15c4023c04d0d96019415882dd008e1bfc37e859b0b4e0b442c5817b21b6307c9da8229045a036c034404d90ea3f3c05f404790ce21bc3d487bf0fae487c9139307120e484c114804b021a0b2c0dc81ee80870cac1a0875d10ce1ea42c98046806700cc00780d9029900ce00781270ae2002416181af00e2004c093857500fe07641458015052e0f9400482c308da004402e86b50cae4d441414023af6e089c106401b802a003c0ec804d052d005601980230036003c00480430af201fc00a8011016e085c03b810b0a721144231801313520244115820b02fe09744dc824c80eb00240cd81f10b1601d42c7401580860204085853908ba1144024800f01b20f54a2980151df2004c0118217256a004442d8185007226a411383130915020600d8023001e03640088077842e0024184830302e60d1432d87a700ee44ac05a40438086012203bc009010205ec2a54075a30e0a3a021c023084602a2018c27f0611008ea2180230062002437780d10c3e0122018c01b0046002400a865501ca00c2011c01b00460bcc00480750112010a03ac01b00460bcc004858903a6010e2bc80d080470ea400a86dd0036002403a80230b12461c2dc84ff00225c245514023802a0ea402186dd00120224011857904d24abc03b95a50b1501debf981870a72312c43940759cea1b7400485271e2a2d740a385890b1603fc04484ed13ea4e8c9ac948128522cc421884b300be0e1cb7440578a721b7402b86e48087006c00a80092e1a00c200dc0490036003c004801101162b6403f804304720ad403a82b880872b6403f8559001e022c0048043026e02b40a98093002600442ed8015013e006c3428603039208ac0c182170f5a1e9c4d48823240a1c64132845908aa1abc03b8535104e04a40b8813523be04e410384d3049e3cf204fc04900122b642c24093802a0024b878979037a161200dc559033d005601980150ab2067c04980130066003c00a855900e200442ee800900920c0c04586630086006c0e08172812700545c297bb011b040c0244015811a00cc049809f05d201c400885dd00120b64111825d01a2092400a8004811b00cc049809f00220024a2183090606164c06880f9042a023415c40a98012161204fc00f01b20ba41568093006600440388009013e166c2c58589010a2f3c06885dd0012166c2c484b90c8a20cc43588310b162f440658217106e02a4a8f830b07de) (ReplayFast.packedGroup 6 0x2ac94f8de480db03ac036404f801e149c0628038808700cc01880270036003c088804f015a02bc0d5804300e102be0138031015d02b601880270036013c05680af83563332056c031013a02ac01880270036003c08880198d9a0ca408580090a7200d400c813902b201ec0be83e9044e28bc34940198032404a027c009006202746698ab51c2a013c09c8077201d02ae01980270a4e08f401c40a9803602960e3865f2281013e02783e919a5028601b801a8047008c7848277222d000e0f68002813f02bc001401380260e8a01dc0130075027607180028137004c0674099a8be000a04bc013044902568c280028127004c91f40918186000a047c83f000500be009802e811b004cb26408b8dd2000a044c6d90005020e36b800281031b54001407f8026361203dc013041d01e60098d6480ef004c1fe40758026361a038c0131aed01b6009832480d7004c53d4069802629e2033c013150501960098d9280bf004c53e405b8dda000a02bc013176d014e0098c98809f004c6be40498026328a023c0131b2101160098d8080871b34146404180262c5a01ec013084900e60018577007200d401690fa807343d40eb8ef6806f072cb29403580120e743a5401b8026000c6c0801b0e0a07b471c815d1c821b5441f800f2b8a391c66b81111572002470c813924fe2da4002803d14ee2fa2019c57b0005006e007801b1c7206ac725401b96a6044472589ed00360ce4019803517d217f47238227034900d64f681a28067004c6c089ed05f6068c5f4401b9c9604ec00d8e40806315cc00140278aee000a012c3b10005007636486cb0389004e00183c10025006e00181ed0039004e0098003003615dc08b857b075a0f04af4946f0d6e00940138033114a00c2019c00300660eb492c40338006009c012946f0d6e57a41e083ad003615dc08b857b0e1210d437980318a7217e408e85ef05c1009e001801b0af615cc8f380030af6006c2b98b072bd20f041d68a64804b000caf483c1075a025a00dc0030782006a011c1d704263c4200fc27b04e20a8c782401b80061c241ea83ad0c4e000c00d85390ae601d200dc0030782004e00185730aee0eb4a32851b0a4e0024b0f801b005a004a00dcef300330084016401780060074a36401595622b142ce81c4802709ec87d40118426075c7794007800615dc0f685268007003c0248007002e037400a800305760abca2185710021000e009804900320f9400183db002e036400a80070ca6002400d857502f62f4403f97a1276a04b40ac815f24063ab200dc017000e000c329858b0b8e44d200cc007002e510c2b880dd03fe004410a4017a886001c04680150e22000c022800680270124050800704720b3c1118571020608fc008c1210aea01fc003800324b60f6c329800908a6171c2e896bd0b16254c5e88bd70a6e048a001c00f002a000c157801500060b4c003808d00060054122829704b6002400382bb0b260af42b882bf0656004414380fd04c204ec038959d08364fbc36e82690bc2089c00f958f2402451c0ca40038092004c0039443002e06144a99737002e05ec0039443020602dc00180230036042c00c401b8a7206dcac1801a8047005400394430206000c00b80130012066c0ce853908c6161475481eb0036031c33b401b801255bc2dc85888007000c37a85d12886001c00b818512a6000c00980b10bfe1bd400d81b70b8e4d4c2c480bd0985006e00980072886005c0c2895305dd000e00480170aea2f4403f801502f6001ca218103016e004c00d81cd03e617240cd819d0b125b3426180c705260c94001824d2f42082a00dc017003606dc29b80070026510c00b81850a59006e004857517a201fc0c28013000e510c00a81a11d2614e4b6681c308d200e49ef827d04364f1a00bc0110026001ca218103002a00242c5858f10b6166c25c94910982566401b8035004a02c400b8295029e1bcca15807f03664cbc04e95d126ce15c40d681c3031601c4174951b05ca0752009c00700265b3408582272886040c00880b706921eb4391801b004e008c10a81ff00ce0bec090868e804f0054004817f04be093405286cb00f5008e195828700ca02ac11f401b8ae2067c181806502e50066041817280273b240039443048d001e02480130046150400c800707b615e400a80090c7e0e64095802706963d1c8d34013803215c40cf80190ae2004c0078126802700c400d8019002608ac032806c8047008c00d8019006200242bc807f0066010c020825d035205fa020c0230066010c00d80310026003c02081c904560192021c5710031008e00a801b00320124a21857907b600cc02185710612004432d8047009e008c3dd93508047006c008865b00620f9403f8023002a0024889936711de081480e907b02b2017c7ea404f890212c402b4047803600c41f2801500fe002405683fd0386054cb06900f03ba039a021c0190ae201c404d8012806701b400c401b80ee006600d83030092006402180130036002401982c5000a003c0238110806700cc007859300820852019c593001e004c0d5801b000e0aaa00cc0ed002606ac00d8031044e006415482ab001e16540c982a72f6e023a00cc0130356006c02485930496003c01980190221010e00d83030062006c1f28172808300c41f2801300120ad415b8193008d))) (q (ReplayFast.packedGroup 6 0x2e00787ef2611000e29c80350005001e00480330016001c01780110a6e054c001c003003a048a003c00100ee001c043400b80121d2a003c0050b7e00648884005a21e09dc7804003810e01441604001800200c404b4001800200c400540018012003c003807b000600040188e19004a0442000c009000e0714018800f00f600146618e19022247dc70795ef00020334a0f960d1f66004c437832d0019002e004800700f6386466195ef001e044470a8029004628047094007804e001c0188005001e006c08880210a064ed4913817b0f4e44ac02e40078062005c0048007001e00f40058110802f00c40f180310056002eb1f80050066009c00d86cb005a013417a802700360d04002858b02f6005c60f89070f821f143db886f0dfa1bfc32b84eb001606fc35181912e3a1a24669402d80a601a4a24858b12761ed2015c59b2c7e00ac022805322ce04e4019806880570014b1f859b068201dc01586cb009a1bfc433886f0f521f5c19681d100aa102c025810b01b62a1c29c91670066009c9778e8b14ba0144810402b804e006a014c033001200c4abf8aa4804b00940188091062e195c01483e906520fd452a82271b6900a60048484804b00cc01880030012009452d8cc303f60774b338c86804b00c4019800300120fa40148aa71c1e008c8bd8ec30fa2009468f402987d200cc004802910ce008c3d494ed147500a604083e90d9a009c00486fd1d86195c2cd8589228e5f0c1db809a804b166c3df928d1f69002e0138001002a197c005866319d1002e00180150002198c0ae8cda8003000433183aa80030004013815c8003198c000807f0002197c331800a8003198c32f86030002000c0198025158e016401880a4804b000c0048e26800300041948663005245840128d3480530fa4194866b0cda1b24306802b0f821efc8b287b70fa24efc2059229005100ae364866d0cd60004031860d005600cc01b80e12ede00b414d94b4806f0fa433180231d8634d4016c59b251a486a015c329068605f493195e326021e9c0df82f90e3203ec29f814303ba05e2014c3e906521f043e287bf22ca20dc43787d122da03dc761840b01aa1022012c7b50f6e1ea43df87d3034d0006331865f0cae000400580750122015a005c00300c90006194865f0cda1b241f4802500c2000400580a31692498c3db822f0fa61df40ba8408804b197c1f483290cd619b436480250c0e4582012c7270f6e21bc3e986ff081601bc20440238652219c434886f0f521edc3eb83451ffa4efa003c177000d007e0458006803b0a8c13d8e9a80330a8c13b8f18802f044404b92070009005601280068027094c1688a54801b17640098229045a036c00a822b07d20ca4366801700c600345a48a550f6a197c33187f906022f343ce87a50f4617c40ae87f1100616f42cc92bb02d9005e06d8013037e0ca408a81331f821de42de886710d207843d487b7102500560df83290d9a13ac2d0935f10ce21a43d488450f6e45b49df815902c61ddc3a640138bb20fa419486cd2bc63b0c43c91670bea3edc114822b045a219c12981bb01b61ea48b6922902c61e7c9624011803e008a003c0310066004400382692fae024c0088089072a0e5c05381490055001e00480330026000c00b802700e2009c0098003006e005400b8019004e004c0018007007201f403c81a92429006600980030155005e01380130006004415680a9011e1bbc3b090ff04ee3bea00ac0130006071400a8e15004e04ea00ac0150006009c01b4015838a01ec001801d004e00540ee80171c4e198cb068d20802f072c32f8039007609540989076802b009c0e2800302762aa2009c02700260044007858b010a0502009c011001e074c0a04011801200cc0a980270022004c04c86ef000600c400b40138022006412080030062004c0d682550029004e00880190482004c29d80030052124c02082808033004404f811b0066009c008809f002614ec377805b0d6e17f4b0f80310006149c01c823d0a6e00b40418066802b01b453240138092004400180310026026437780168027009c00a8009038a009c009813b001e004401980270012000c6638c571552006442740158022000c018803680270044001803102763852008c00f0066004406f8009008e00c40098aa714be01ac557859d009d004e00780330022037c0138009008e010c01882df02ba017c00a804e802300cc0138009008600c4008808d0926004c0d6402d807200240138033011a124c01f8009004e124c0168ef2802700cc01880270025019e809806720dd020e01382a280cf05647e64011804e3a4c29b97ef002209c401c4011804e3a4c29b97ef0012010c0848010808f009c0338047008600c400d80a103ba020c04e815d19c1020e01880270106002404a40378036149c01b8038812b006c0388e2c8107009c03380950106057471040a1804e019c019815d158102760ab853b035e04e48098fe9011a124a033c02700ce010c0198ac480cf011c021803119ce019c00481c480cf076c00d4047808e0126004807a808f011c0198066808f011c0244071839601c2023c043008d01c62938038808f04e429d8047004e06bc4f890128087009c021404f86520fa4af194b50f9a21e2021c04300620274293804f007201f40e580a1197e0ca403c83e90012) (q (ReplayFast.packedGroup 1 0x9c0028003003e003c03980078b120e0426140058006002400085bb1e29000e004801f000e0004005803325de01dc00880870a6e000c01785c10009) (ReplayFast.packedGroup 0 0x5400180010b7600cc004808d0b72003c00f80068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41788 : (runProg 6 (evenMask 217) (s41788,get4 s41788 0) p41788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h79 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7222,(R u1 Z3 1)⟩,⟨(R Z807 u79 79),Z4703,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5315,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5745 u102 102),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3986,Z7461,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z4836,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1794,(R Z5418 u93 93),Z1794,Z1794⟩,⟨(R Z2876 u127 127),(R Z6720 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4268,(R Z7754 u28 28),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z4954,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,(R Z5523 u93 93),Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6851 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z623 u45 45),Z4487,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1374,(R Z5056 u127 127),Z1374,Z1374⟩,⟨(R u108 Z2287 108),(R Z5637 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3500,(R Z6992 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3778,Z7260,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4737 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1642,Z5340,Z1642,Z1642⟩,⟨(R Z2661 u116 116),(R Z5806 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4038,(R Z7588 u28 28),(R Z298 u102 102)⟩,⟨Z1088,(R Z4857 u102 102),Z1088,Z1088⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨(R Z2926 u116 116),(R Z6748 u68 68),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4326 u102 102),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1227 84),(R Z4977 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,(R Z5556 u93 93),Z2074,Z2074⟩,⟨Z3333,Z6886,Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z4519 u102 102),Z683,Z683⟩,⟨Z1421,(R Z5221 u127 127),Z1421,Z1421⟩,⟨Z2409,(R Z5658 u102 102),Z2409,Z2409⟩,⟨Z3548,Z7044,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7333 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z4782,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),(R Z5362 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5846 u127 127),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4096,Z7653,(R u71 Z326 71)⟩,⟨Z1125,(R Z4893 u127 127),Z1125,Z1125⟩,⟨(R u109 Z1908 109),(R Z5462 u102 102),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3019 57),(R Z6784 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z518,(R Z4372 u93 93),Z518,Z518⟩,⟨Z1288,(R Z4998 u117 117),Z1288,Z1288⟩,⟨Z2206,(R (R Z5580 u93 93) u127 127),Z2206,Z2206⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z4607 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),Z5252,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2469 46),(R Z5692 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3593,Z7100,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7433,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z4808,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1746 106),Z5400,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2832,(R Z5862 u127 127),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z362 71),(R Z4209 u102 102),Z7713,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z4932,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),(R Z5498 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),(R Z6821 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4424,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),Z5037,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5602 u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3433,Z6937,Z3433,Z3433⟩⟩,⟨⟨Z780,Z4665,Z780,Z780⟩,⟨Z1554,Z5292,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z5719 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7237,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4716 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5324,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),(R Z5750 u102 102),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3996 u93 93),Z7471,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z4842,Z1044,Z1044⟩,⟨Z1805,(R Z5424 u93 93),Z1805,Z1805⟩,⟨(R u52 Z2885 52),(R Z6726 u68 68),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z436 u105 105),Z4287,(R Z7767 u28 28),(R Z436 u105 105)⟩,⟨Z1210,Z4961,Z1210,Z1210⟩,⟨Z2041,(R (R Z5528 u93 93) u117 117),Z2041,Z2041⟩,⟨(R u126 Z3303 126),(R Z6858 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,Z4493,Z652,Z652⟩,⟨Z1379,Z5202,Z1379,Z1379⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z5641,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3506,(R Z6996 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,Z7271,(R u65 Z26 65)⟩,⟨Z873,Z4745,Z873,Z873⟩,⟨Z1649,Z5346,Z1649,Z1649⟩,⟨Z2665,(R Z5812 u117 117),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z4043,(R Z7592 u28 28),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4873,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u52 Z1834 52),Z5447,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2930 u116 116),(R Z6753 u68 68),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u106 Z484 106),Z4342,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),Z4982,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2078 u102 102),(R Z5567 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3341,Z6890,Z3341,Z3341⟩⟩,⟨⟨Z690,(R Z4535 u102 102),Z690,Z690⟩,⟨(R u84 Z1425 84),(R Z5228 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2423 u45 45),(R (R Z5662 u102 102) u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3564,(R Z7058 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R Z7343 u28 28),(R u1 Z42 1)⟩,⟨Z908,Z4792,Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5368 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5850,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4107 u117 117),Z7659,(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,(R Z4899 u117 117),Z1129,Z1129⟩,⟨Z1928,Z5479,Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R Z6790 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z529,(R (R Z4379 u93 93) u102 102),Z529,Z529⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5005 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R (R Z5586 u93 93) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3388,Z6910,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5256,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z5696,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3609,Z7113,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,Z7443,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z4814 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1758 106),(R Z5404 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2840,Z5866,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z369 71),Z4219,(R Z7735 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z4940,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R Z5503 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),(R Z6831 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z575,Z4442,Z575,Z575⟩,⟨Z1355,(R Z5041 u127 127),Z1355,Z1355⟩,⟨(R u108 Z2274 108),(R (R Z5607 u102 102) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3445,Z6945,Z3445,Z3445⟩⟩,⟨⟨Z784,(R Z4670 u127 127),Z784,Z784⟩,⟨Z1560,(R Z5297 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z5732 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7192 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z7249 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4723,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1633,(R Z5328 u93 93),Z1633,Z1633⟩,⟨Z2651,Z5797,Z2651,Z2651⟩⟩,⟨⟨Z269,(R Z4006 u102 102),Z7505,Z269⟩,⟨(R Z1072 u117 117),Z4846,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1815,(R Z5428 u93 93),Z1815,Z1815⟩,⟨Z2907,(R Z6735 u68 68),Z2907,Z2907⟩⟩,⟨⟨Z454,Z4303,Z7779,Z454⟩,⟨Z1217,(R Z4966 u93 93),Z1217,Z1217⟩,⟨Z2048,(R (R Z5535 u93 93) u102 102),Z2048,Z2048⟩,⟨(R Z3315 u127 127),(R Z6864 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z657,Z4501,Z657,Z657⟩,⟨Z1386,Z5209,Z1386,Z1386⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5646 u127 127),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,Z7278,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z4749,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1653,(R Z5352 u102 102),Z1653,Z1653⟩,⟨(R u52 Z2671 52),Z5838,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4059,Z7636,(R u7 Z315 7)⟩,⟨Z1112,Z4884,Z1112,Z1112⟩,⟨(R u108 Z1846 108),Z5451,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2946 57),(R Z6757 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4351,Z493,Z493⟩,⟨(R u57 Z1250 57),(R Z4987 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2082 u102 102),(R (R Z5571 u93 93) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨(R Z701 u110 110),(R Z4546 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1429 84),Z5235,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u109 Z2428 109),Z5677,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3570,Z7070,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7378,(R u65 Z67 65)⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨Z1712,(R (R Z5372 u102 102) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z5854,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R Z7690 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z4922,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1939 46),(R Z5490 u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3033 57),(R Z6799 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,(R Z4399 u93 93),Z543,Z543⟩,⟨Z1320,(R Z5010 u102 102),Z1320,Z1320⟩,⟨(R u108 Z2222 108),Z5592,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3415,Z6917,Z3415,Z3415⟩⟩,⟨⟨Z769,Z4650,Z769,Z769⟩,⟨(R u126 Z1539 126),(R Z5262 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2499 108),Z5700,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3615,(R Z7134 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3915,(R Z7447 u28 28),Z163⟩,⟨(R u84 Z997 84),(R Z4824 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1770,Z5409,Z1770,Z1770⟩,⟨Z2849,(R (R Z5871 u117 117) u127 127),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z4946,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),(R Z5508 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R (R Z6840 u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4459,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1364 u28 28),Z5045,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5622,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3454,Z6962,Z3454,Z3454⟩⟩,⟨⟨Z798,Z4682,Z798,Z798⟩,⟨Z1571,(R Z5302 u127 127),Z1571,Z1571⟩,⟨(R u52 Z2576 52),(R (R Z5737 u102 102) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3663,Z7197,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4731 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,(R Z5335 u93 93),Z1638,Z1638⟩,⟨Z2657,(R Z5801 u127 127),Z2657,Z2657⟩⟩,⟨⟨Z294,Z4023,Z7541,Z294⟩,⟨Z1076,(R Z4852 u102 102),Z1076,Z1076⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨Z2914,(R Z6740 u68 68),Z2914,Z2914⟩⟩,⟨⟨(R u106 Z473 106),(R Z4311 u127 127),Z7800,(R u106 Z473 106)⟩,⟨Z1222,(R Z4972 u93 93),Z1222,Z1222⟩,⟨Z2061,(R (R Z5540 u93 93) u102 102),Z2061,Z2061⟩,⟨Z3321,(R Z6875 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z673 u30 30),Z4508,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R Z5652 u127 127),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3531,Z7021,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7300,(R u65 Z34 65)⟩,⟨Z897,(R Z4773 u102 102),Z897,Z897⟩,⟨Z1657,Z5358,Z1657,Z1657⟩,⟨(R u52 Z2678 52),(R Z5842 u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4074,(R Z7647 u28 28),(R u71 Z319 71)⟩,⟨Z1119,(R Z4888 u127 127),Z1119,Z1119⟩,⟨Z1871,(R Z5457 u102 102),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6764 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,Z4363,Z503,Z503⟩,⟨(R u121 Z1271 121),(R Z4991 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z5575 u93 93),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4594,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z5245,Z1433,Z1433⟩,⟨(R (R Z2452 u79 79) u127 127),Z5688,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3577,Z7077,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7418,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4801,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1731,Z5388,Z1731,Z1731⟩,⟨Z2826,(R Z5858 u117 117),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z4926 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z5494,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z6811 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,(R Z4415 u93 93),Z547,Z547⟩,⟨Z1328,Z5026,Z1328,Z1328⟩,⟨Z2232,Z5596,Z2232,Z2232⟩,⟨Z3425,Z6925,Z3425,Z3425⟩⟩,⟨⟨Z774,Z4655,Z774,Z774⟩,⟨(R u126 Z1545 126),(R Z5266 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7153,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3947,Z7453,Z194⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4831,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1789,(R Z5413 u117 117),Z1789,Z1789⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6715 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4259 u93 93),(R Z7748 u28 28),(R u1 Z398 1)⟩,⟨Z1196,Z4950,Z1196,Z1196⟩,⟨(R u71 Z2019 71),(R Z5515 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R (R Z6845 u28 28) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R Z593 u68 68),(R Z4470 u102 102),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1369,Z5049,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5633,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3472,Z6975,Z3472,Z3472⟩⟩,⟨⟨Z803,Z4688,Z803,Z803⟩,⟨Z1584,(R Z5308 u117 117),Z1584,Z1584⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5741 u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3672,Z7216,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7227,(R u1 Z4 1)⟩,⟨(R Z808 u79 79),Z4704,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5316 u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2613,(R (R Z5746 u102 102) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3990,Z7463,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z4837 u127 127),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1797,(R Z5419 u93 93),Z1797,Z1797⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6723 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4271 u102 102),(R Z7758 u28 28),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z4955 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2035,(R Z5525 u93 93),Z2035,Z2035⟩,⟨(R Z3237 u61 61),(R Z6855 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z625 u45 45),Z4488,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨(R u108 Z2288 108),Z5638,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3501,(R Z6993 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,Z7265,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4739,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1643,(R Z5341 u102 102),Z1643,Z1643⟩,⟨(R Z2662 u116 116),Z5809,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4039,(R Z7589 u28 28),(R u7 Z303 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4858 u102 102) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1828 52),(R Z5442 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2927 u116 116),(R Z6749 u68 68),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z480,(R Z4327 u102 102),Z480,Z480⟩,⟨Z1228,(R (R Z4978 u93 93) u127 127),Z1228,Z1228⟩,⟨Z2075,(R Z5557 u93 93),Z2075,Z2075⟩,⟨Z3335,Z6887,Z3335,Z3335⟩⟩,⟨⟨Z684,(R Z4529 u102 102),Z684,Z684⟩,⟨(R u84 Z1422 84),(R Z5222 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2411,(R (R Z5659 u102 102) u117 117),Z2411,Z2411⟩,⟨Z3550,Z7046,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7334,(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z4783 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R Z5364 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z5847 u117 117),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z4098,Z7654,(R u71 Z328 71)⟩,⟨Z1126,Z4896,Z1126,Z1126⟩,⟨(R (R Z1920 u102 102) u117 117),Z5474,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6785 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4374 u93 93),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4999,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R (R Z5582 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3384,(R Z6907 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z4610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1440 84),Z5253,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5693,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3594,Z7107,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R Z7434 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),Z4811,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u106 Z1752 106),Z5401,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2836,(R Z5863 u117 117),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z363 71),(R Z4210 u102 102),Z7726,(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z4934,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5500,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z6822 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4426 u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1339 u122 122),(R Z5038 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5603 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨Z781,Z4666,Z781,Z781⟩,⟨Z1556,Z5293,Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R Z5720 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7178 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,(R Z7238 u28 28),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R (R Z4719 u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5325,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R (R Z5751 u102 102) u127 127),Z2625,Z2625⟩⟩,⟨⟨Z247,Z3998,Z7478,Z247⟩,⟨Z1046,Z4843,Z1046,Z1046⟩,⟨Z1808,(R Z5425 u93 93),Z1808,Z1808⟩,⟨Z2888,(R Z6731 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z440,Z4288,Z7769,Z440⟩,⟨Z1212,Z4963,Z1212,Z1212⟩,⟨Z2042,(R Z5529 u93 93),Z2042,Z2042⟩,⟨(R u126 Z3304 126),(R Z6860 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,Z4494,Z653,Z653⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z5642 u127 127),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3517,(R Z7000 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,Z7273,(R u65 Z27 65)⟩,⟨Z882,Z4746,Z882,Z882⟩,⟨Z1650,Z5347,Z1650,Z1650⟩,⟨(R u52 Z2667 52),Z5814,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4044,(R Z7594 u28 28),(R u7 Z308 7)⟩,⟨Z1103,Z4874,Z1103,Z1103⟩,⟨(R u52 Z1837 52),Z5448,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2939 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z485 106),Z4343,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1242 57),Z4984,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u102 102),(R (R Z5568 u93 93) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3351,(R Z6891 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z692,(R (R Z4539 u102 102) u117 117),Z692,Z692⟩,⟨Z1426,(R (R Z5231 u93 93) u117 117),Z1426,Z1426⟩,⟨(R Z2425 u45 45),Z5673,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3566,Z7059,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R Z7353 u28 28),(R u1 Z43 1)⟩,⟨Z909,Z4793,Z909,Z909⟩,⟨(R u65 Z1701 65),(R (R Z5369 u102 102) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5851 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4110,Z7662,Z334⟩,⟨(R u7 Z1132 7),(R (R Z4900 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5480 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3030 57),(R Z6794 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R Z4387 u93 93),Z535,Z535⟩,⟨Z1316,(R Z5006 u102 102),Z1316,Z1316⟩,⟨(R Z2213 u44 44),(R Z5587 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3390,Z6911,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4615,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5257 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,(R Z5697 u127 127),Z2489,Z2489⟩,⟨Z3611,(R Z7128 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R Z7444 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R (R Z4815 u93 93) u102 102),Z958,Z958⟩,⟨(R Z1761 u102 102),Z5405,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2842,(R Z5867 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z370 71),Z4227,(R Z7736 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4941 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),(R Z5504 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),(R Z6832 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z576 108),Z4443,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1358,Z5042,Z1358,Z1358⟩,⟨(R u108 Z2276 108),Z5618,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3446,Z6952,Z3446,Z3446⟩⟩,⟨⟨Z795,(R Z4671 u127 127),Z795,Z795⟩,⟨Z1563,Z5298,Z1563,Z1563⟩,⟨(R Z2556 u117 117),(R Z5733 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3652,Z7193,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R Z7250 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1634,(R (R Z5329 u93 93) u102 102),Z1634,Z1634⟩,⟨Z2652,(R Z5798 u117 117),Z2652,Z2652⟩⟩,⟨⟨Z270,(R Z4007 u102 102),Z7515,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),Z4847,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1816,(R Z5429 u93 93),Z1816,Z1816⟩,⟨Z2908,(R Z6736 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R Z462 u42 42),Z4306,Z7781,(R Z462 u42 42)⟩,⟨(R u84 Z1219 84),(R Z4967 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R (R Z5536 u93 93) u102 102),Z2052,Z2052⟩,⟨Z3317,(R Z6866 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),Z4502,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1387,Z5210,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5647 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3527,Z7008,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7295,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z4750 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1654,Z5354,Z1654,Z1654⟩,⟨(R u52 Z2672 52),(R Z5839 u117 117),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4062,(R Z7643 u28 28),(R u7 Z316 7)⟩,⟨Z1114,(R Z4885 u117 117),Z1114,Z1114⟩,⟨(R u108 Z1849 108),Z5452,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2947 57),(R Z6759 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4359,Z496,Z496⟩,⟨(R u57 Z1251 57),Z4988,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2097 57),(R Z5572 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R Z702 u110 110),(R Z4547 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1430,(R Z5236 u102 102),Z1430,Z1430⟩,⟨(R u109 Z2429 109),Z5678,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3572,(R Z7072 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7404,(R u65 Z68 65)⟩,⟨Z935,(R Z4798 u127 127),Z935,Z935⟩,⟨Z1713,Z5383,Z1713,Z1713⟩,⟨(R u126 Z2816 126),Z5855,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4115,(R Z7691 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4923 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1942 46),Z5491,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3034 57),(R Z6801 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4403 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1322,(R (R Z5011 u102 102) u127 127),Z1322,Z1322⟩,⟨(R u108 Z2223 108),Z5593,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3417,Z6920,Z3417,Z3417⟩⟩,⟨⟨Z770,Z4651,Z770,Z770⟩,⟨(R u126 Z1541 126),(R Z5263 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,(R Z5701 u127 127),Z2500,Z2500⟩,⟨Z3616,(R Z7136 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3927,(R Z7448 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z4825 u93 93) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1773,Z5410,Z1773,Z1773⟩,⟨Z2850,(R Z5872 u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨Z1177,Z4947,Z1177,Z1177⟩,⟨(R u71 Z2013 71),(R Z5509 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),(R (R Z6841 u28 28) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4463,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1365 u28 28),(R Z5046 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5623,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3469,Z6968,Z3469,Z3469⟩⟩,⟨⟨Z799,Z4683,Z799,Z799⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5738 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7199,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7256 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4732 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1639,(R Z5337 u93 93),Z1639,Z1639⟩,⟨Z2658,Z5802,Z2658,Z2658⟩⟩,⟨⟨(R Z295 u102 102),Z4026,Z7547,(R Z295 u102 102)⟩,⟨Z1077,(R Z4853 u102 102),Z1077,Z1077⟩,⟨(R u52 Z1821 52),Z5437,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2920,(R Z6741 u68 68),Z2920,Z2920⟩⟩,⟨⟨(R u106 Z476 106),(R Z4315 u93 93),Z7824,(R u106 Z476 106)⟩,⟨Z1223,(R Z4973 u93 93),Z1223,Z1223⟩,⟨Z2062,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2062,Z2062⟩,⟨Z3322,(R Z6877 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z679,(R Z4510 u127 127),Z679,Z679⟩,⟨Z1391,Z5216,Z1391,Z1391⟩,⟨Z2401,(R Z5654 u102 102),Z2401,Z2401⟩,⟨Z3545,Z7035,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z7302,Z35⟩,⟨Z899,Z4775,Z899,Z899⟩,⟨Z1658,(R Z5359 u117 117),Z1658,Z1658⟩,⟨(R u52 Z2680 52),(R Z5843 u117 117),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4079 u102 102),(R Z7649 u28 28),(R u71 Z321 71)⟩,⟨Z1121,Z4889,Z1121,Z1121⟩,⟨(R Z1893 u45 45),(R Z5458 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2962 121),(R Z6772 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R Z4366 u127 127),Z512,Z512⟩,⟨(R u121 Z1276 121),Z4995,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R (R Z5576 u93 93) u127 127),Z2189,Z2189⟩,⟨Z3375,Z6902,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4595,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),(R Z5246 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2454,(R Z5689 u117 117),Z2454,Z2454⟩,⟨Z3579,Z7083,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3864,Z7425,(R Z87 u68 68)⟩,⟨(R Z942 u20 20),Z4804,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1734 u42 42),Z5397,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2827,(R (R Z5859 u117 117) u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4195,Z7698,(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z4928,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),(R Z5495 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R Z6813 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,(R Z4416 u93 93),Z548,Z548⟩,⟨Z1331,Z5027,Z1331,Z1331⟩,⟨Z2233,(R Z5597 u127 127),Z2233,Z2233⟩,⟨Z3427,Z6927,Z3427,Z3427⟩⟩,⟨⟨Z775,(R Z4659 u117 117),Z775,Z775⟩,⟨(R u126 Z1546 126),(R (R Z5267 u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z5705,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z7155,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3974,Z7454,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4832,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1790,Z5415,Z1790,Z1790⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6716 u68 68),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4263,(R Z7749 u28 28),(R u1 Z402 1)⟩,⟨Z1197,(R Z4951 u127 127),Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R Z5516 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6847 u28 28) u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4478,Z599,Z599⟩,⟨Z1370,(R Z5052 u117 117),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5634 u117 117),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3489,Z6979,Z3489,Z3489⟩⟩,⟨⟨Z804,(R Z4691 u127 127),Z804,Z804⟩,⟨(R (R Z1600 u79 79) u93 93),Z5310,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5742 u102 102) u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3674,(R Z7217 u28 28),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z7228 u28 28),(R u1 Z5 1)⟩,⟨(R Z809 u79 79),(R Z4707 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1606,Z5320,Z1606,Z1606⟩,⟨(R u52 Z2619 52),(R (R Z5747 u102 102) u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3994 u93 93),Z7467,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4838 u102 102),Z1023,Z1023⟩,⟨Z1799,(R (R Z5420 u93 93) u102 102),Z1799,Z1799⟩,⟨Z2878,(R Z6724 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4285,(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z4959,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2036,(R Z5526 u93 93),Z2036,Z2036⟩,⟨(R u126 Z3301 126),(R Z6856 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4490,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1376,(R Z5197 u102 102),Z1376,Z1376⟩,⟨(R u108 Z2293 108),(R Z5639 u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3503,(R Z6994 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,Z7266,(R u65 Z23 65)⟩,⟨Z859,Z4742,Z859,Z859⟩,⟨Z1644,Z5343,Z1644,Z1644⟩,⟨(R Z2663 u116 116),(R Z5810 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4041,(R Z7590 u28 28),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4869,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1830 52),(R Z5443 u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2928,(R Z6750 u68 68),Z2928,Z2928⟩⟩,⟨⟨(R u106 Z482 106),Z4334,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1232,Z4979,Z1232,Z1232⟩,⟨Z2076,(R (R Z5558 u93 93) u127 127),Z2076,Z2076⟩,⟨Z3337,Z6888,Z3337,Z3337⟩⟩,⟨⟨Z686,(R Z4531 u102 102),Z686,Z686⟩,⟨Z1423,(R Z5223 u93 93),Z1423,Z1423⟩,⟨Z2418,(R Z5660 u102 102),Z2418,Z2418⟩,⟨Z3551,Z7048,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,Z7337,(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z4787,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5366 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5848 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4099,Z7655,(R u71 Z329 71)⟩,⟨Z1127,(R Z4897 u127 127),Z1127,Z1127⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z6786 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z522,(R Z4375 u93 93),Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5000,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2208,(R Z5584 u93 93),Z2208,Z2208⟩,⟨Z3385,Z6908,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4611,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1443,(R Z5254 u117 117),Z1443,Z1443⟩,⟨(R u108 Z2485 108),(R Z5694 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,Z7109,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7437,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z4812 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1753 106),(R Z5402 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2838,(R Z5864 u117 117),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),(R Z4211 u102 102),(R Z7733 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6824 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4427 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1340 u122 122),Z5039,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5605 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3441,Z6940,Z3441,Z3441⟩⟩,⟨⟨Z782,Z4667,Z782,Z782⟩,⟨Z1557,Z5295,Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R Z5722 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,Z7243,(R u1 Z11 1)⟩,⟨(R u1 Z819 1),Z4721,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5326 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2626,(R (R Z5752 u102 102) u127 127),Z2626,Z2626⟩⟩,⟨⟨Z267,Z3999,Z7482,Z267⟩,⟨Z1049,Z4844,Z1049,Z1049⟩,⟨Z1813,(R Z5426 u93 93),Z1813,Z1813⟩,⟨(R u52 Z2897 52),(R Z6732 u68 68),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z443,Z4291,Z7771,Z443⟩,⟨(R u84 Z1213 84),Z4964,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2044,(R Z5530 u93 93),Z2044,Z2044⟩,⟨(R u126 Z3305 126),(R Z6862 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,Z4496,Z654,Z654⟩,⟨Z1384,Z5206,Z1384,Z1384⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5644,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3519,Z7001,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,Z7275,(R u65 Z28 65)⟩,⟨Z884,(R Z4747 u117 117),Z884,Z884⟩,⟨Z1651,Z5349,Z1651,Z1651⟩,⟨(R u52 Z2668 52),(R Z5815 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4046 u127 127),(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨Z1105,(R Z4875 u127 127),Z1105,Z1105⟩,⟨(R Z1840 u44 44),Z5449,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2941 57),(R Z6755 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4347,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1245 57),Z4985,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u102 102),(R Z5569 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨Z695,(R Z4543 u102 102),Z695,Z695⟩,⟨Z1427,(R Z5233 u93 93),Z1427,Z1427⟩,⟨Z2426,Z5674,Z2426,Z2426⟩,⟨Z3568,Z7061,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7356 u28 28),(R u1 Z44 1)⟩,⟨Z910,Z4794,Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z5370 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),(R Z5852 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4111,Z7668,(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z4901,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z1935 46),Z5488,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3031 57),(R Z6795 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4394 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1317,(R Z5007 u102 102),Z1317,Z1317⟩,⟨(R Z2214 u44 44),Z5589,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3412,Z6912,Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4619 u127 127),Z758,Z758⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5259 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),(R Z5698 u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3613,(R Z7130 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z156,Z3885,(R Z7445 u28 28),Z156⟩,⟨Z961,(R Z4819 u93 93),Z961,Z961⟩,⟨Z1765,Z5406,Z1765,Z1765⟩,⟨Z2843,(R Z5868 u127 127),Z2843,Z2843⟩⟩,⟨⟨(R Z386 u68 68),Z4245,(R Z7738 u28 28),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),Z4943,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z5506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6834 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z578,Z4451,Z578,Z578⟩,⟨(R Z1362 u28 28),(R Z5043 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2277 108),Z5619,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩,⟨⟨Z796,(R Z4672 u127 127),Z796,Z796⟩,⟨Z1564,Z5300,Z1564,Z1564⟩,⟨Z2560,(R Z5735 u102 102),Z2560,Z2560⟩,⟨Z3656,Z7195,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R Z7251 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4727 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1635,(R Z5333 u93 93),Z1635,Z1635⟩,⟨Z2655,Z5799,Z2655,Z2655⟩⟩,⟨⟨Z287,Z4014,Z7531,Z287⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4848 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1817,Z5431,Z1817,Z1817⟩,⟨Z2912,(R (R Z6738 u28 28) u68 68),Z2912,Z2912⟩⟩,⟨⟨Z469,Z4307,Z7790,Z469⟩,⟨(R u84 Z1220 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2053,(R (R Z5537 u93 93) u102 102),Z2053,Z2053⟩,⟨Z3318,(R Z6868 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z663,Z4503,Z663,Z663⟩,⟨Z1388,(R Z5211 u102 102),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5648 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3528,Z7017,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R Z7297 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z4771,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1655,Z5356,Z1655,Z1655⟩,⟨(R u52 Z2674 52),Z5840,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4067 u93 93),(R Z7645 u28 28),(R u7 Z317 7)⟩,⟨Z1116,Z4886,Z1116,Z1116⟩,⟨(R u108 Z1855 108),(R Z5453 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6761 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z499,Z4361,Z499,Z499⟩,⟨(R u121 Z1265 121),Z4989,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R (R Z5573 u93 93) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩,⟨⟨(R Z703 u110 110),(R Z4548 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1431 84),Z5240,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2432,(R Z5679 u127 127),Z2432,Z2432⟩,⟨Z3574,Z7073,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7413 u28 28),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4799 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,Z5384,Z1718,Z1718⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5856 u127 127),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R Z7692 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z4924,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1947 u54 54),Z5492,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3046 121),(R (R Z6808 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4411 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1325,Z5022,Z1325,Z1325⟩,⟨(R u108 Z2224 108),(R Z5594 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3422,(R Z6922 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z771,Z4653,Z771,Z771⟩,⟨(R u126 Z1542 126),(R (R Z5264 u102 102) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2504 u110 110),(R Z5702 u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3617,Z7138,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3931 u102 102),(R Z7450 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z1001 84),Z4826,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1787,(R Z5411 u127 127),Z1787,Z1787⟩,⟨Z2857,(R Z6713 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z395 1),(R Z4251 u127 127),(R Z7743 u28 28),(R u1 Z395 1)⟩,⟨Z1182,(R Z4948 u117 117),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5512 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4464,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1366 u28 28),(R Z5047 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5624 u127 127),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z800,Z4686,Z800,Z800⟩,⟨Z1574,Z5305,Z1574,Z1574⟩,⟨Z2593,(R (R Z5739 u102 102) u117 117),Z2593,Z2593⟩,⟨Z3666,Z7203,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,Z7258,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4734,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1640,(R Z5338 u93 93),Z1640,Z1640⟩,⟨Z2659,Z5804,Z2659,Z2659⟩⟩,⟨⟨(R Z296 u102 102),Z4030,(R Z7568 u28 28),(R Z296 u102 102)⟩,⟨Z1079,(R Z4854 u102 102),Z1079,Z1079⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨Z2924,(R Z6743 u68 68),Z2924,Z2924⟩⟩,⟨⟨Z477,Z4319,Z477,Z477⟩,⟨(R u84 Z1225 84),(R Z4974 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2064,(R Z5552 u93 93),Z2064,Z2064⟩,⟨Z3326,Z6884,Z3326,Z3326⟩⟩,⟨⟨Z680,(R Z4511 u127 127),Z680,Z680⟩,⟨Z1392,Z5219,Z1392,Z1392⟩,⟨Z2407,(R Z5656 u102 102),Z2407,Z2407⟩,⟨Z3546,Z7040,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7320,(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z4777,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),Z5360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2683 52),Z5844,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R Z7651 u28 28),(R u71 Z322 71)⟩,⟨Z1123,Z4891,Z1123,Z1123⟩,⟨Z1894,(R Z5459 u102 102),Z1894,Z1894⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z6780 u68 68),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z514,(R Z4367 u127 127),Z514,Z514⟩,⟨(R u121 Z1277 121),Z4996,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z5578 u93 93),Z2200,Z2200⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),Z4598,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),(R Z5247 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2458 46),Z5690,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3589,Z7084,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z7429,Z88⟩,⟨Z943,Z4806,Z943,Z943⟩,⟨(R u106 Z1740 106),Z5398,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2828,Z5860,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),(R Z4199 u93 93),Z7705,(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z4930,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5496,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R Z6818 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R (R Z4419 u93 93) u127 127),Z551,Z551⟩,⟨(R Z1336 u122 122),(R Z5028 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2241 u105 105),(R Z5599 u102 102),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3428,Z6934,Z3428,Z3428⟩⟩,⟨⟨Z777,Z4662,Z777,Z777⟩,⟨(R Z1547 u93 93),Z5282,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2518 57),(R Z5706 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,Z7158,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,Z7455,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z4833,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1791,(R Z5416 u127 127),Z1791,Z1791⟩,⟨(R Z2874 u117 117),(R Z6717 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4266,(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨Z1198,(R Z4952 u93 93),Z1198,Z1198⟩,⟨(R u71 Z2022 71),(R Z5519 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6848 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z620,Z4485,Z620,Z620⟩,⟨Z1372,Z5054,Z1372,Z1372⟩,⟨(R u108 Z2285 108),Z5635,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3491,Z6981,Z3491,Z3491⟩⟩,⟨⟨(R Z805 u79 79),Z4698,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5312 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5743 u102 102) u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3689,Z7219,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7229,(R u1 Z6 1)⟩,⟨Z811,(R Z4715 u117 117),Z811,Z811⟩,⟨Z1614,Z5321,Z1614,Z1614⟩,⟨(R u52 Z2620 52),(R (R Z5748 u102 102) u117 117),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3995 u93 93),Z7469,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z4840,Z1032,Z1032⟩,⟨Z1803,(R Z5422 u93 93),Z1803,Z1803⟩,⟨(R u52 Z2884 52),(R Z6725 u68 68),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4286,(R Z7762 u28 28),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z4960,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,(R Z5527 u93 93),Z2038,Z2038⟩,⟨(R u126 Z3302 126),(R Z6857 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4492,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1378,Z5201,Z1378,Z1378⟩,⟨(R u109 Z2336 109),Z5640,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3794,Z7267,(R u65 Z25 65)⟩,⟨Z864,Z4744,Z864,Z864⟩,⟨Z1646,Z5345,Z1646,Z1646⟩,⟨(R Z2664 u116 116),(R Z5811 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4042,(R Z7591 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4870,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1831,Z5445,Z1831,Z1831⟩,⟨(R Z2929 u116 116),(R Z6751 u68 68),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z483,Z4341,Z483,Z483⟩,⟨Z1235,(R Z4980 u102 102),Z1235,Z1235⟩,⟨(R Z2077 u102 102),(R Z5566 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3339,Z6889,Z3339,Z3339⟩⟩,⟨⟨Z689,(R Z4532 u102 102),Z689,Z689⟩,⟨Z1424,(R (R Z5224 u93 93) u102 102),Z1424,Z1424⟩,⟨Z2420,(R Z5661 u102 102),Z2420,Z2420⟩,⟨Z3563,Z7056,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7338,(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z4788 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),(R Z5367 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5849 u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4103,Z7657,(R u71 Z332 71)⟩,⟨Z1128,(R Z4898 u117 117),Z1128,Z1128⟩,⟨(R u46 Z1926 46),Z5478,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3022 57),(R Z6788 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z523,(R Z4376 u93 93),Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5001 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R (R Z5585 u93 93) u127 127),Z2209,Z2209⟩,⟨Z3386,Z6909,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4613,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z5255,Z1461,Z1461⟩,⟨(R u108 Z2486 108),Z5695,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3608,Z7111,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,Z7439,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z4813 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1754,Z5403,Z1754,Z1754⟩,⟨Z2839,(R (R Z5865 u117 117) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),(R Z4212 u102 102),(R Z7734 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z4938 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3103 108),(R Z6828 u68 68),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z573,Z4435,Z573,Z573⟩,⟨Z1341,Z5040,Z1341,Z1341⟩,⟨(R u108 Z2273 108),(R Z5606 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3443,Z6941,Z3443,Z3443⟩⟩,⟨⟨Z783,Z4668,Z783,Z783⟩,⟨Z1559,Z5296,Z1559,Z1559⟩,⟨(R u121 Z2547 121),(R Z5723 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7189,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7248 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4722,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5327 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z5796,Z2632,Z2632⟩⟩,⟨⟨Z268,Z4002,(R Z7491 u28 28),Z268⟩,⟨(R Z1070 u93 93),(R Z4845 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1814,(R (R Z5427 u93 93) u117 117),Z1814,Z1814⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6733 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4295,Z7777,Z452⟩,⟨(R u84 Z1215 84),(R Z4965 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2047,(R (R Z5531 u93 93) u127 127),Z2047,Z2047⟩,⟨(R u126 Z3306 126),(R Z6863 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4498 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1385,(R Z5208 u93 93),Z1385,Z1385⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z5645,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3522,Z7002,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,Z7277,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4748,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1652,Z5350,Z1652,Z1652⟩,⟨(R u52 Z2669 52),(R Z5816 u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4047 u127 127),Z7613,(R u7 Z314 7)⟩,⟨Z1108,Z4883,Z1108,Z1108⟩,⟨Z1845,(R Z5450 u117 117),Z1845,Z1845⟩,⟨(R u57 Z2945 57),(R Z6756 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z487,Z4350,Z487,Z487⟩,⟨(R u57 Z1248 57),Z4986,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2081,(R Z5570 u93 93),Z2081,Z2081⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R Z700 u110 110),(R Z4544 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1428 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2427 u45 45),Z5675,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3569,Z7063,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7364,(R u65 Z66 65)⟩,⟨Z915,Z4796,Z915,Z915⟩,⟨(R Z1706 u105 105),(R Z5371 u102 102),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u126 Z2809 126),(R Z5853 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4113,(R Z7688 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z4903 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨(R u57 Z3032 57),(R Z6798 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4396 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1319,(R Z5009 u102 102),Z1319,Z1319⟩,⟨(R u108 Z2220 108),Z5591,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3413,Z6916,Z3413,Z3413⟩⟩,⟨⟨Z764,Z4649,Z764,Z764⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5261 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),Z5699,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3614,(R Z7132 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,(R Z7446 u28 28),(R Z162 u20 20)⟩,⟨Z969,(R Z4820 u93 93),Z969,Z969⟩,⟨Z1767,(R Z5407 u127 127),Z1767,Z1767⟩,⟨Z2848,(R Z5869 u117 117),Z2848,Z2848⟩⟩,⟨⟨Z387,Z4246,(R Z7740 u28 28),Z387⟩,⟨(R u71 Z1174 71),Z4945,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),(R Z5507 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),(R (R Z6839 u28 28) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4455 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1363 u28 28),Z5044,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2278 108),(R Z5621 u117 117),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3449,(R Z6961 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z797,Z4674,Z797,Z797⟩,⟨Z1566,Z5301,Z1566,Z1566⟩,⟨(R u52 Z2564 52),(R Z5736 u102 102),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3661,Z7196,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4729 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R Z5334 u93 93),Z1637,Z1637⟩,⟨Z2656,Z5800,Z2656,Z2656⟩⟩,⟨⟨Z290,Z4022,Z7539,Z290⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4850 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1818,Z5434,Z1818,Z1818⟩,⟨Z2913,(R Z6739 u68 68),Z2913,Z2913⟩⟩,⟨⟨Z472,Z4308,Z7798,Z472⟩,⟨(R u84 Z1221 84),(R Z4970 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2055,(R (R Z5539 u93 93) u102 102),Z2055,Z2055⟩,⟨Z3319,(R Z6869 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u46 Z665 46),Z4506,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5650,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3530,Z7019,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,Z7298,(R u65 Z33 65)⟩,⟨Z895,Z4772,Z895,Z895⟩,⟨Z1656,Z5357,Z1656,Z1656⟩,⟨(R u52 Z2677 52),Z5841,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R Z7646 u28 28),(R u71 Z318 71)⟩,⟨Z1118,Z4887,Z1118,Z1118⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z5455 u102 102),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6763 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z500,Z4362,Z500,Z500⟩,⟨(R u121 Z1270 121),(R Z4990 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5574 u93 93),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4551 u102 102) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1432,Z5241,Z1432,Z1432⟩,⟨(R u109 Z2438 109),Z5687,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3575,Z7075,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,Z7416,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4800,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1724,Z5387,Z1724,Z1724⟩,⟨Z2825,(R Z5857 u117 117),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4119 u127 127),(R Z7694 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z4925,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z5493 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R Z6810 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,(R Z4413 u93 93),Z546,Z546⟩,⟨Z1326,Z5023,Z1326,Z1326⟩,⟨(R u108 Z2225 108),Z5595,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3424,Z6923,Z3424,Z3424⟩⟩,⟨⟨Z773,Z4654,Z773,Z773⟩,⟨(R u126 Z1544 126),(R Z5265 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,(R Z5703 u117 117),Z2507,Z2507⟩,⟨Z3619,Z7145,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3939,(R Z7452 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),Z4829,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1788,(R Z5412 u117 117),Z1788,Z1788⟩,⟨Z2858,(R Z6714 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z396 1),Z4255,(R Z7747 u28 28),(R u1 Z396 1)⟩,⟨Z1184,Z4949,Z1184,Z1184⟩,⟨(R u71 Z2018 71),(R Z5514 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3230,(R (R Z6843 u28 28) u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u108 Z591 108),(R Z4467 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1368,Z5048,Z1368,Z1368⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5632,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3471,Z6973,Z3471,Z3471⟩⟩,⟨⟨Z801,Z4687,Z801,Z801⟩,⟨Z1579,(R Z5306 u127 127),Z1579,Z1579⟩,⟨Z2596,(R Z5740 u102 102),Z2596,Z2596⟩,⟨Z3670,Z7204,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7259,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4735,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1641,(R (R Z5339 u93 93) u127 127),Z1641,Z1641⟩,⟨(R Z2660 u116 116),Z5805,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4035 u117 117),(R Z7578 u28 28),(R Z297 u102 102)⟩,⟨Z1082,(R Z4856 u102 102),Z1082,Z1082⟩,⟨(R u52 Z1824 52),Z5440,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2925 u116 116),(R Z6745 u68 68),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z478,Z4322,Z478,Z478⟩,⟨(R u84 Z1226 84),(R Z4976 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,(R Z5553 u93 93),Z2073,Z2073⟩,⟨Z3328,Z6885,Z3328,Z3328⟩⟩,⟨⟨Z681,(R Z4512 u127 127),Z681,Z681⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨Z2408,(R Z5657 u102 102),Z2408,Z2408⟩,⟨Z3547,(R Z7043 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7322 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4779,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z5361,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5845,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4095,Z7652,(R u71 Z325 71)⟩,⟨Z1124,Z4892,Z1124,Z1124⟩,⟨(R Z1897 u45 45),(R Z5461 u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3018,(R (R Z6783 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z515,(R Z4371 u93 93),Z515,Z515⟩,⟨(R Z1282 u93 93),Z4997,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2202,(R Z5579 u93 93),Z2202,Z2202⟩,⟨Z3378,Z6905,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),Z4602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1437 84),Z5251,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2463,Z5691,Z2463,Z2463⟩,⟨Z3591,(R Z7097 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,Z7431,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),Z4807,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1741,(R Z5399 u117 117),Z1741,Z1741⟩,⟨Z2830,(R Z5861 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z344 7),Z4203,Z7707,(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z4931,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z5497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R Z6820 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,Z4422,Z557,Z557⟩,⟨(R Z1337 u122 122),Z5036,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5601 u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3430,(R Z6936 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z779,Z4663,Z779,Z779⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨(R u57 Z2524 57),(R Z5707 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3642,Z7173,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,Z7456,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4834 u117 117),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1792,(R Z5417 u127 127),Z1792,Z1792⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6719 u68 68),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4267,(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z4953,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),(R (R Z5521 u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6849 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4486,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1373,(R Z5055 u127 127),Z1373,Z1373⟩,⟨(R u108 Z2286 108),Z5636,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3498,Z6985,Z3498,Z3498⟩⟩,⟨⟨(R Z806 u79 79),Z4702,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5314,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2611 u122 122),(R Z5744 u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3690,Z7220,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41788 ok41788)
