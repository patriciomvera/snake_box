import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s14661 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035947768579670106) (lf 155653) (lf 155653)) (lf 12282388643) (lf 1108019663920054450) (lf 126452897726548)) (node (node (lf 1140957193) (lf 6494001586253917896712) (lf 1140957193) (lf 1140957193)) (lf 106115288670369) (lf 3227927) (lf 117653516222488)) (node (node (lf 10805829787) (lf 7453250294686092181516) (lf 10805829787) (lf 10805829787)) (lf 5839151123) (lf 3457393) (lf 8412679162496524402732)) (node (node (lf 96768164659336) (lf 855785095276511268) (lf 96768164659336) (lf 96768164659336)) (lf 15772442787) (lf 1035922481624170540) (lf 7516880954))) (node (node (node (lf 1597579) (lf 1103473178908606496) (lf 1597579) (lf 1597579)) (lf 9076653869361651925158) (lf 2023607) (lf 119855827910746)) (node (node (lf 46731190542357) (lf 7453277314084833198088) (lf 46731190542357) (lf 46731190542357)) (lf 8338874188302428700867) (lf 3457325) (lf 1117019159478976536)) (node (node (lf 12886220958) (lf 828750302298767380) (lf 12886220958) (lf 12886220958)) (lf 66526426882133) (lf 3383707) (lf 1026919677798547508)) (node (node (lf 1053937981860438154) (lf 855785095679164458) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1108016365720846502) (lf 1053941278180196404) (lf 105560633147456))) (node (node (node (lf 13221798021) (lf 5682263782215928414216) (lf 13221798021) (lf 13221798021)) (lf 1414164371814629402) (lf 16577847519) (lf 1117018061242564708)) (node (node (lf 5972959257) (lf 5682263784414951669772) (lf 5972959257) (lf 5972959257)) (lf 1035945575395639430) (lf 3375425) (lf 981870486714220572)) (node (node (lf 12148056227) (lf 6272640667264605274138) (lf 12148056227) (lf 12148056227)) (lf 122060489244874) (lf 9328918552) (lf 864791189650931766)) (node (node (lf 8707709974640019669132) (lf 8781650087062056714310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1071986469458690218) (lf 1053942377691824182) (lf 119853210615892))) (node (node (node (lf 1400971) (lf 6125039683181291503624) (lf 1400971) (lf 1400971)) (lf 12953575583) (lf 3482023) (lf 85769423388696)) (node (node (lf 15944730714125) (lf 6125039685380314759180) (lf 15944730714125) (lf 15944730714125)) (lf 1663173) (lf 3440993) (lf 1035913683719208988)) (node (node (lf 1324114369164197927) (lf 891813892027105312) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 14967038111) (lf 85771235786780) (lf 1035927976699232310)) (node (lf 16040583343) (lf 16040911023) (lf 136348770959418) (lf 1117019159478976596)))) (node (node (node (node (lf 548899) (lf 1117018059967332448) (lf 548899) (lf 548899)) (lf 169328347856932) (lf 2023543) (lf 136348502523988)) (node (node (lf 3288473609) (lf 7453232278088559411208) (lf 3288473609) (lf 3288473609)) (lf 7121298999747529801888) (lf 3277083) (lf 7516880920)) (node (node (lf 14966841503) (lf 5903651739295679725588) (lf 14966841503) (lf 14966841503)) (lf 981902380672499858) (lf 3424627) (lf 1053936877919010860)) (node (node (lf 1400875) (lf 855785095410728998) (lf 1400875) (lf 1400875)) (lf 1099008066820260036) (lf 819754097556504628) (lf 125351037239354))) (node (node (node (lf 7158066364012550996100) (lf 5460866824533992112136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220161190) (lf 2039929) (lf 1053962168901124186)) (node (node (lf 99516339626117) (lf 891813890416492552) (lf 99516339626117) (lf 99516339626117)) (lf 15369543875) (lf 3424565) (lf 774704904257503260)) (node (node (lf 2886000675) (lf 7969714097152671875092) (lf 2886000675) (lf 2886000675)) (lf 66526426882073) (lf 98965106622488) (lf 1116991671688134708)) (node (node (lf 26941055131685) (lf 8781559999676346351658) (lf 26941055131685) (lf 26941055131685)) (lf 9076870067985174806694) (lf 100064886734902) (lf 1026926274868412480))) (node (node (node (lf 1630343) (lf 7010429355525432049672) (lf 1630343) (lf 1630343)) (lf 12953559197) (lf 140753999085758) (lf 1117019160754192486)) (node (node (lf 50031738724379) (lf 828743704692031500) (lf 50031738724379) (lf 50031738724379)) (lf 1777863) (lf 3547567) (lf 1053928081825890332)) (node (node (lf 12148121765) (lf 7010555466210603302938) (lf 12148121765) (lf 12148121765)) (lf 999919527894007962) (lf 126453166161944) (lf 1026920777310175286)) (node (lf 4228259887) (lf 15906726117) (lf 1116992772475125814) (lf 1117012562409111636))) (node (node (node (lf 9887652997286160605194) (lf 7010483398720960593928) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1581121) (lf 3227913) (lf 1116987273641295896)) (node (node (lf 88521223348365) (lf 7453205258689818394636) (lf 88521223348365) (lf 88521223348365)) (lf 13624713357) (lf 3424613) (lf 819749696624312364)) (node (node (lf 15503646887) (lf 7969885240535582031904) (lf 15503646887) (lf 15503646887)) (lf 1859683) (lf 1035913685531148316) (lf 1026920778115612726)) (node (lf 11879702701) (lf 974947) (lf 105562445185088) (lf 1026938369496318038)))) (node (node (node (node (lf 1204357) (lf 128650377511008) (lf 1204357) (lf 1204357)) (lf 9002857885867424759972) (lf 7986798647) (lf 1026938371845161046)) (node (node (lf 221203) (lf 828755799051681800) (lf 221203) (lf 221203)) (lf 9445602264933327044768) (lf 3162407) (lf 1117010363385823256)) (node (node (lf 53328528777241) (lf 7010456383720266088468) (lf 53328528777241) (lf 53328528777241)) (lf 6376054855) (lf 3424633) (lf 819754093865517108)) (node (node (lf 58827831894059) (lf 7305766428382346068006) (lf 58827831894059) (lf 58827831894059)) (lf 1099008066820014244) (lf 98965375320116) (lf 1035953265466703930))) (node (node (node (lf 4630585349) (lf 6124949611188743929864) (lf 4630585349) (lf 4630585349)) (lf 136902151184567) (lf 2105589) (lf 128652189450336)) (node (node (lf 98966516703364) (lf 1071957875511640072) (lf 98966516703364) (lf 98966516703364)) (lf 15369543813) (lf 3424567) (lf 819740900531290140)) (node (node (lf 12013887651) (lf 909828289731313684) (lf 12013887651) (lf 12013887651)) (lf 66526963769369) (lf 9328607256) (lf 1053941275965521972)) (node (node (lf 1351106279510458404) (lf 882809992917844030) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8121098341) (lf 963870384875814966) (lf 1116998268757999680))) (node (node (node (lf 1122437) (lf 6051225685288554807304) (lf 1122437) (lf 1122437)) (lf 864795044384964764) (lf 2105537) (lf 136348502524016)) (node (node (lf 120407194837147) (lf 7969660049559096819724) (lf 120407194837147) (lf 120407194837147)) (lf 1777801) (lf 3227975) (lf 981870487116922908)) (node (node (lf 15369412773) (lf 7969732118148251156512) (lf 15369412773) (lf 15369412773)) (lf 794709) (lf 136348502523928) (lf 1116992771199762486)) (node (lf 4228243495) (lf 15906676909) (lf 9328918586) (lf 7516979284))) (node (node (node (lf 774704907278172292) (lf 6125057697579801018376) (lf 774704907278172292) (lf 774704907278172292)) (lf 106115691421881) (lf 3293453) (lf 100062001020952)) (node (node (lf 846763051944411276) (lf 7453223273088327909388) (lf 846763051944411276) (lf 846763051944411276)) (lf 15906414733) (lf 3391851) (lf 864785692898099244)) (node (node (lf 11208532105) (lf 6494019616045590200356) (lf 11208532105) (lf 11208532105)) (lf 15504023779) (lf 810742500255236140) (lf 9150639002936354357302)) (node (lf 105564995961004) (lf 2007267) (lf 117656804573268) (lf 9150611998930776129622)))) (node (node (node (node (lf 1204359) (lf 1103473177297993736) (lf 1204359) (lf 1204359)) (lf 1499191) (lf 16712130775) (lf 117656804786262)) (node (node (lf 12013756563) (lf 8191120055436793167880) (lf 12013756563) (lf 12013756563)) (lf 14161584323) (lf 3195179) (lf 7516979224)) (node (node (lf 87045020344130017658339344) (lf 6051252713483388846100) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1108007568621101254) (lf 3539321) (lf 864790090139303988)) (node (node (lf 129204227498147) (lf 7010555475006696325162) (lf 129204227498147) (lf 129204227498147)) (lf 6912794663) (lf 98965106982964) (lf 105559559405632))) (node (node (node (lf 10000375941) (lf 7305541231908302716936) (lf 10000375941) (lf 10000375941)) (lf 16711688377) (lf 1941693) (lf 1035953267681312868)) (node (node (lf 1252047977422454802) (lf 8191246156226359771144) (lf 1252047977422454802) (lf 1252047977422454802)) (lf 1468229559387742274) (lf 3473723) (lf 864776895999770652)) (node (node (lf 55528894275619) (lf 7305631313796454940698) (lf 55528894275619) (lf 55528894275619)) (lf 6107521051) (lf 117656804573208) (lf 1026919678603984948)) (node (node (lf 6936768500368374268044) (lf 999907981276201030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1630363545429098538) (lf 1026920779659116598) (lf 117654187327572))) (node (node (node (lf 352267) (lf 828747002958528520) (lf 352267) (lf 352267)) (lf 34638576148527) (lf 3252619) (lf 864776894657298456)) (node (node (lf 981871590588432522) (lf 6493947545257412608012) (lf 981871590588432522) (lf 981871590588432522)) (lf 99740291233317385788735498) (lf 3342667) (lf 85769423945756)) (node (node (lf 125906229436549) (lf 7305658338692754096160) (lf 125906229436549) (lf 125906229436549)) (lf 53332690034775) (lf 819740903148535836) (lf 8412697182392592056374)) (node (lf 11745452199) (lf 13503521126143398363182) (lf 126453166161978) (lf 125351842578516))) (node (node (node (lf 1302663) (lf 7305649318299359805448) (lf 1302663) (lf 1302663)) (lf 106115691323553) (lf 3260687) (lf 136347495383064)) (node (node (lf 4228128799) (lf 6494019602851450667020) (lf 4228128799) (lf 4228128799)) (lf 6375989319) (lf 3244399) (lf 1035922479140995116)) (node (node (lf 12416589989) (lf 7453250307880231714852) (lf 12416589989) (lf 12416589989)) (lf 15772475619) (lf 864785695783780396) (lf 119852807913530)) (node (lf 3959873587) (lf 2023603) (lf 9060483156) (lf 1026940568519573594))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703968) (lf 286725) (lf 286725)) (lf 12282388627) (lf 2040053) (lf 128652189450324)) (node (node (lf 2214731789) (lf 828753600028393480) (lf 2214731789) (lf 2214731789)) (lf 141300197695665) (lf 3293463) (lf 6443139096)) (node (node (lf 14966595743) (lf 8781415867995595816972) (lf 14966595743) (lf 14966595743)) (lf 14698602707) (lf 3482023) (lf 981879283209945132)) (node (node (lf 101166211170440) (lf 6494019617145101828134) (lf 101166211170440) (lf 101166211170440)) (lf 1876069) (lf 94567329038380) (lf 136347495596090))) (node (node (node (lf 1335443) (lf 1103486373048336416) (lf 1335443) (lf 1335443)) (lf 1107989974287311026) (lf 16577781975) (lf 119856096346202)) (node (node (lf 46732801155093) (lf 8191147077034557440008) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 3178801) (lf 1117021358502264856)) (node (node (lf 12886220956) (lf 7010483405318030360596) (lf 12886220956) (lf 12886220956)) (lf 48934106603545) (lf 85770966892568) (lf 1035926877187506228)) (node (node (lf 1053936882281627786) (lf 972878685991010346) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1071983720075411622) (lf 98965375549492) (lf 1116998268757901376))) (node (node (node (lf 7231862348606289805445) (lf 5903624711100845686792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1414162721943142426) (lf 16577847487) (lf 1053968765970890854)) (node (node (lf 5972893705) (lf 5903624713299868942348) (lf 5972893705) (lf 5972893705)) (lf 1630405) (lf 3408193) (lf 85768350105628)) (node (node (lf 15369281699) (lf 7010510430214329516058) (lf 15369281699) (lf 15369281699)) (lf 122060489244826) (lf 125353386082328) (lf 864791190456238134)) (node (node (lf 8707709976289488437388) (lf 8191327257303536304202) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1071986469458493610) (lf 100064618741814) (lf 1026940568519524436))) (node (node (node (lf 1663115) (lf 6272613635771236352008) (lf 1663115) (lf 1663115)) (lf 12819292335) (lf 3383707) (lf 94563637493784)) (node (node (lf 18143888187405) (lf 6272613637970259607564) (lf 18143888187405) (lf 18143888187405)) (lf 1941707) (lf 3490145) (lf 810742496564248620)) (node (node (lf 12282290339) (lf 972878685319921696) (lf 12282290339) (lf 12282290339)) (lf 122610177982622) (lf 981870489734168604) (lf 1053942375477149750)) (node (lf 1450033) (lf 131407344877742) (lf 105562176651328) (lf 128650377510996)))) (node (node (node (node (lf 9518817198302440800260) (lf 1053968763756265568) (lf 9518817198302440800260) (lf 9518817198302440800260)) (lf 169328347856916) (lf 8121147495) (lf 136348770959444)) (node (node (lf 3288604689) (lf 8191102041038283653128) (lf 3288604689) (lf 3288604689)) (lf 9445602264933595545776) (lf 3293467) (lf 136347495596056)) (node (node (lf 999903581619609754) (lf 6051225691885624573972) (lf 999903581619609754) (lf 999903581619609754)) (lf 5704818709) (lf 3252619) (lf 94565516967980)) (node (node (lf 32438747504683) (lf 882806693175001126) (lf 32438747504683) (lf 32438747504683)) (lf 1099008066820260004) (lf 98965375107124) (lf 126450683084858))) (node (node (node (lf 872488965) (lf 5682227753418909384712) (lf 872488965) (lf 872488965)) (lf 106115288719541) (lf 206716307161176) (lf 119856096477274)) (node (node (lf 810733704834072708) (lf 909828288926007304) (lf 810733704834072708) (lf 810733704834072708)) (lf 15369543875) (lf 3473717) (lf 810733700471226396)) (node (node (lf 11208532131) (lf 8191075026037589147668) (lf 11208532131) (lf 11208532131)) (lf 66526963769429) (lf 98965375057944) (lf 981883681256456244)) (node (node (lf 26941055131661) (lf 855785096081817648) (lf 26941055131661) (lf 26941055131661)) (lf 7584145509) (lf 864791193073483830) (lf 1035933474257371200))) (node (node (node (lf 1122313) (lf 7305577260705321746440) (lf 1122313) (lf 1122313)) (lf 12685058221) (lf 140753998954686) (lf 128651921064042)) (node (node (lf 85231410240267290920763402) (lf 7010429357724455305228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14564253833) (lf 3195205) (lf 85769423847452)) (node (node (lf 11611185285) (lf 855785094605422618) (lf 11611185285) (lf 11611185285)) (lf 794715) (lf 128652189450264) (lf 1035927976699134006)) (node (lf 3154468903) (lf 1941739) (lf 9060384826) (lf 125351037239380))) (node (node (node (lf 10537246853) (lf 7305631303900850290696) (lf 10537246853) (lf 10537246853)) (lf 175926223028272) (lf 3293449) (lf 98962489376792)) (node (node (lf 720662262378037388) (lf 7969714092754625363980) (lf 720662262378037388) (lf 720662262378037388)) (lf 15906463885) (lf 3457381) (lf 94563637608492)) (node (node (lf 8486322024707295297670) (lf 8191327234213792120864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6913040483) (lf 1053928084040663068) (lf 9150611981338590085174)) (node (lf 106114751783085) (lf 811091) (lf 1035933476472012864) (lf 117655261151318)))) (node (node (node (node (lf 1335429) (lf 1117021358502264928) (lf 1335429) (lf 1335429)) (lf 9002857885867424759956) (lf 7986667575) (lf 1026938372113596502)) (node (node (lf 10403094675) (lf 7010528434717234380808) (lf 10403094675) (lf 10403094675)) (lf 4765294659) (lf 3211559) (lf 125351037239320)) (node (node (lf 53330676293661) (lf 7305604288900155785236) (lf 53330676293661) (lf 53330676293661)) (lf 999917878962176198) (lf 3449251) (lf 819754094670823476)) (node (node (lf 58827831861283) (lf 7453340380972290916390) (lf 58827831861283) (lf 58827831861283)) (lf 1892455) (lf 963869285364187188) (lf 125351842578490))) (node (node (node (lf 2483134469) (lf 6272523563778688778248) (lf 2483134469) (lf 2483134469)) (lf 16711622839) (lf 2105581) (lf 9060614240)) (node (node (lf 3691192339) (lf 7305766411889671651336) (lf 3691192339) (lf 3691192339)) (lf 15369543813) (lf 3359035) (lf 8412535038512355262492)) (node (node (lf 15235113123) (lf 6051252716781923729434) (lf 15235113123) (lf 15235113123)) (lf 16711885015) (lf 105562176487448) (lf 98963563479092)) (node (node (lf 97318390292621) (lf 891817192172601406) (lf 97318390292621) (lf 97318390292621)) (lf 1925227) (lf 981884783385329718) (lf 8486529200181396406336))) (node (node (node (lf 1138699) (lf 6125012661583527231496) (lf 1138699) (lf 1138699)) (lf 1564735) (lf 17249018049) (lf 136348770959472)) (node (node (lf 120407060603027) (lf 5903651734897633214476) (lf 120407060603027) (lf 120407060603027)) (lf 118760544960648) (lf 3260743) (lf 1026906483659112476)) (node (node (lf 15369281669) (lf 6494001599448057430048) (lf 15369281669) (lf 15369281669)) (lf 794653) (lf 136348770959384) (lf 8486466144289054965814)) (node (lf 11879702699) (lf 1941677) (lf 125353386082362) (lf 136347495694420))) (node (node (node (lf 9961593105864873607178) (lf 6272631650169745866760) (lf 9961593105864873607178) (lf 9961593105864873607178)) (lf 106115691421873) (lf 3162383) (lf 100063074762776)) (node (node (lf 846764701413179532) (lf 6272640659568023879692) (lf 846764701413179532) (lf 846764701413179532)) (lf 129755929673868) (lf 3441003) (lf 981879282807242796)) (node (node (lf 12416589991) (lf 828755800930730020) (lf 12416589991) (lf 12416589991)) (lf 15772459235) (lf 819749699509993516) (lf 1116992771199991862)) (node (lf 1466419) (lf 2007251) (lf 117657073008724) (lf 9150621006130030886998)))) (node (node (node (node (lf 1335431) (lf 1103486371437723656) (lf 1335431) (lf 1335431)) (lf 4228309031) (lf 16712130743) (lf 117657073221718)) (node (node (lf 14161240211) (lf 8781415865796572561416) (lf 14161240211) (lf 14161240211)) (lf 15235326147) (lf 3309867) (lf 136347495694360)) (node (node (lf 106113677910173) (lf 6125039689778361270292) (lf 106113677910173) (lf 106113677910173)) (lf 1108007568553951430) (lf 3187075) (lf 864790090944610356)) (node (node (lf 129204361715875) (lf 7305703380186586021930) (lf 129204361715875) (lf 129204361715875)) (lf 131407143526599) (lf 1026919680415924276) (lf 1026926274868314176))) (node (node (node (lf 13221601413) (lf 7453115184498247565320) (lf 13221601413) (lf 13221601413)) (lf 1116998273120780468) (lf 140753864851644) (lf 1053967666190827620)) (node (node (lf 2214797333) (lf 8781541966586139164680) (lf 2214797333) (lf 2214797333)) (lf 12027736550504854511682) (lf 3522875) (lf 864776896805077020)) (node (node (lf 55528894341157) (lf 7969714100451206758426) (lf 55528894341157) (lf 55528894341157)) (lf 52232909840411) (lf 119855827861528) (lf 1035926877858742324)) (node (node (lf 8707709976289488486564) (lf 972888582535184458) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 131407546245323) (lf 1026920779927552054) (lf 1026938369496236116))) (node (node (node (lf 614411) (lf 7010456377123196321800) (lf 614411) (lf 614411)) (lf 11732417495893935505438) (lf 3260675) (lf 85767544340504)) (node (node (lf 1286173) (lf 828747003226963980) (lf 1286173) (lf 1286173)) (lf 14698504387) (lf 3211615) (lf 1116978477548699676)) (node (node (lf 8412526040113556504708) (lf 828755800662294560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12913148743045081579550) (lf 819740903416971292) (lf 8486484158687564480566)) (node (lf 12819226795) (lf 13503516619794991923246) (lf 128651921014842) (lf 1117018059967332436))) (node (node (node (lf 1433735) (lf 8191093033839028895752) (lf 1433735) (lf 1433735)) (lf 141300197744817) (lf 3293455) (lf 1026926274868150296)) (node (node (lf 253979) (lf 828755799320117260) (lf 253979) (lf 253979)) (lf 1728595) (lf 3285391) (lf 1053936877918912556)) (node (node (lf 11879620745) (lf 8781415881189735350308) (lf 11879620745) (lf 11879620745)) (lf 15504007363) (lf 94567060373548) (lf 6443139130)) (node (lf 12282405043) (lf 1859795) (lf 9328918612) (lf 1035947767908532314))))) (node (node (node (node (node (lf 548869) (lf 1053967664244621408) (lf 548869) (lf 548869)) (lf 819754100241744018) (lf 2007269) (lf 9060614228)) (node (node (lf 3288473613) (lf 7010510420318724866056) (lf 3288473613) (lf 3288473613)) (lf 141300197695649) (lf 3195163) (lf 125351037141016)) (node (node (lf 12819095707) (lf 7010555458514021908492) (lf 12819095707) (lf 12819095707)) (lf 14698569923) (lf 3359091) (lf 1026915279752134700)) (node (node (lf 101166882275464) (lf 7010528451209908797478) (lf 101166882275464) (lf 101166882275464)) (lf 6778560549) (lf 1116987274916986924) (lf 1026938369496236090))) (node (node (node (lf 1597587) (lf 1103473179177041956) (lf 1597587) (lf 1597587)) (lf 1107986675685277862) (lf 16577781943) (lf 1026940571136852058)) (node (node (lf 46732801187861) (lf 8781442887394336833544) (lf 46732801187861) (lf 46732801187861)) (lf 1459221259480481796) (lf 3375413) (lf 136347495825432)) (node (node (lf 2617548835) (lf 7305631310497920057364) (lf 2617548835) (lf 2617548835)) (lf 66526963769431) (lf 85771235328024) (lf 1053941275965423668)) (node (node (lf 1053937981793255562) (lf 8781532978078582079530) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1108012517094375590) (lf 1116991672963498036) (lf 963875879816708160))) (node (node (node (lf 1122439) (lf 6124985639985762959368) (lf 1122439) (lf 1122439)) (lf 12953559221) (lf 16040845503) (lf 126452897808486)) (node (node (lf 18143619751945) (lf 6051198665889813790732) (lf 18143619751945) (lf 18143619751945)) (lf 14564253893) (lf 3440961) (lf 1026906483659014172)) (node (node (lf 99517413499043) (lf 6494019610548032061466) (lf 99517413499043) (lf 99517413499043)) (lf 122060489179290) (lf 125353654517784) (lf 981884780365381686)) (node (lf 3288719403) (lf 1062978719843958954) (lf 100064887177270) (lf 1035947767908483156))) (node (node (node (lf 80999653353768227677749252) (lf 6493974564656153624584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12819292319) (lf 3178761) (lf 94564442800152)) (node (node (lf 2214830101) (lf 7010483400919983849484) (lf 2214830101) (lf 2214830101)) (lf 1663117) (lf 3514795) (lf 810742497369554988)) (node (node (lf 15503515811) (lf 7305766425083811184672) (lf 15503515811) (lf 15503515811)) (lf 6510338081) (lf 85771235885084) (lf 100063075106870)) (node (lf 62126769446957) (lf 7584210993) (lf 105562445086784) (lf 1117021358502264916)))) (node (node (node (node (lf 1106053) (lf 126451354222688) (lf 1106053) (lf 1106053)) (lf 1387137825643986964) (lf 8121147479) (lf 981902375571374166)) (node (node (lf 172051) (lf 8781397851398063046664) (lf 172051) (lf 172051)) (lf 9445602264933595545760) (lf 3326235) (lf 117654187327512)) (node (node (lf 1318945) (lf 6272586620770541846548) (lf 1318945) (lf 1318945)) (lf 1761367) (lf 3375481) (lf 1116987273641721900)) (node (node (lf 32438613270563) (lf 891813892429758502) (lf 32438613270563) (lf 32438613270563)) (lf 1099004218327990436) (lf 864790093561856052) (lf 7516979258))) (node (node (node (lf 1409359877) (lf 5903588682303826657288) (lf 1409359877) (lf 1409359877)) (lf 12416639157) (lf 1153058410315284696) (lf 1117012563684425818)) (node (node (lf 85771907383428) (lf 972878683709308936) (lf 85771907383428) (lf 85771907383428)) (lf 1876165) (lf 3522869) (lf 810733701276532764)) (node (node (lf 11476967587) (lf 828753600833699860) (lf 11476967587) (lf 11476967587)) (lf 53332287332377) (lf 100064618266648) (lf 1026919677798645812)) (node (node (lf 24741897609229) (lf 7305766433879904206896) (lf 24741897609229) (lf 24741897609229)) (lf 8121016421) (lf 100064618512438) (lf 1053947873035288640))) (node (node (node (lf 1188963496839159812) (lf 7969660047360073564168) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12685058205) (lf 140753462083774) (lf 128652189499498)) (node (node (lf 85232590831888008332066826) (lf 7305577262904345001996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1777861) (lf 3162439) (lf 1116978477548601372)) (node (node (lf 15369347237) (lf 891813891624452122) (lf 15369347237) (lf 15369347237)) (lf 745557) (lf 9060614168) (lf 1053942375477051446)) (node (lf 4228243499) (lf 15906726061) (lf 9328820282) (lf 126450683084884))) (node (node (node (lf 11610988677) (lf 7969714090555602108424) (lf 11610988677) (lf 11610988677)) (lf 175926223028256) (lf 3195149) (lf 98963563118616)) (node (node (lf 846764701413228692) (lf 6272631652368769122316) (lf 846764701413228692) (lf 846764701413228692)) (lf 1941701) (lf 3539301) (lf 94564442914860)) (node (node (lf 11879637157) (lf 6272640672762163413028) (lf 11879637157) (lf 11879637157)) (lf 7181475939) (lf 85771236016156) (lf 1035927977370370102)) (node (lf 12953460911) (lf 1666396739890462770) (lf 1035933476740448320) (lf 1117010363385905238)))) (node (node (node (node (lf 1597573) (lf 136347495825504) (lf 1597573) (lf 1597573)) (lf 9002857884217955877012) (lf 2040055) (lf 1035945571099918422)) (node (node (lf 12013707411) (lf 7305676339897124077576) (lf 12013707411) (lf 12013707411)) (lf 5033730115) (lf 3227943) (lf 126450683084824)) (node (node (lf 53330676293657) (lf 7453178241490100633620) (lf 53330676293657) (lf 53330676293657)) (lf 1108007568621101266) (lf 3473785) (lf 98961684119604)) (node (node (lf 90067113590792198824411146) (lf 8191327237512327004198) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449927751) (lf 963869285632622644) (lf 126451354222650))) (node (node (node (lf 4630618117) (lf 6493884492663606050824) (lf 4630618117) (lf 4630618117)) (lf 12953526453) (lf 2105533) (lf 136348502524000)) (node (node (lf 5838921753) (lf 7453340364479616499720) (lf 5838921753) (lf 5838921753)) (lf 1468220762757849154) (lf 3391803) (lf 85767544586268)) (node (node (lf 8338730055520019054755) (lf 6272613645666841002010) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16644776150) (lf 9060384792) (lf 1116991671688233012)) (node (node (lf 103915460059301) (lf 909831590682116158) (lf 103915460059301) (lf 103915460059301)) (lf 61030076604459) (lf 100064618610742) (lf 1026926275673751616))) (node (node (node (lf 106507) (lf 6272586614173472079880) (lf 106507) (lf 106507)) (lf 35738356244535) (lf 3187075) (lf 819740897712504856)) (node (node (lf 711654513434574986) (lf 6051225687487578062860) (lf 711654513434574986) (lf 711654513434574986)) (lf 1663051) (lf 3293511) (lf 1035913683048071196)) (node (node (lf 99517413499013) (lf 828753601639006240) (lf 99517413499013) (lf 99517413499013)) (lf 696349) (lf 810733703893778460) (lf 963870383332311094)) (node (lf 12819243183) (lf 1957999) (lf 125353654517818) (lf 1035953265466703956))) (node (node (node (lf 1302667) (lf 6493992579054663139336) (lf 1302667) (lf 1302667)) (lf 106115691389105) (lf 3211535) (lf 1116992771199516696)) (node (node (lf 2214846491) (lf 828753600296828940) (lf 2214846491) (lf 2214846491)) (lf 5302214727) (lf 3457387) (lf 94564443127852)) (node (node (lf 11879637129) (lf 7010528450110397169700) (lf 11879637129) (lf 11879637129)) (lf 15369789635) (lf 94567060160556) (lf 105558753935418)) (node (lf 3691421747) (lf 2023651) (lf 119855827861588) (lf 9150639020528540401750)))) (node (node (node (node (lf 1204363) (lf 1103469879568367636) (lf 1204363) (lf 1204363)) (lf 11437512784544503578662) (lf 2023655) (lf 1117010364392734806)) (node (node (lf 1220629) (lf 7010555456314998652936) (lf 1220629) (lf 1220629)) (lf 14161600707) (lf 3375405) (lf 1035953265466703896)) (node (node (lf 105563922088092) (lf 6272613642368306118676) (lf 105563922088092) (lf 105563922088092)) (lf 1777753) (lf 3219847) (lf 981883680853753908)) (node (node (lf 783720904639398026) (lf 7453277332776530870314) (lf 783720904639398026) (lf 783720904639398026)) (lf 131407143297191) (lf 1035926879402246196) (lf 1035933474257272896))) (node (node (node (lf 11074183301) (lf 8190984947447971807240) (lf 11074183301) (lf 11074183301)) (lf 34638576050203) (lf 17248936159) (lf 125353386180708)) (node (node (lf 1677893641) (lf 8191264170624869285896) (lf 1677893641) (lf 1677893641)) (lf 15503777987) (lf 3277119) (lf 8412580074508629049372)) (node (node (lf 55528894275589) (lf 6272631660065350516762) (lf 55528894275589) (lf 55528894275589)) (lf 122610245066907) (lf 119856096296984) (lf 100061195747382)) (node (node (lf 8707655931444491223180) (lf 999917876880851032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 131407411962059) (lf 1035927978913873974) (lf 117655261069396))) (node (node (node (lf 1155211) (lf 7305604282303086018568) (lf 1155211) (lf 1155211)) (lf 12953575607) (lf 3318163) (lf 85768349646872)) (node (node (lf 18143888236565) (lf 7305604284502109274124) (lf 18143888236565) (lf 18143888236565)) (lf 15772246211) (lf 3318163) (lf 8486529180390187106332)) (node (node (lf 1324087980348203042) (lf 855785095008075808) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14967070935) (lf 85771235573788) (lf 981884781841825846)) (node (lf 16040452267) (lf 16040943847) (lf 9060614202) (lf 1053968763756265556))) (node (node (node (lf 1433759) (lf 8781388844198808289288) (lf 1433759) (lf 1433759)) (lf 106115557171377) (lf 3326223) (lf 105560632983576)) (node (node (lf 4228112411) (lf 7010528436916257636364) (lf 4228112411) (lf 4228112411)) (lf 5839167571) (lf 3309935) (lf 94565516869676)) (node (node (lf 12416491657) (lf 7010555471708161441828) (lf 12416491657) (lf 12416491657)) (lf 15504007331) (lf 94567328809004) (lf 125351037141050)) (node (lf 12148170915) (lf 1859763) (lf 125353386082388) (lf 119854284406874))))) (node (node (node (node (node (lf 286739) (lf 125351842578528) (lf 286739) (lf 286739)) (lf 1482805) (lf 2007221) (lf 9329049684)) (node (node (lf 2214731785) (lf 7305658325498614562824) (lf 2214731785) (lf 2214731785)) (lf 141300197630113) (lf 3244315) (lf 126450682986520)) (node (node (lf 14966579355) (lf 855785093665898508) (lf 14966579355) (lf 14966579355)) (lf 14698569875) (lf 3391859) (lf 1035922479141093420)) (node (node (lf 101166882259080) (lf 8781415882289246978086) (lf 101166882259080) (lf 101166882259080)) (lf 1603336999258325028) (lf 819754097288069172) (lf 119853210615866))) (node (node (node (lf 1597603) (lf 1103500667370799146) (lf 1597603) (lf 1597603)) (lf 1107989974287311014) (lf 16577650871) (lf 1035947770123173978)) (node (node (lf 99516339626131) (lf 882806691161735176) (lf 99516339626131) (lf 99516339626131)) (lf 1614019) (lf 3391797) (lf 774704903452196892)) (node (node (lf 2885984291) (lf 7453205263087864905748) (lf 2885984291) (lf 2885984291)) (lf 53332287348761) (lf 94567328481304) (lf 98963563380788)) (node (node (lf 1417261) (lf 8781541985277836836906) (lf 1417261) (lf 1417261)) (lf 1108016365720617126) (lf 100064618299446) (lf 981890278326222912))) (node (node (node (lf 1368199) (lf 828743704423596040) (lf 1368199) (lf 1368199)) (lf 12953559213) (lf 140753999085790) (lf 1117019160485757030)) (node (node (lf 1269787) (lf 6272559594774731063308) (lf 1269787) (lf 1269787)) (lf 13356277897) (lf 3522881) (lf 1035913683047972892)) (node (node (lf 125905692565667) (lf 7010528444612839030810) (lf 125905692565667) (lf 125905692565667)) (lf 120410617757850) (lf 126452897726488) (lf 100062001266742)) (node (lf 3288719399) (lf 1071985919098699946) (lf 1116992772206690358) (lf 119854284357716))) (node (node (node (lf 9887652990688889487364) (lf 828750301493461000) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 864796144030826654) (lf 3211529) (lf 94565516541976)) (node (node (lf 88521223397525) (lf 7305631306099873546252) (lf 88521223397525) (lf 88521223397525)) (lf 15906463941) (lf 3539297) (lf 819749695819005996)) (node (node (lf 15503581351) (lf 7969876233336327274528) (lf 15503581351) (lf 15503581351)) (lf 1585320401457315872) (lf 1026906486276390940) (lf 1116992771199860790)) (node (lf 11216124835161333678096) (lf 202317723713584) (lf 105562176749632) (lf 136347495825492)))) (node (node (node (node (lf 1138821) (lf 1117019159478976608) (lf 1138821) (lf 1138821)) (lf 101716973625493) (lf 8121147447) (lf 117656804655190)) (node (node (lf 1812111379) (lf 6494019600652427411464) (lf 1812111379) (lf 1812111379)) (lf 9445602264933595480224) (lf 3244321) (lf 1026938369496236056)) (node (node (lf 35736342732825) (lf 6493947549655459119124) (lf 35736342732825) (lf 35736342732825)) (lf 5973401671) (lf 3408249) (lf 1035922479812231212)) (node (node (lf 58827831877675) (lf 909828290939273254) (lf 58827831877675) (lf 58827831877675)) (lf 9003074083391570215076) (lf 98965106884660) (lf 136347495694394))) (node (node (node (lf 2483101701) (lf 6051162634893771505672) (lf 2483101701) (lf 2483101701)) (lf 12953526455) (lf 1153058410315284664) (lf 126452897726560)) (node (node (lf 98966046916740) (lf 999900281473581064) (lf 98966046916740) (lf 98966046916740)) (lf 1613957) (lf 3359031) (lf 819740899725983772)) (node (node (lf 11476983971) (lf 891813891221798932) (lf 11476983971) (lf 11476983971)) (lf 66526426865689) (lf 9060171800) (lf 1035926877187604532)) (node (node (lf 26941055082509) (lf 7453340386469849055280) (lf 26941055082509) (lf 26941055082509)) (lf 8121098343) (lf 100064886947894) (lf 105560633245760))) (node (node (node (lf 145136608681988) (lf 8191020976244990836744) (lf 145136608681988) (lf 145136608681988)) (lf 12684992669) (lf 2105593) (lf 1117021359777448042)) (node (node (lf 85232590957989897410068490) (lf 7453151215494289850380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14564237449) (lf 3211591) (lf 963856088607408156)) (node (node (lf 12148056197) (lf 909828290133966874) (lf 12148056197) (lf 12148056197)) (lf 745501) (lf 9329049624) (lf 100063075008566)) (node (lf 7449468971) (lf 1941733) (lf 9060483130) (lf 128649974775892))) (node (node (node (lf 11611119757) (lf 8191075019440519381000) (lf 11611119757) (lf 11611119757)) (lf 175926222913568) (lf 3260685) (lf 100061195714584)) (node (node (lf 846764701413228684) (lf 7010501415318493364236) (lf 846764701413228684) (lf 846764701413228684)) (lf 1941645) (lf 3359083) (lf 864785692092792876)) (node (node (lf 12416508069) (lf 7010510435711887654948) (lf 12416508069) (lf 12416508069)) (lf 7181492323) (lf 1116978478823964700) (lf 9150620988537844842550)) (node (lf 12953460909) (lf 2023669) (lf 1116998270033264704) (lf 8634103164865969160278)))) (node (node (node (node (lf 1138823) (lf 1103463281693196296) (lf 1138823) (lf 1138823)) (lf 9002857885867424645268) (lf 16712130791) (lf 1035945571368353878)) (node (node (lf 14161191059) (lf 7453250292487068925960) (lf 14161191059) (lf 14161191059)) (lf 5033746499) (lf 3309863) (lf 128649974775832)) (node (node (lf 53330676293649) (lf 7969687075554907602964) (lf 53330676293649) (lf 53330676293649)) (lf 1108004270019068102) (lf 3506553) (lf 98962489425972)) (node (node (lf 129204361732267) (lf 828759099868315690) (lf 129204361732267) (lf 129204361732267)) (lf 7449927719) (lf 981883684142137396) (lf 981890277923520576))) (node (node (node (lf 10000343173) (lf 7010393326728413020168) (lf 10000343173) (lf 10000343173)) (lf 16711622837) (lf 2007229) (lf 136348770959456)) (node (node (lf 1252030385236410386) (lf 7453376393276635529224) (lf 1252030385236410386) (lf 1252030385236410386)) (lf 1468229558850871362) (lf 3440955) (lf 85768349892636)) (node (node (lf 1351717) (lf 6493974574551758274586) (lf 1351717) (lf 1351717)) (lf 1794139) (lf 9328820248) (lf 8486529193584326639668)) (node (node (lf 97318390243469) (lf 972886383511928902) (lf 97318390243469) (lf 97318390243469)) (lf 1630363545429098570) (lf 100064887046198) (lf 1035933474928508992))) (node (node (node (lf 221195) (lf 6493947543058389352456) (lf 221195) (lf 221195)) (lf 35738356244527) (lf 3195139) (lf 85765799510040)) (node (node (lf 981870491076804746) (lf 6272586616372495335436) (lf 981870491076804746) (lf 981870491076804746)) (lf 12175256455500754599946) (lf 3195211) (lf 1053928081825988636)) (node (node (lf 125906229502117) (lf 7231871362397781671968) (lf 125906229502117) (lf 125906229502117)) (lf 1826911) (lf 810733704162213916) (lf 981884780768084022)) (node (lf 16040468655) (lf 62129856929895) (lf 126452897726522) (lf 1053967664244621396))) (node (node (node (lf 1433739) (lf 7010501413119470108680) (lf 1433739) (lf 1433739)) (lf 106115691389089) (lf 3244303) (lf 125351036928024)) (node (node (lf 270367) (lf 7010510422517748121612) (lf 270367) (lf 270367)) (lf 7449731147) (lf 3539307) (lf 1026915279752036396)) (node (node (lf 12416508041) (lf 7305676355290286866468) (lf 12416508041) (lf 12416508041)) (lf 15369789603) (lf 94567328596012) (lf 105559559241786)) (node (lf 3959857203) (lf 2023635) (lf 119856096297044) (lf 1117010363386036310)))) (node (node (node (node (lf 1335435) (lf 1103486372243030036) (lf 1335435) (lf 1335435)) (lf 855785096552530086) (lf 2023639) (lf 1117010364661170262)) (node (node (lf 29139004497941) (lf 7305703361494888349704) (lf 29139004497941) (lf 29139004497941)) (lf 15235342531) (lf 3440941) (lf 1117018059967332376)) (node (node (lf 10805821596) (lf 6493974571253223391252) (lf 10805821596) (lf 10805821596)) (lf 53332287348821) (lf 3416479) (lf 98962489638964)) (node (node (lf 8633859947400709554314) (lf 8781442906086034505770) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1108016365720846534) (lf 1035926879670681652) (lf 1053947873035190336))) (node (node (node (lf 13221666949) (lf 8781280757807751200776) (lf 13221666949) (lf 13221666949)) (lf 1414164371814629418) (lf 17248936127) (lf 1117018060974129252)) (node (node (lf 2214797321) (lf 8191327221019652587528) (lf 2214797321) (lf 2214797321)) (lf 15503909063) (lf 3350935) (lf 963856087936303132)) (node (node (lf 11611185315) (lf 6493992588950267789338) (lf 11611185315) (lf 11611185315)) (lf 122610245001371) (lf 9060483096) (lf 100062001053750)) (node (node (lf 8707709976289488486540) (lf 8191327255104513048646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1071986469458690250) (lf 1035927979182309430) (lf 1117010363385823316))) (node (node (node (lf 1269899) (lf 7453178234893030866952) (lf 1269899) (lf 1269899)) (lf 12953575599) (lf 3449251) (lf 1026906483658555416)) (node (node (lf 18143888236557) (lf 7969687071156861091852) (lf 18143888236557) (lf 18143888236557)) (lf 15772377291) (lf 3408225) (lf 1026906484464451612)) (node (node (lf 1324114368627269666) (lf 882806692772347936) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14967070879) (lf 85770967351324) (lf 1026920777310273590)) (node (lf 12819226791) (lf 16040943791) (lf 9329049658) (lf 126451354222676))) (node (node (node (lf 95668115947654) (lf 6272640657369000624136) (lf 95668115947654) (lf 95668115947654)) (lf 106115557105825) (lf 3162391) (lf 1116998268757737496)) (node (node (lf 6375596059) (lf 7305676342096147333132) (lf 6375596059) (lf 6375596059)) (lf 5839151171) (lf 3408241) (lf 1116987273641623596)) (node (node (lf 12416589961) (lf 7453277329477995986980) (lf 12416589961) (lf 12416589961)) (lf 15772442819) (lf 94567328907308) (lf 126450682986554)) (node (lf 12148170899) (lf 1728691) (lf 125353654517844) (lf 1117012562409160794))))))
set_option maxRecDepth 524288 in
private def p14661 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ac29e81b7013e056c312813b1232037c462490f835606b4071893702f224ca485c05d00be23040d581ad121e05e4485490d835a06a448248ef80c6018402f8347068a0fec1e38451088a0a3a46cc05d00be06b40d488d891c723bc0d5897c918f063c314c061121a18a406f80e1123918a6486805d00c2231c06e88e28ad718a42b5496d92ea086c4b64591813a03c22b0c5610b2214ac05285368b23028404f85908ac314942ab80a30ac1288e511856f06aa182a511c24900ba0074007805f046a288a49fc05d00c2017c46a893d035624fa51ac1b90b0928ce228844a91cb092c4724a3187a628b6123805d00c228b2517c18f04860ee449ac4eb0971243602e806100be235c49a80e3121926d617a89b48c5303243144a2d83de06fa472c1490381232e465892301c22392502c407140928ae031805f105927b620389ec9453017402f80ee9197037406f88ca91d70384475482d86060d741a44133826204cc200408b810a022c4164a27820601fa512c12d03390e1e1b683868a17142c4e3431380920c4a238c1ab00aa11c42884a23815e03c2510c3cf0711287e1e583c083ab07541334a1d810e119a50dc041005128660fd824d042513164f084c4942f01bc0794a1582920842509c453087528461818342941f024c06a41b583ba06d2506c9e307ea0e2a505c4ad04112826213831a940f09140a88216940b091421d4a03848a084a500c2df068d27de16f834093d70ddc01449dd8a1e10aa285c50b04d9273e0fb824289a3134427949cd83de0a2a24bc05b05ee125a4dac297124f0adc232c465009d23a60188089009d1d6e1bc83be8a0b075c1f1429f87a60bca13fc09901a906de1e4850481d301bc07740b187021d6a038c27f050201c40748039036e02c214ec29f053a1002290c2ed08d51476126821089b313644da446b850e09fc21d415d824a11ac4fb815c8a3707ec108427d84fa10ea289c3cb0789142622884488213042413340b1815a02c404a82108a0b0dcc1e2450383ee08fa27ec4950e0a08fa27ac209094e130c13544ef814e050401441e183c2099a274c3ed094907860f08446837b107c22341b9837a10e40dc4459879610ea14dc2ad079e277c1c4429985360a64200420f841e089e01e80ae843f087c1fc822682c305844fe82b6832b016c22c40cf80b2065205bc0f7016d032e02b80ca819b015c066406580ae033a02ac05500c90b5e02d82d680d3015403442d980b60b6220cc4030831139628985088963144c25844c98a2613a224bc51b092d131e26484c68977132425d44ad899212b2271c4e509c513ae28184f489bb140c27543ed8a420fb2265c52109dd116e26e84fc810f147404344578a3a132a1f6c50507d9002e22d800a810f115c005404d810e01320cfc061033d233e20189dc836b01840da438b880a0e2a10ac407042905ae023816a834b01840d2419d80c206723aec0611399068e03081a2871310141c44391880a0e421c6c40507190e3e202838e8427101c1094217880e085a108c407042110be201842e81ab017c06a40d780be035a08cc3cf0875013608c804c8eb70dfc014451f8956128628184a0885b0a1421d83cf046a056a20cc333083210b2160c2c101be037446742c191d20384493429180920b02144c291086a0a2226cc21b131d12fe25f84d8899b01844e744798eb61d741d5875880e711e40394465899a1192280c1cb0a01141e26784d78a3a135a22cc08905ea116223ec47d00e511ce03984730a3613ee232804e892f11cc039448393d6057a23fc51f0a0e0fb2235c02f009902de05f8087038e02dc26e849702ba001c001847e816f11ac24180b6897b13ec25e49f9801601cc4fc84568937137424d447588ea01ca234c50b04dd04662348118832b08f40ca451180b2065225ac51f096911c624d84dd08e1142e26284d18a26144223dc47b00e512ce05d820a894707dc105446384d6118c259416d82da088224cc9ef041112560fb8208892307dc248448f8a161252234c48f0a1611a20f3c4a303cd12461048705048111b629084b280cf01540d7806688bb147423644558a3a1262002c491092e115422e846509aa001223bc47700e51166039847308ee115422c846509a20016002804e93ff142c26849fd892e137426a49fb8252057a05bc04d000202da240c50b0901001600282b680e301740748070891313ec24449f793ee1242242c51d0909133628d84cc93f3147423a447f816e013423f89f78a3611920d0c061034127d622e849689e3147c27849eb892e01cc22e847a8343076c0d0450182520572038c03900e11186230850093b705444ed40d980be0362382c9eb09651bde37b870493cb279425949f383ee27c6215820b13df143c253c51f094d27b6126843a88c7118c26044af822a09b2254c521095d117e254826d08be13124f5c521094927a60fa820a8def0d4437b45098a120fb24f3c41508912796290850c93c7100c21649e18a2612a24efc3f113a1067e0ec819e93bb113c21741b5825a06d40ce49db880e08d4122821086331144123843a86270c641fb831293b3103c198842a93af0f4c1f989d5849e10ea4e9c3f313a3092421d49cf83ba06824e6c12f0339272e2068329085527264e487d106421faa4e4c32506561ef24e3c40f085527160fc8255047d) (q (ReplayFast.packedGroup 6 0x1e083800682af092c0ab41d9889e279a02cc1d90eb9015e02b8059139d239e0ee807e8a13107c28444d189a210aa46fc3fd074918161b983c907150016044860500091e461ae8a1081c70ec41d787908137038c475893a800f026c003419f820e283a097c12f033d23761e5837f05ba0efa095c12b02d5236602b809101f627e2191c323064e0ca43e948d791ae17e419285f091af0cac190860e8bd701ec2f540f78926057a071c0e301ba237a062c1e504dd00b6062802d009b03dc026428380b204a4043427d850609f246ac18f1389234e05f8924919f103421548c5839627ea456c267116521be12381c290d300640068407015d213e28784a713d1211e1b8838a874f0fec1fa831687470e9c1fa83a2908b02fc4af40e1908a24e407088e6908b038c06e88dc85d30cfc17480ea8c6f02f4492463185be0efa283c50705ad188e119833c8c0b002400189268c070a9422b84668bef18141a886328b1b01142c6449788a608e424b43d9883608c41ec44f583ea13d22cec4150b3917ae1e583e28b57012402288bf061e22e2052c415014a167622789e281830304456458d8a8e16342c9c0bb108d16362a3804510cd151e05f80bd124114d61cc83971381139e30783510be10296052855489c3003400d83cf07a6056a26fc24f142d029627384df067a08cc20a85b7046e0c740248047008a00640068547014a04542cc858d015e14d42d58593014613844278445074d163602380450032003405d80af1089029620a833d0b6e139c26f8237008e011400c800d0b1a16742f580af0a6a02942d5c049008a006400680af0a6a028c1cc884a8b3b0cf411b84150b6e163411984e70a8e137c0248047008a006400683a7015e14d4051884f108a11142c9c0450032003405785350146086c42445478b6a04542d544e789be01e420a833d0b6e04841198237089e0c74022886f0a8e10642c984e68a8f0114024886b008e21841cc852d0a8e086c1d3844510d1137e19e8233082a16dc11b831d008e01142ce85f70a7e14cc29684df0a5117de18e833d046e10542db82330b3a139c199859289cf011c022858f0bf216b42f184df86ce07d426f84e7094e131c104826f026e17ce0f181808b27006400680af00f2048402480470b26028c492891b073213842f983a68b27164c05a85868be7011c495891b088a248c10d83510b69167620a85b70a6a02fc1a8853e89c318bc2a385eb0b3a16f4300811503ea028c1b3820b13c21382052c0a31089028605080a48a6b14d42fc81150bc517560248045115202fc4b045d1808e07ec11245558a7e126e1a8853489170d442d644718092011c237c37107490cf620a88ce80ab011c12e821e800b00140af4007867a0362000c23d035601540658001000e11c202ac48b0912126c23780cf00060152238c1c508e1148e26584a4814b148c29a80a50a51028605085550146157a050c0a1013e163a2e6c29105a51706210825d146516de11c83d8836b0dcc0db81b5077d16be16f82f28b430dc41c4459787ae0dbc1db4591849e0f4c03781be85630aa415880288b17105c1ec44ed941613b22bfc9e1041115f62b8825882af017403083d102ae07022b8c05d00c207bc0a481b88ad7052410b425984b211ee2e883510b99096612c847b0acb18dc1a8860a8ab70914108454b835e23ea27dc06300be0d1224bc415085d11ee0f3841507b3114c217425987b209640f3847b0aca0d542fd447b8bf6150419782490852017400e800f00be03c4057840708f618c41e582f688f717ec030818f13460cd4515834d0c450466228811884b309641a8834b0a6e17dc51580b50be5116e0a8838a87b315f41a8857e83cf08e451181e707b228c42b982350ae2149c0fc840f0afa10b619780a313e10f660f382391446017403085770bbe0ec40f785d5073b05340dc427180ba017c07841e78472288c0f382710b510bde228843a84e308d4138855d06aa1732138c58b03ea14c402e805f049217444ec850f094e164410541e78472288c02e806100be08d4138824914520a0413b854b05ee079c2ad42f78b6e09661a885ae83cf08d41248a29050209dc2a5807700c601740298061003e079c17b8259073a06bc10d88f2873b086c4c1425982d605dc12c42f780ba01844cc81af11f909661c980fd04b20f6448088f91066065404488ff073a240c1f282f687b30e4c0d78033111e267404089b513360e744cf849709f50bde17b83d908b611ea0f3c235049228a414082770a9609a403b806300ba018400f842d12ea25b4476897912e203f412c816b02ee02141c98873032a25dc1ce897b07ca125c0f3442d834e003c00f815b080a09242168a288a97069c031805d001e018400f818f0ad608f4486854b11c515ae0c781a700c6003c030801f11b224fc2a5c15b036e17042d0854b0c6212544f789d884e314f4138455b91ae25144a3821b035e25040b7893c8aaf278424a453d80ea047a138c2350472288c138855b0a4a155c2b084a3095a14644ec856484e3007400782350156069c031805d00c2007c02f8629031e09c4485890f11a602ec2a5852b036e056c2a2813b11a909c611a801d001e02ac314818f00ba08f406488cb04ea09c42b5853d0b2d15ae47783550c0514f6064801d001e02ac314818f034e018c02e8061003e) (ReplayFast.packedGroup 6 0x129c49d81370a32131c0238045077617cc13543bb84aa172a050c31301420d661a885e285d712d431740a181420c4c30488fb083e235c03c836305d60cfe1a883530abd0bae20e842108a20fbc124843b05d616f41e785c3075616e2175c3ef0492114421d844108121074215850f094e0fdc1758347018e0cfc1e9857512820f3c2e9433f896a0fd44e7818906a20f1c1e983cf0af625040c7863a85d7092416a833f06b2128c04e82eb01e10d6622185d681431024304831311f61074210841f11ae10ac28784b508a202841f783f706b20d041a185f905aa031c1dd844d04a618bc2eb85a70887177426885db079a0f242ba89410ba50d661ac824906960d4c2b1435988121074210842b0a1a12a41ac825308861024024834b0b66189c0fa853504390d66228841d07de11342f5843a814323ec1898609083e028419283310a71028621084090856143c2538359014214b42ac860f0c410d6620484210856143c25a845106ae092430a853b0b620d642d9453b86ae1144204842b0a1e12d412486150a760d2c306453b86b202d429d4615884210741f783f706820d0c21d80c70776113412986150c5e14bc05a85a68c5f07dc12046158c2a0ebc30c4621866225e2307c42103ee169a1ddc07b07760f8a304c4150bcd17e603c80190876092406a45e7862617461a886088b9f0d442c740a1814227a22ccc35106270c4c30785f90b3216d620f80490a7f0c0c29f4599869a188229fc35d06350c4e319862f062616645098425045a1742189c6330c5e23b42da83130c6a1034024804711e2282c50a82530a7e08bc19485e70856173c28c89f1098e02ec13648ed808e18cc3178049062618d420e83a506d223b44ba82fd0bf118ce1898635075e18ca50bc4210ba1285602383fd07ea08921f6c1f707d9284e29f80b50b69173e0fb85ce9423287402743138626188c2da4313814a0d5c189860f016a14fa189c3330625283e0fc82550439282e0248047084a281e47883fd045123b6024831d074e235a368c30d11ae182418f8634826704cc0d246c1848e23b214fc06f053d056612681588b5f1b443604067810a019a0a3c3cb0b5d00261e881468007000c00482f508ca0ad2262c4c5094507ae0f5807e932f092c50a497f883a0f842244979813e27c2130c1d7144d097e130825f00fd116e1b8845a807700ec01f80ea92e7017403182f286ef017c031834682c7088c0b78228826b0ddc0a18163026923c621283a4828f0ddc0a3838a844f03cc0778093044d21b612680f301de029c43641b1831e06c22c9c5470b26219a436c05f00511c361a8870c8de323c44bf81ab12f1152e4cb854b12e51bbe37783510de11cd60698734909b04b40d140d9820a036205cc86d125202fc426408d811a02e2436c0bb017a21b222fc45f041107160688342832b07140ca4945928a1e8a265c4cb077127ee1c583fd06ea0ddc10a89f9814e00a2101c1fd03fe00a2100c201040600a24f7c0d1068d025604a8097080123be1b983cd11dd1cd618383428e531ca41a8873493d70074138473b875a0ec439d49e786da0eda138c00f015e09c24c1c3310d090df61be89828f8b0d443e244ed89da0e1a274c13b03ea13a2404c42502d20dec15e83a48fb720241a887da92eb103c4ba4321865e0c8434649dd83ea0db417e84e89017162c40549d98ffa0d343e847038e060d3437a44e9882613a449d49c186a21f5a105c1f50146082a2c5c2390b151f260f287c88de70d2c1a886f293470db41dc47c386a21f0a3e3c3510f8d1c961a887248f870d2c3e1429d846e0cf2148c29d0521267607680ef007202ba4cdc1510719056605481590429260e0b283a492fb0afc49b47ff884a0afc1d247c9822a09ba005c48900151d5e1a683510ead1cae3ff87c88e3f0d441a687a68e3b1c7c395834b0e3923ee47d858e8f8f0d2c3e3471f8e561c7a2fac34b0be925ee1b783d70771242e1468179051d1f3e03a812114511b5e1e7890a8d931b5c1a883530d911b5e3e783550dad111e2278446927f079409d84f48f830ddc0a1838a8e8b05941be81348d871d141a587468d831b041a5834f0d851b063e083530d81243e0f1893e8fa7243c3cb47c98f920d2c3e949778f860d2c3e546d186aa0d341a886d092eb07d423f89dc8fff0d441a687fe8e570d341a8872a8d630d44358496d86a61f4a4b0c39107160acc4f5495f86a61c7a4a3c425044924e61b88425127125161a887b090270d4440946db86a21b6a4a0c13b093312644e346bb86a21aea356c3510d5924fe086826e8837106c119842e888f1054223493d827624ee0fa8208927305a41d2493788460e7a24cc1f5093124ce20f84009257044c087869291f3091c47c411182221af2493c22f043d142e12a850a91c7113c4714919896a031c4e7490f86961e62486c169044111a6234842a875310741d444d1881613442cb490b855a1682476c1ef11d91316262826e92030d343fc48ff87de10ea47ec403142523ee1a885988e0b273c382849491f307bc0e1484f909e271a479c4e509e50406080807e91df05341c548ed829a070a088c1110cf523ae16483a291c710542254681864a1a02163c2c7030100060e4800089df053c27741b5921a238a033c03300cd033e21c81b48117073406740898112022a3aec235140d))) (q (ReplayFast.packedGroup 6 0x14c030805f0b9207d412a8837116a216c44982f5052e02440c982b7099e021c01a803309d9022611781e680030cf41cf833d0466081c1c9806300a6018402f800102e605e423d808910aa225c44982f910fe21cc07e82f5024a0744241408980c6017402f8089106e22d442d888510ee0a5c04880df839604a401980f68113018c02f823d10a6217c17a829704360582000c39300c6014c02f80890392000444e88a110ae073407e823d05ea0a5c23b85310b5227fc05a82ba80030e4c04481c900ea007402e800f00be048405780eb0ac221044218829109203ec06f80008393018c029806100be215444b8893111e0bd414b80fd039211dc1ddc9ff056d03fe20e80ff089e0cf411b84190466165429580b50b1103fe32785a501fe15c411a855904b103fe1c985ef077608b407f43bb80be1784031805d00a601842e48255106e22d442d889305ea0a5c048818f03260adc2c284cf0292021c019887681ff07ec03b8169132e07c40c24067872e019c19e864f00c6018444888ab01fe0ed445840ff80ce018c455805f10b20cf422284fb078e18b2033c06701fe0e7e11881e6811301d402e839f106a0484044439f810a020c090886485f301d402e80611066020c0908862838f160c326818f0bbd03fe03b80750466099a033c3970726022c031805d00a6018402f86410c9e0db41cf83d5088a194c033885f1076225c1db88bd09e203fc17c84ff038e22240e58129090602141f341c780c60174030816f02e6071c51a4067872e193c1cf844509f618b41c9805d05ea0a5c15b84cf09aa11744fa83bb118a115419d883d111605bc0b9887b00ce228a22ac05d00be214c415816f02e6214403388568777018c030805f10aa226419d8492873f017403083a302de05cc0dc8585073e0eec1da81af906621cc0d7888e877720fc45281af10f90e7e031805d00c220ec0e38896872f10741bc851a81170e5c04583bb083a0e7c22284548a4f08f445943bb80be217403183ba89270d14316445580be21740308895116608f42f0439f80c2225403188b711760e7c1da83790c9d022e19e8061112a01742c582370466022c0b9816f0b66227c0dc88790352149a045c39300be2174030889500ee01d4007801f110e04a4462849308aa16ec43c815b034e022a2ddc061112a04a402f885d00ba20e403b8075035a022e04588ac8b6701d411b85bb024221aa1cbc5b3072e17022ddc01d001e02ec057884a872f0cf403b801f0b8a08cc2a2816b0b76221c10d80b5072e22cc2e586128b8b0cf403b801f075608cc2a7816b0b8a221c10d80b5072e22cc30d85cb917610fc20c45c18c8216f61d5865287770d141dd862c8b6719242ce83330a92185c05a85bf046622a22d8c3cf12c116ae2d586b706a21ad22d5c35306aa1dea06ac025060a0d1c06a83408b4f1e641a986b88b0f1b6c366457b86a60d4436241b780c2018c0db41bb849605240dd41bd86ba06f229dc2d513cd14e639d8737075e1ce229ac4070b5a14b405185868a5f1f3419886868a230cac19786948a1b0cac1978698862f0fbc1f98049062d08a6212822889d31b5c34986990a7214d429d86990dae1a4c201844f083608dc338866b0a5e1a3434182fd0876059c34b836d09d20d54332824f0cb9059e2c5844f083610741bc83dd0a2214342248167021115d604a80288ac705a42afc3dd06f210741d0455983f624320cfc347033e0d0229dc53b0a6b14d419e869a8a771a6436b86930a721b5c349869908660f4c33283cb0d2e14ec335852f0d1a04ec20d867113ba1a0a29dc535046e1a6a29cc3b10d3514d636b869307621a62299c2bf07ba24da297c3b108321a6a28dc3dd073d145e0a683d110dd0e2e0a683d1071514461ee84468a1b10741ee83a089cf0ec436e44e3879e0e42268c22d0a35126e4d9839913110a8616d82a082c30e640e88160852b00c414a8603009f0204027448b83ba069223ec9c504aa118a23ac45104be112a220c4411199110e468891701be24a2220c92501be244a204c6410b0a04ec2d240c1817e0302077c24901dd0f1e19d88ae877722e419d88b686cb0a5c17a82b6848307e412040d5820e03521abc0bf108108160138025040a0a62187c98d043626ca07bc28301ed0106020815a85d70f2c47e4285848a0a1215ac24502a20a16115851a838f06240d686f0800b071c00242578f5201a61a8879a80b70a5c17a805b01f611f423a84bf08aa117416b8511019201a2066c2f5052e0ad2047c08f01ea033208bc2eb0985028627380a1016a1552052c15b03010286189807901420d5c052825702420cd424d804500320034193811684af0c4c245822f00a9028618980a10b82122a050c0a106260d94050807902421554024804500320034188886b017a02bc492415d8242045405b4117815e02e205bc049062225a2050c31300f2029405085510a5214b419288cf0b82143c28c81210a6614bc25384c7022e125419a80470b5626544b580b702ba095c13540a181420c4c03c832707760c3c2d580bf12d60484142827708950eee0528334861f01244de830f13710d9e05f896a814310540508367083e235a1b3c0a1083e1b4430e40a1882a02842f3435986b20c4a050c4210141045e28b84e3022e0d9a050c3130b9e0c4c245831306a21024050842b0a1e) (q (ReplayFast.packedGroup 6 0x193c01ac1b1031e132c24e4003800201cc00180350bde08bc032842504ba021a032c00100e61924032858500c2178403b806300ba194c1d58641036e193c1f183d7031e26a44818295055a2692032c003000201cc01a85ef045e012c02e81ef0a2e0614329864102d20eac324403584d2000c0008073009601dc0308653006a16140f881e500ca19241d58641036e193c1f183d70252267a032c00f003e10940b4846f014900d600080730ca609a400180650c820eac3248169006a23c2032c0ff0105014e1e981c08007000403985a50b9207d4025806300ba014c00e800f0aa602242b780ab013e27a425284a9021e0194042827701f224bc46489310122000a042c25300c6017402f8547010a037c314812504ea0b0407d80bf032a247a087c00f003a02ac03a823b023a164a044c00100e617242a9807500ee043c2f7823b011217841338255017e2572087c24913d503e6031805d00a6017c4a788db129a02cc001c0b5052e020401580031421021602580bd02c101ce03a801d0c46021424b8077001e099c08780ab023a1584031805d00a6017c03988c1122a24444898909010200ac0e680f905ea11ca087c01d00ba003c02f810e82c30d5c484408580ba0074007805f010a043e0878127815e03aa087c497011301d40904085892e01d408e8561001e0074055806300ba017c04280df0582022429b83510a810226044810f0bca0d442f4410f80ee017400f810f11862484040802b046626d41c9839902d6246a042c00f003a02ac2928089010a1572092c411043a0e6446940898472151a042c07700ea188c1338073047a0212039c0610c5201cc48e408580ba232c4918073817e149202dc06300ba014c030805f130a250c47b8993132225bc09380810056024414b8a1080670f3c039400180b60004019841b086601ce1568972806700040928083036e193c2c280330bc2063c0444033800204940418585036e193c2f0818f00e602140b7803280e70174030817700e502260448649000206dc327807700c20f8c32983d702c2269a092c08900b600040db807700c204941ec81ef0c9e19242f083e30ca616140c783d71136269c0ba81618732261a094c18f0bc1049607f8000806b0fec1bb803481ff01dc0f880fd87a2053415683908113016c49c800080b7000402d808906e203f41c5825881fb0dc41c5807703e1022602d8001036e01dc02e8061003e05ac07e80ff0252032c0b0817902fa02240c981a9035a15cc2bb81250af106a643c839910e1064e44a839910fd05f606580610bb216fc2f686430b02063c12a889282c3000402d80fd00ee007c0b5833d0c92220c1cc88a88253096407fc00107a206dc03b807500ba0184360838b029a0fd40e083e3086a099c22440fd80ba018407f83d10d820e2c0a6817f07ea070421a842f01f903fe03b825903e103f603b807504ce007c0b585c90bde17843248255093503861fe838c81bf0384220408990720e64418405b80b6000404180ca810b017403081af010a20bc0d48834810b06ac0d6887480b700040db806300ba018402f80df011203f42e4864f0bde178407f825510b6224c41b88b5113a06440c78193010a016a092c0ff04aa0e6444240fd8002022407e40ff80c2017c44a852710b903f60ec833d082a06dc03b80fd02de11bc1f140fd80ee007c0c0816b01ef0f3c423408981120f3c227833d02fa2834167839081bf0174030825907a2091c0df4089836e193c2e4806100ca17bc04185850ca607942f08255031e2662041c05d00c20e72032c08901ed000600080650106190406f85bd0c91037e04185530b92018c02e839301fa03fc0f1817b02ea05fc26c80f70bde178412a847d1366241c4c48981052e02cc06f40ff810603f432983930b92018c02e806100be03fc0dc85e102fa05c426c80f70bde09544d9894b0672019a07fc5c900ba01842c285e104b217bc12a81e5133226ac0be81b481fb01d403b80fd04ce07bc12c40fd883a154c2e480fd07460e9422283fb063602d430f40fd80ba01840b881b9019701dc03a825904cd022e1fc88de81070b442ce40658002188c032865280e705c42a5406580ca188c2f086410842017403083ab0c920e5c043864f02fe05f4116822f037210242f78585031e07944b840658c46018c02f85c10c9205a41d188f1088a0fec1a480358c5a0d343054001806a000403286230b8101963118648806b00040458077003e05ac0318061006a019443f888901fa223417a8297072a073c1ed83bb09f100d601a80658732192422780650832185a032c3990b7e02d42a4403580ee007c0b5806311120a5c17a805d1062017c429806110fe01d4029809101f600d44458445110a073411e8083061a0d8c19b8065091a122425f807305b202141d985051101020e030887f00be214c442823d039a03ec048806311120bd402e883100ea014c06684cf09a627fc24284bd08ee032c12d808301b609a408e8860806b017c42980fb00c6222414b82f506220cec1ad803509b503f643f83b51119019e14b82f50a0e0ada01ac4d705ad00ce030889080030e4c045841d072e019c07f80010c9e00d4043803301ef114412c8247139900ce32080330bdd021e0b483a507fa088201ac3970c9e190420e8393011217bc0198169140d00ce2f0806300ba) (ReplayFast.packedGroup 6 0xb9414f81f0832b0c4c002819506661742106c33f062505760ae8195800a08840508237066905760ae80050666179a0aec41d08e209c41d885f6816f06540c0400582ba01240238267083a0e941d38471000a02dc1d88270816f01e42a6861904f60ca409080b6800b09dc0ae8049008e099c130841d074a0e9c1b4820d08e20e8c1ea8045052e001430c864b05a6272c19482e10a1e26544df89c309e202d41b283b913fa1402002c267083a012402383a5074e0574111826704c210742388049008e0e940ae8277052e0da410683a307aa01144e583290762143c28a88bf132a26fc31d84f108c20edc00283e6852f153414ac3b10a8509ee1ac854d022a0c4a13bc049008e099c1d184450092011c133841d074a0e9c0ae808b045209dc2a685c3016a186213bc049008e0e941d3808b045211c411183b10a8602d42dc415d8092011c133841d074a0e9c2ce83a30116154430e827702ba09ec2228229016a171a13dc59d0aa201e402288bf02420d9a0aec59d0aa20d6403c815d062509de193831284e70544302426784c21674022804905a61914156823d0c71001617a800484c3167413082670c7e19441c9823c84c30124022826084cf0eb41d7826684e316642fe42678092011431e8261855a0b4a12dc049008a0b4a11ec3b10756191a119c24f00de0f4c0e14223876211c430842218aaa088403c80450032003405781210b2508862cc8221142e16b2110c221016a17c2110c5b50bea0c4a007c045001d0876023804503050836024804706f20f741d441e784be049a0f0c1370251040602f810081231fec1a687cc8113024404441df880207761838305005107464e488150fee0c7c3f341cf879a0e040cc83c0839b092c2b5406180c2239a01bc045006e15d20e5c44904c2112a06ac27f01aa01e40278202839308b450c4117818e045a0e3c3dd0eb5045e08b826c81af035c12785ae81af093c12380d68227095412040d7886a0d743c8841f0896035c08941bf86aa1ab20dec95f0d5506e632d83510cb906de2d383550d75035e2138303086e10d41ae81bd0896035c1318341077a28241cd83e2836b0c0c1ae841f0629044e082811c81bb1a6433e81130cc1035e181835d0f22107c2258933020a09fa06ac09901ad032e0a880ca809f0b6c06a402b8056013a047c0dd011d06be12689fa80c7018c0c241ad84e609ec21d41ab845e049e22881268353105c423816f08dd067e3928730832b078c234419385be10cc1e283c307f610f41a0418d80fe0d7c23a418b8842089201cc2df033e0c1c056803f0072051a0c3c1f7041905f64aa80bf110505ae0ef816a815709740554127824e112a0bbc3530d4d01de1e4807682eb07e423f405386ba014a0b6c08507f628020b0c325119d055e3c183510f1d04ae3f383511029013605f804c82530ab4271412788a20a341458261089104960098023015904260ef8108823b078422540cd88ca0332087c18f12f503fe1dc8935047d03ee1e5863081f3009c0ce81a303ba2372070c951070a259a06fc24b04060852065c0e113b5030e15f816907450306125814909a102ae12281fb050a08ac0b6828a814b0d8450440918646024419783310f71027e288852e813710cc21c828a81230c8c3f68323065a1efa044c0890d361a2c18f869081130224190868281130cac340405b8182016a043c51f0411021616f85128107161c1aa896c806b0f5c1b7803480ef0dcc1c740758532286a039c32f06621f2a031c12b030d016e4b180c310cd014e18189f6801f2114453400188f60004007805a803f063c00bc1e508f9000600b8053003e055c00081b700e60ebc0318065879e116a031c05d00be03ac2b48643118e160200bc01f002d014e0008053003e000402e805f002e03ac03280750762159c031854480eb017402f801701d6153c031856c80e7017402f80eb0ada071c31440658002181c1d885fe80c7005c214805d00be0cbc00e8a2b0669012e4e389e51389008602e806111c9007604d8442801f081c00f800100420ebc025806300ba0074007805f024d018e031835506a617ea031c6d70ad1012e00080210762081c00f805d003a003c02f80af0bfe03ac1aa85668043007c103805d003a003c02f80af0c0e03ac1aa856c803f007c025801f00020ec4019802080b700042d183b1075e166c36b859e80a700841d8804b8c560d3430340218c4a0d342ff401f8a7a017c031834707fe0fdc03a801d02420924138857104b208ac12e8222802f005c02e8021003a003c00f80ad10da02ba000c56500020b242ce400387a62752000c00300b60194000800300b6014c32485ef056a1702000c00300b6014c03286490b820004001805b04d208b4025815101fe061a032c22d0679016e001805b053a178202dc0030afa016c14e85ee80b7014c03b801f02d6000c000807504d2099c032829d0b9209542a9807300b60e6405f812112c901ce00181510b81019603b800304d2014c00f816b0002012c3248237030606140a481f080a7000c14e80010096000c032805d00c201cc125814900a501ce2e485e100ee018c02e806100be09642c280cb0bde095432981f103ca25244cc89ad120a26bc0c6818b05ea0a5c040802b11b101962f0822d03f605a44cb83a311e206140c1858507aa0da41bc81e3026e)))) (q (q (ReplayFast.packedGroup 6 0x77e126800d0102084a0eec1dd03bd01860fe806084031034207875283e30534119418d831a1f320f5c74b06a21d820edc8110f5e1d9438581db0f19079e1a8876483bf1d1c1a986ae83bb0d5435841db831e012a0e8c40f03ea10b20dfc7d906a2201a0a9c375037d039e0a88128805b039c21081d1005a054c0b1800107fa06fc03f41d1825200b20e5c6f30e0506fe1558a20837b06fc0de409f813e0ebc0d640e784ca098c07341af8d320d4434441ad8a1a1f4419886888287054c0a1802883570d2c3e2419d8d260cac342418d86a61b1a0c1c72f06a21c8a062c7ab06a21e72034c34d06a21e1a016c02d00d20eb41d880c482c30ec40b081798fa20d4c3654161876204961a883550db101a60bc802d075a0ec403480c5901a0ec41d683510fbd030e1a5880080d301a401683b106a60d543e840a581861c9a034c02d00d20ec436c83510d9501a60008125085200b41d881d100d2029434487d10f7a1c9c3d089cb0a1e14643c084a7098e1254257813704a60582052c0a501870d4439940a586a21fac3c68699081a056a038c7a106a21eba016c001005a201c1d7880300e2060c15f80c307f60f84052805480e300b43e5802d100e0ebc40180690e5a1fa4206869302b61e22034c42503f608b40b48224805b00b41a887d8805b05f4016824d075e00040e484d100e22024062402d80d205f41248001005901a603483af018b0d443ea4069833a01a400081ab02fa063406283510e4103162b180c502f3060c15f80c307f60f8405280e780020152062c0c5035a039c0b0c40d101205a4000811508d2078c0c0805100fe08a2073c3510d0903160b4813702f2058434787850fde045424a84ab095a129c2758519098610ac13780c507d20f9438080e7077105860b0850f094e08240f98228835b0d443dd419d800206740d5c26504c601520cec169043d06361958982830705a43ff417d8af61b4c1aa87ca82bb024c056415b865e0572093c1e900a902f6228827901790496124802c80630b7c018410189be243c11940e78312164200cc24f003101860928214800b001403040df800a040206dc00503cd033600281de817f00140ee40bd800a072a05bc005031902ce00281268163001406f4075800a01d2055c00503d50286002825e811700140d74081800a080a03fc005040101ee00285b080f300141584071800a13ba02ac00500fd00a60028028809b0f4c18c404984d606240f18590805b10840164047834a122c0ed8448808b0924175404184aa13d2018c3cb038d00be25584eb134500b6002825d0355006e21080aa80330f4c03781c0801f0014058400d800a02a44fc4005800a003411c833d001b00640068005041a0924016800f000a006c434804105da06b2016c45112150066020820d001e00bc002801b10d2039c23581f106260b9c19a882d0f861f1c1d8872a801b00340028019003602bc11a821c803700c400d802d001e00141068249008203cc178827c8063006c2c685510a9a0a54017c2ad001d006e0168005041a01040248047050209e4143801b1406022c4f681f10bd6142419a401b801e0ab40028041050207bc0238045001a006c050402d808200140f78047008a003400d8407080a056c0168281030500b60068407008200140f7801b080a056c0238045005a09d40c1402d800a10140238045124e00b401780b7052e1542017c81d1046086c29a402d801a101c020800503de006c202815b041a036c1348047008a00ba007c005041a092406d804104d2011c0228019001a003c11a8281045e05e405784e301e60884177827d005a086c017c82110322094017804c805b0014020800f050209d40068019046a02bc022820d049203cc177827d01b609a4411881f005a206a007c049008a015410780050196011c00788a71152220c1cc8293006201e41104031808a011c44180491152010400281ef00f6006c05a82b909aa27d4462819d1121003e02480450082015410780050196101c1068047017a01e411080b5001e05f44c6898b125a0a1c038803113a223d41718081019a263a007c20f000a01540658049008202fc03c8221016602d40f7807b008e006c10d800f061e26c424d829300620ae40ce84cf05062682007c041041e00140f7807b003609e400785d500620a4c1cc82b9099e0a0c0ce895a8443171c2dc83b10b85083e107805584b60c740068019015e0834020800503de011c022801b030604dc0ad80550b1a0a1c14d4055800a1544294849900a9083e107855080ab0154296420f800a153411a8047008a0ec40c181510a8507c60028049008a148416940a182b6060a020c047008a06142f38045008e06040f88041063a04dc002822f06260d442c784990b59010602280470302012416980a1062e138400d82ad00820c6400241f1800a011c0228235030906561e58a0482bb028c4f940b7817e02ec40b4079800a08ac02a402b826e1812002c55500560d640ae822100f200641898121022a07c4107819502ba001418e8359008e01141a88601081602da0f8c1f106a20e6430041f18092011431b886a80570d64189811500f20484023804510c201244ac819502ba0014166895700620a4c015846708ae10a415283ad047a1912015c0790242011c00282cd12ae0114430820d00f600ac47488e112a6) (q (ReplayFast.packedGroup 6 0x5cc0c4802107f6008c01383a106da0c241ea843f087a049c1dc80d1021613dc08684c706a209bc3d8401f80360054116804300260164030801e80431a8c3fa80b50ee1005e0c683d70d91004e14e8013002a107c395835d036a0b241064013809e005402980170182052407c83d30042004c01b808b007d005e203804f002e0724053842103f609342688141045a062c0b88291000201d419a82d2802f0054029801b003e005c030c35100b71fb405a8766802f1e0c3a887a30dfe1f9c0a7801680a7013c00680db045a005401b8273007d010e021868a809f0054041404b878a0efc1ef8a2480871d4405a87be807f06141d587f30ede02d43504039899a0684224401f8cf21a9433486750cfe007c35140378d4a1dcc00ec0b50fed005600d84070852012c0608149049601e41e68021002a211c1ee841d06f2073c00e8211039a237407d8145010200dc01f812312fa0cd4044805b00e60ec406e80e0803b012c03c801507ba073c1bc841d079a00841258149080e23742af8173038601b4058809500510056025801d002a00e40e64015802a00760258079001b0f341258149004201bc119801903d2066400e800d05ba0a9c14f401d81be03ca00ac07900a6006c02580c100f20f341258123085200840a4820100c20cd4044809f0a1e12d4027817f003a00542e682af0052057404b811e803b092c10a8043040603540c481b30039013e025801b018201e41e68201013e143c25a8149022a00840aa81890072092c03c83cd038601b410a80b103e6013c11180a10196090c06489c508f101ce088867700e619ea01cc03900f105461af81c48097012c08ac1510173181403c401d8172007432a8657138a1962025c04b00f206ac06dc24d00361f3c06d405380a616ba071c11302f62712065c25b07620ebc3d940a181c6032a02cc41d07ba0162039c50b03fd012e00d822d00f20f2c0d589ed022a01cc13a825702f2064c0c480a1009605d61a88788822b04541d881ac822b006c1168079079606ac4f683b102b206bc20789c70a1e1464263819502ea012c2858189022a064c4ec41958f1a0d443c04175896a0f2c0ba879903b60d2c0fc879705be064c0e381890f3a090c1b580c7032a11fa0bac3cb06a20d343a187a700a60b7c3d281c705fa1eac1b5817483bf1ddc1a88774835705840be4091835602420ddc7c713b1065617d8a00830b1a7c3b580b50fe105ee0c480c702d9027e04f842a82d71c2c1a886fc80a3014411e405986f2287c02c83a082ab0f340dd414f8fca0a043c140f98292097a06dc217015b0dfc07c818481431df43cd804b0e91018e33183510cc900961a8865a8037114400d81950afa091411a81550282053c06d841d004a077c0bd806303da0a12012c245046a11442be8025014205aa012c025046a036c12283f9042605540a780ac850b114405080550a0a0a34081844c81b708d406d419588a206520bdc45102f60284145416b851a0a2c0f6816a84070ff4040818585ba144a0b5c11b00a9055611a855b07f20a1406dc57d048a036a01cc0390b5d0516101814502aa077a03ec75106a21d9a031c18500c605ac03e8288823f28042d74015804a0054056407d80fa047a141c68b06a21a6a140c18f0dfd08de40883510fc5074e20b8237085d04ce119801903a604ca13ec6e706a21ba213dc70906a21bea13cc3550d5109de38f87d2819b0dc4066427592ee1f0c480427186a61ee2134c6e306a21b92021c06d055e010a133c71506a21c5a132c3510e31098e0f0893a83b7076c3a742618e860d443a0411184c224ac08887a880f7054c03d42618d7a197c08a86d283831eb41a8879e834b070c0d281c084bf006411981a583d2069211ec06b008507fe359834f0eb1076e3a3866f0e821f2437341d18ef20d2c3bd40e78eae1b0a065c795075a1e4a03cc079075e032c01681eb0dae039a0bcc75f06a21d22073c02d00f20ec4065875f06a20872065c0cb01ce01e41d783b102f207443e586850f8602d40ce87ba83a30d4439681d10d2505e629c87d503a21a72065c0e700f20ec403981db01ce01e41d8800102f2032c3e586850f8607f410b82350f360454285877c81970ec41a683510ff21a4c20e80b501961fa20fec37b057a0a9c18282a083b7039c03c83af07621f541a88802819b107406640e78dae039c03c83af013e04a409b8499030505663b283510e9d02a60b282c706f901e603c80a9043a1f643e883ad0fbe05643e340df81be03c20acc159033b108c06541598d1202d43de40a980f202a420f8351069a08ac3fe80cb857e14fa054c02d035e079c1a880b50fd501e605481ad02f200b403c8129026e032c33984990cd9032e01683510eca074439940a9835a00b43a780e70e4e078424c4079805a0004054807902b206741e8835103b501e61fe81fd03fe01e44cd40a98eba276c06580a90479096e3da83ad0f6d08f615480808447088c1d784e68457201c1d6880c84471b841d686de82f3088c09286d702f108960168769075a1db2111c12504430ebc0c6c18d06a20d5436a4179876205f2092c12502f1087e206840f0ea90876016874f07621d2210dc36f145d08062058200833b00040a8808a80e701cc0ce42178406053c0a081de841f1d8c1a8874c841b0c0c18d4203849a147410b80a90101) (ReplayFast.packedGroup 6 0x25140ab8017004f0034394401784aa0122004c007002e002412b83b100e1005e0168007002e002400a8274802f01e40038009005a003401880a10a720054024825502f10046001800b8396002c00886f7079e02e403c82df06e6012a008c08b00171c3437f4003802e000c377862304fa002c00682690086095407184b7096a278426189e904da02ec031400b8006003413480170016188c13e801102d6001c13d80270dee00cc03d80d3060e0d1c16a859709e6278413140278006002c00883ab02d5002e31183930006001c00b8043001a09a40fb816b0dde0cdc13e8255004e1bdc01b800b0272014401d82d505be09ec1b6805707aa279c07f84f309ee06444f084b1098e12ec4f4826d0226023c07a84870902123c0af8a0f082612cc04640578b3a111c0ec808107460d7c0ea82cb0301014600b80030dde05ac13e8007001a09a402181f704aa009c01b80c7048212dc4f089e9013a015c028805f000e005c06980030dde010c13e8255001a09a40638241096a130c13581e302d607dc0138037082e07f4014816506fa0604165859c80af000c3778007002e010c13e8255001a09a40638241096a130c13581e301a6017c0b581f7004e00dc20b8403040a0abc05480288077005c00186ef068a00ec081812080770d1c1838305000e003402b803b015e00ec20b80eb01da017421a802913c60b141be4057868e0c1c182816b000e0034134804303ee09540138037082e015c25289e9013a03ac076805d00d610d401489e305920df202bc347060e0ffc0038043001a11b44e281890e8a267421c82f312e601ac05f400b801a09a4003804304aa07dc49d84f508be124425584a5021a031c26e84eb08da038c4e2827b03120e1c1b682a300020f941db800b05aa0ffc1838745133a02fc21c806b05e500de37b800d04d2010c12a8417026e24ec27a84910956129406384eb08da038c42683e50b3a0cf4005816f07f60b241d24027882e100c1e78033108e01ec1b885a1026e034c1838735012a117c1a3810d05d1009606983071401000e0018006802f001c00181ca802701a40e840118e0e0d4437c400b839605b41a3853b04f5001e09285af000e002c0be8405079e10ec227808300f201b41ee82208017001c06181dd001a06f40fa812502c2020c201844f08b210ec36483d3004e04ec00581b70b1615fc0c684f3021e16aa005c00d037a030c0b080830806001c227843b07a6009c09d81dd024a079402085aa800f030c0ee800d037a16bc008817d02c2020c20a85b7036e00dc060841300260d7c02b81d907aa009400b81b7086e030c0ee81bd03ea0944003800a802f030c0ee85ab04aa005a012c16101060db41b586c902ce0632005c5af05f60fac17f830114020d1c36482d5076e13cc27b89e1098e12ec00540078b56030c0ee8413018e001c13f8113080212dc1b484e5016a0bf4012868280af00340de80c302c2020c20a85b703ba00dc060841300261674222810911d604941d5818c802f030c0ee841307da129426089e904da02d407281b88027030c0b08083082a10d40ee81f50b5e112c22383d5023a04141a2834305aa0b7c17d86c906da23cc4f3400b818607742d78337048e06dc2d582551276044c4f4805704da04f409c800b011d004601985af00f60c1c06181dd001a06f40fa80fd004e10e43e0803300f603240088033086e04942d780c7013216ac06680170026181200bc18d0d92005c10d40c98b5e10e400681bd024a28041a386c905aa04a409b80c9095613ac2cb818d06e20b841c440c9818624ec0ee407b82a6050c03d40c38c4600b404140c181820d441aa86ce818309c435f400991de01bc12783d1029a00240d240498182027425184a5094e11b426180490a050306037824f09be03c408681168163203c1a887e0814f00340cf40a384ca1c6a04fc249080a046204bc5a1058a06a2039c23100e5024e38983510e21022e016801480eb0b7c14f807481030764084844680ef07bc0f840038806113c0014075879e0dcc03b82df009501ce124802080db0dcc07d406784ee07940e54065826e00d2030c2ab056601fa02dc8130fc9009e01382790de900961a9802480b30abc0358146804f0d440bb4015876206b40b0802700de10a40298079001a0eb411d8015066e0b7c0a382cd058626dc03389ba802b01e402c83790a6600341d8821f014a06540d7815b002901661d683b10706030c1154027876206b403c800d070601640134053801a011e03c800102c2014c03783cb11f20924023822680a70ec40d683b1014a0ec41c1805303ce0872029c3b11282213c37e80a30ccd013e1e98a2d049211444ef89d700de137c077809300a6013c147405381b203ec22289f6807f164401f8232809f23fc2258449020e075c02a4047823607bc2c8819700a9010e37683510dd500fe0968046806f035c1284027875a0ec429c822512821c3a011c1a1025e068c09882288043097421080b2803f094c281401b87be015200ac7bd016a1d3a009c2df019d0036009801b002a00340ce8012802b0054395400d8026003400dc44f03a50036006801f03f6006c009401f802a004c021835100b613a200dc169128d003600980150036101c116841d009e093403281850f9e010c00f814907a601bc11980190006003409981a503c6))) (q (q (ReplayFast.packedGroup 5 0x3c0f5401f800a031200ec0050381003e0168001000a000c003800f003a188c4a2812b02ae02c40f283ab0fb601ec012805b03c200d200ec02d0039003e016800f003b188c395400f8002000c0d38031001e10141e7837100460e241598061026a0332007c02d003e0074007401f8c4604aa00ec01d000604ec01680050c4625140ab805b03ca00da00ec02d0c46009a007c6230fb500260518005800e00240028079001d001622883cb05be277c4e983bf078a27bc0024011801a024a007c00f004e08e41ec80110006069c12c8007008a003c006819f014a024c0fc801d0022000c0c7823f097213ac007897b0b16060a00ec453000e0924129828d0516105405e4011802e003e003809f040e001c124800f0fb627ac11c800700060064022801b031e092420a8011003e02ca00dc9c1100900460038003049200640df820713d601cc0bc8045096e12e44f084eb00220d443eb818f12f6162c3ea40118f96082c349400f800e092400884510876001c1248009002223f400181a702ae003c02d818f0042094c1f784310072112c1ae8089066a209a007c0070012000c0d38011015a009402c8001001e00a4042819b00360fbc05b401b800e092417b4011803a000c09d83cb007e07dc00d818f0022094c27e40118006063c01d81e30136004425584eb13460f540ec401b846e0eac00d403f832a0eac2c5803d8efe0d443c5403b83ee000c09d808703610076001813b0796055c02d801d006f06c42ab849e803b000c00481570796016c0108253031e04ec0f1809b045e0a0c24a870500fa12ac06384eb13461e441f2801c80430db40c781f70276140c07f84b70972278426484a1030e0e1c0d8830b07ca1f9a00dc01b06a2202a00dc58b0fb90046001813b0462125449e800b8e7a0d4439f400980120f2c1e781bb04ea01e4395858b07560242004c0070492002447e872a801300340048275005a011a004c09f000d000e008800b000e000c004802107a6013c0268a2d02360fc400d80fa8013000c003800b00ee0024395805304e9008600583d30006001c0268451145a0fcc1f78151015600fa00cc1750ef9002e004800a8023000c1178003000e092400689eb0041002624b8003800600240084017801a099a004c009128a005c006800700de1cac000824f0e52055c01d8019006e062404e810101e22464261403b83ee01bc1278137027e052c24a80bf094a054423681270b22062412180c701e200f404e84210092094c12780e9021a13140f18591025a02fc0b1834705b601fa01bc4a3094a11b40fb824f003208cc0c481e304861314063810d01d1005e004807d000e) (ReplayFast.packedGroup 4 0x784104400f80060014003800903be079403c81570956129c23084c304d6094c0ec83d507cd00060058003000a001c00481df00f2055c0098019075624fc01e82530002113c471897f06be0152004c00b000a001c03c800303f20024007801d128a063c008823f04a607641ea801504ae00bc49e4015800a002c0038079001e2514001801d0012113c20a83cf13c610bc04b8129003e04dc0878523127500460018007001e00740c780050016002425b84b913c213ac49e849512f6095c09b80f7003d003e0048003000e002c0f28255008211f449f8137031e04a400d4009801e0034004400f8016001c00181e508fa063c0534007800e004400782ad00e9003e00880310016001400180150042003c00f83ab04ad008600a8011006200f41d58018802b000c00380110796002c10c8005032a01c40df80e3002a12dc09589e1089e24f44f680a480230f2c0058219000a000c0038277002609540088275002a1cac22789ed0e3a24fc0dd40118016001413b801304aa000c0d381bb00ce09ac261800d094e1c740158494801f079412a846301c5002e00780110006008c007815903ca039c0058025004200c410786d702f204ec01b4025801e001c07380030016008c0ac81e5075605e4019807b004a04a4032820e8047003c00282608043)) (q (ReplayFast.packedGroup 1 0x235425b89e1127a06fa002c001000a01c2007c0090002002c0028007000601c411b88d5096e27840f0849480130654000c009002e002c0fa8001001e) (ReplayFast.packedGroup 0 0x10006003405240038002001c11b8005001e002400080030016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14661 : (runProg 6 (evenMask 217) (s14661,get4 s14661 0) p14661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h11 h28 h30 h46 h52 h64 h75 h76 h84 h93 h100 h102 h104 h106 h116 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14661 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5829 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1276 121),(R (R u121 Z2964 121) u125 125),(R Z4570 u106 106)⟩,⟨⟨(R u7 Z335 7),Z6807,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1649,Z3425,(R (R Z4859 u76 76) u106 106)⟩,⟨⟨(R u71 Z733 71),Z6976,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u57 Z2099 57),Z3829,Z5279⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7522 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u121 Z2551 121),Z4236,(R (R (R Z5548 u93 93) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6298,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1389,(R u127 (R u121 Z3057 121) 127),(R Z4622 u112 112)⟩,⟨⟨Z453,Z6833,Z453,Z453⟩,Z1706,Z3531,(R Z4896 u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z7072 u28 28),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,Z2245,Z3881,(R Z5376 u106 106)⟩,⟨⟨(R Z1073 u93 93),(R Z7643 u28 28),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R Z2661 u116 116),Z4300,(R (R Z5614 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6732,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1470 u30 30) u61 61),(R u127 Z3254 127),Z4688⟩,⟨⟨(R u11 Z553 11),Z6885,(R u11 Z553 11),(R u11 Z553 11)⟩,(R Z1817 u103 103),Z3614,(R Z5013 u106 106)⟩,⟨⟨(R u84 Z892 84),Z7320,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z2342 u110 110) u125 125),(R (R Z4024 u76 76) u112 112),(R Z5433 u106 106)⟩,⟨⟨Z1127,Z7831,Z1127,Z1127⟩,(R Z2767 u125 125),Z4356,(R (R Z5761 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u127 Z1589 127),Z3335,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z657,Z6933,Z657,Z657⟩,(R u104 (R u102 Z1951 102) 104),Z3760,(R Z5048 u120 120)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7446 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u127 Z2446 127),(R Z4084 u106 106),(R Z5489 u112 112)⟩,⟨(R u71 Z1175 71),(R u127 Z2869 127),(R Z4416 u93 93),(R Z5781 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5841 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z3018,(R Z4582 u106 106)⟩,⟨⟨(R u7 Z340 7),Z6812,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1653,Z3446,(R (R (R Z4865 u76 76) u106 106) u120 120)⟩,⟨⟨(R u71 Z751 71),Z7053,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2131 u106 106),Z3837,(R Z5294 u112 112)⟩,⟨⟨Z1023,(R Z7588 u28 28),Z1023,Z1023⟩,(R Z2607 u116 116),Z4256,(R (R Z5566 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6713,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1393 u75 75),Z3071,Z4636⟩,⟨⟨Z483,(R Z6841 u28 28),Z483,Z483⟩,(R u100 Z1741 100),Z3566,(R Z4930 u112 112)⟩,⟨⟨(R u1 Z823 1),Z7078,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2252,(R Z3986 u76 76),(R Z5380 u106 106)⟩,⟨⟨Z1077,Z7677,Z1077,Z1077⟩,Z2665,(R Z4316 u93 93),(R Z5632 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6739,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u126 Z1542 126),(R u127 (R Z3259 u125 125) 127),Z4704⟩,⟨⟨Z609,(R Z6891 u28 28),Z609,Z609⟩,(R u104 (R u100 Z1849 100) 104),Z3620,(R Z5017 u106 106)⟩,⟨⟨(R u84 Z901 84),Z7344,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z2347 u125 125),(R Z4032 u76 76),(R Z5467 u106 106)⟩,⟨(R u7 Z1137 7),(R u126 Z2803 126),Z4364,(R Z5766 u106 106)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z6784,(R Z271 u38 38),(R Z271 u38 38)⟩,Z1606,Z3353,(R Z4782 u76 76)⟩,⟨⟨Z689,Z6940,Z689,Z689⟩,(R u102 Z1957 102),Z3778,(R Z5215 u112 112)⟩,⟨⟨(R u84 Z952 84),Z7470,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2507,Z4104,(R Z5496 u120 120)⟩,⟨(R u84 Z1209 84),(R u57 Z2939 57),(R Z4444 u112 112),(R Z5796 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5847 u112 112) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1336,(R u57 Z3033 57),Z4598⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z6819 u28 28),(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,Z1657,Z3498,(R Z4874 u76 76)⟩,⟨⟨Z771,Z7059,Z771,Z771⟩,(R u11 Z2207 11),Z3860,(R Z5317 u106 106)⟩,⟨⟨Z1038,Z7598,Z1038,Z1038⟩,(R Z2612 u116 116),(R Z4276 u106 106),(R Z5572 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6718,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1427,(R u126 Z3200 126),(R Z4660 u112 112)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z6847 u28 28),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,(R u100 Z1754 100),Z3575,(R Z4959 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z7131 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2261,(R (R Z3996 u76 76) u93 93),(R Z5399 u112 112)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7733 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u52 Z2677 52),Z4334,(R Z5636 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z6765,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R Z1547 u93 93),(R u127 (R u126 Z3294 126) 127),(R Z4722 u120 120)⟩,⟨⟨Z629,Z6897,Z629,Z629⟩,(R u104 (R u100 Z1862 100) 104),Z3645,(R Z5029 u112 112)⟩,⟨⟨(R u84 Z905 84),Z7407,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u62 (R u46 Z2360 46) 62),(R Z4042 u76 76),(R Z5471 u106 106)⟩,⟨(R u7 Z1146 7),(R u126 Z2816 126),(R (R Z4396 u93 93) u112 112),(R (R (R Z5771 u106 106) u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z6793,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1633,Z3378,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R Z703 u110 110),Z6953,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u102 Z1969 102),Z3803,(R Z5240 u112 112)⟩,⟨⟨(R u84 Z999 84),Z7501,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2535 121),Z4192,Z5504⟩,⟨(R (R Z1232 u72 72) u120 120),(R u121 Z2951 121),(R Z4554 u106 106),Z5805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5978,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1341,(R u121 Z3047 121),(R Z4610 u120 120)⟩,⟨⟨(R u65 Z430 65),Z6826,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1694 65),Z3519,(R (R (R Z4886 u76 76) u112 112) u120 120)⟩,⟨⟨Z779,Z7068,Z779,Z779⟩,(R Z2240 u75 75),Z3864,(R Z5342 u106 106)⟩,⟨⟨Z1056,Z7634,Z1056,Z1056⟩,(R u52 Z2623 52),(R Z4286 u112 112),(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6724,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1438 84),(R u126 Z3208 126),Z4674⟩,⟨⟨(R u11 (R Z515 u3 3) 11),Z6866,(R u11 (R Z515 u3 3) 11),(R u11 (R Z515 u3 3) 11)⟩,(R (R Z1789 u3 3) u36 36),Z3594,(R Z4981 u106 106)⟩,⟨⟨Z873,Z7300,Z873,Z873⟩,(R u46 Z2304 46),(R Z4014 u76 76),(R Z5405 u120 120)⟩,⟨⟨Z1123,(R Z7751 u28 28),Z1123,Z1123⟩,(R (R Z2741 u54 54) u61 61),Z4346,(R (R Z5754 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6769 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1564,Z3322,(R Z4738 u76 76)⟩,⟨⟨(R Z651 u93 93),Z6921,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1897,Z3670,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨Z910,Z7416,Z910,Z910⟩,Z2402,Z4062,Z5482⟩,⟨(R u71 Z1167 71),(R Z2850 u63 63),(R Z4404 u93 93),(R (R Z5776 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6799,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1640,Z3386,(R (R Z4824 u76 76) u93 93)⟩,⟨⟨(R u7 Z713 7),Z6971,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1995 7),Z3821,(R Z5272 u106 106)⟩,⟨⟨(R u84 Z1007 84),Z7506,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2544 121),Z4204,(R (R Z5543 u93 93) u106 106)⟩,⟨(R u57 Z1248 57),(R u121 Z2957 121),(R (R Z4562 u106 106) u112 112),(R Z5817 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5838 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1277 121),(R u126 (R u121 Z2992 121) 126),(R Z4576 u106 106)⟩,⟨⟨(R u7 Z336 7),(R Z6808 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1650,Z3428,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u71 Z740 71),Z6981,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u121 Z2121 121),Z3830,(R Z5285 u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z7567,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2560,(R Z4244 u120 120),(R (R Z5549 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6314,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1390 u75 75),(R u121 Z3058 121),(R Z4624 u112 112)⟩,⟨⟨Z456,Z6836,Z456,Z456⟩,Z1712,Z3545,(R Z4899 u76 76)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z7073,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,Z2246,(R Z3974 u76 76),(R Z5377 u106 106)⟩,⟨⟨(R Z1074 u93 93),(R Z7648 u28 28),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R Z2662 u116 116),(R Z4304 u120 120),(R Z5615 u106 106)⟩⟩,⟨⟨⟨Z87,Z6733,Z87,Z87⟩,(R (R Z1472 u30 30) u61 61),(R u127 Z3255 127),Z4696⟩,⟨⟨(R u11 Z555 11),Z6886,(R u11 Z555 11),(R u11 Z555 11)⟩,(R u104 (R u100 Z1845 100) 104),Z3615,(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u84 Z894 84),Z7323,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z2344 u110 110) u125 125),(R Z4026 u76 76),(R Z5436 u112 112)⟩,⟨⟨Z1128,Z7837,Z1128,Z1128⟩,(R Z2769 u125 125),(R Z4358 u120 120),(R Z5762 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6781,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u127 Z1597 127),Z3341,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z663,Z6934,Z663,Z663⟩,(R u104 (R u102 Z1953 102) 104),Z3762,(R Z5198 u106 106)⟩,⟨⟨(R u84 Z945 84),(R Z7449 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z2449 u103 103) u112 112),Z4090,(R Z5490 u112 112)⟩,⟨Z1182,(R (R Z2874 u103 103) u120 120),(R Z4430 u106 106),(R (R Z5783 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5843 u112 112),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z3020 57),(R Z4584 u106 106)⟩,⟨⟨(R u7 Z342 7),Z6815,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1654,Z3447,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R Z754 u75 75),Z7054,(R Z754 u75 75),(R Z754 u75 75)⟩,(R u46 Z2154 46),Z3854,(R (R Z5295 u112 112) u120 120)⟩,⟨⟨Z1025,(R Z7589 u28 28),Z1025,Z1025⟩,(R Z2608 u116 116),(R Z4260 u93 93),(R (R Z5567 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6715,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1421,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4640 u120 120)⟩,⟨⟨(R Z487 u76 76),(R Z6842 u28 28),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u102 Z1744 102),Z3568,(R Z4942 u106 106)⟩,⟨⟨(R u65 Z840 65),Z7079,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2254,(R Z3988 u76 76),(R Z5390 u112 112)⟩,⟨⟨Z1079,(R Z7688 u28 28),Z1079,Z1079⟩,(R u52 Z2667 52),Z4318,(R Z5633 u112 112)⟩⟩,⟨⟨⟨Z141,Z6741,Z141,Z141⟩,(R u126 Z1544 126),(R u127 (R Z3260 u125 125) 127),(R Z4710 u120 120)⟩,⟨⟨Z620,Z6892,Z620,Z620⟩,(R u100 Z1853 100),Z3633,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z7353 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u62 (R u46 Z2351 46) 62),(R Z4036 u76 76),(R Z5468 u106 106)⟩,⟨(R u7 Z1141 7),(R u126 (R u102 Z2806 102) 126),(R (R Z4382 u93 93) u106 106),(R (R Z5768 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6786,(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3357,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R Z700 u110 110),Z6942,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u102 Z1960 102),Z3780,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨Z969,Z7483,Z969,Z969⟩,(R u57 Z2509 57),Z4108,Z5497⟩,⟨Z1210,(R u57 Z2945 57),Z4450,(R (R Z5799 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5848 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1337,(R u57 Z3034 57),Z4600⟩,⟨⟨(R u65 Z418 65),Z6820,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u1 Z1663 1),Z3500,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z774,Z7061,Z774,Z774⟩,(R Z2237 u75 75),Z3861,(R Z5320 u112 112)⟩,⟨⟨Z1041,Z7599,Z1041,Z1041⟩,Z2613,Z4278,(R (R Z5574 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6719,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1429 84),(R u126 Z3201 126),(R (R Z4662 u112 112) u120 120)⟩,⟨⟨(R u11 Z496 11),Z6849,(R u11 Z496 11),(R u11 Z496 11)⟩,(R u102 Z1757 102),Z3589,Z4960⟩,⟨⟨(R u65 Z856 65),Z7293,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u100 Z2276 100),(R Z3998 u76 76),(R (R Z5400 u112 112) u120 120)⟩,⟨⟨Z1105,(R Z7734 u28 28),Z1105,Z1105⟩,Z2719,Z4338,Z5638⟩⟩,⟨⟨⟨Z194,Z6766,Z194,Z194⟩,Z1553,(R u126 Z3303 126),(R Z4724 u120 120)⟩,⟨⟨Z632,Z6917,Z632,Z632⟩,(R (R u100 Z1868 100) u116 116),Z3647,(R Z5036 u112 112)⟩,⟨⟨(R u84 Z906 84),Z7412,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u62 (R u46 Z2364 46) 62),(R Z4044 u76 76),Z5476⟩,⟨(R u71 Z1158 71),(R u126 (R u102 Z2818 102) 126),(R Z4398 u93 93),(R (R Z5772 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),Z6794,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,Z1634,Z3382,(R (R Z4810 u76 76) u120 120)⟩,⟨⟨(R Z704 u110 110),Z6959,(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R u102 Z1975 102) u110 110),Z3805,(R Z5269 u106 106)⟩,⟨⟨(R u84 Z1001 84),(R Z7502 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2538 121),Z4196,(R Z5506 u120 120)⟩,⟨Z1235,(R u121 Z2952 121),(R Z4556 u106 106),Z5809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u11 Z1358 11),(R u121 Z3048 121),(R Z4612 u120 120)⟩,⟨⟨(R u65 Z431 65),Z6828,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1695 65),Z3524,(R (R Z4887 u76 76) u112 112)⟩,⟨⟨Z787,Z7069,Z787,Z787⟩,(R Z2241 u75 75),Z3866,(R Z5345 u112 112)⟩,⟨⟨Z1062,Z7636,Z1062,Z1062⟩,Z2651,Z4292,(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6725,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1443 u76 76),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4678⟩,⟨⟨(R u11 Z547 11),Z6868,(R u11 Z547 11),(R u11 Z547 11)⟩,(R Z1791 u3 3),Z3596,(R Z4984 u112 112)⟩,⟨⟨Z882,Z7303,Z882,Z882⟩,Z2310,(R Z4018 u76 76),(R Z5409 u120 120)⟩,⟨⟨Z1124,(R Z7755 u28 28),Z1124,Z1124⟩,Z2748,Z4348,(R Z5755 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6770,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1577 u63 63),Z3323,(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z652,(R Z6922 u28 28),Z652,Z652⟩,(R u102 Z1902 102),Z3752,(R Z5040 u112 112)⟩,⟨⟨Z915,(R Z7424 u28 28),Z915,Z915⟩,(R Z2427 u63 63),Z4064,Z5483⟩,⟨(R u71 Z1169 71),(R Z2851 u63 63),(R Z4406 u93 93),(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z6803,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1641,Z3388,(R Z4832 u76 76)⟩,⟨⟨(R u11 (R u7 Z716 7) 11),(R Z6972 u28 28),(R u11 (R u7 Z716 7) 11),(R u11 (R u7 Z716 7) 11)⟩,Z2083,Z3823,(R Z5273 u106 106)⟩,⟨⟨(R u84 Z1008 84),Z7511,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2547 121),(R Z4214 u106 106),(R (R (R Z5544 u93 93) u106 106) u112 112)⟩,⟨(R u121 Z1265 121),(R u121 Z2961 121),(R (R Z4564 u106 106) u112 112),(R Z5818 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5839 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1282 u93 93),(R u126 (R u121 Z2996 121) 126),(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R u7 Z337 7),Z6809,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1651,Z3443,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R u71 Z745 71),Z6983,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2126 121),Z3833,(R Z5292 u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7569,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u52 Z2576 52),Z4248,(R Z5553 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6350,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1391 u75 75),(R u121 Z3059 121),Z4628⟩,⟨⟨Z459,Z6838,Z459,Z459⟩,(R (R Z1735 u36 36) u38 38),Z3563,(R (R Z4901 u76 76) u120 120)⟩,⟨⟨(R u1 Z814 1),Z7075,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2248,(R Z3976 u76 76),(R Z5378 u106 106)⟩,⟨⟨(R Z1075 u93 93),Z7666,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R Z2663 u116 116),Z4308,(R Z5618 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u126 Z1539 126),(R u127 Z3257 127),(R Z4698 u120 120)⟩,⟨⟨Z557,Z6887,Z557,Z557⟩,(R u100 Z1846 100),Z3616,(R Z5015 u106 106)⟩,⟨⟨Z895,Z7332,Z895,Z895⟩,(R (R Z2345 u110 110) u125 125),(R Z4028 u76 76),(R Z5465 u106 106)⟩,⟨(R u7 Z1132 7),(R Z2770 u125 125),(R Z4360 u120 120),(R Z5763 u106 106)⟩⟩,⟨⟨⟨Z268,Z6782,Z268,Z268⟩,(R u127 Z1598 127),Z3351,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u46 Z665 46),Z6937,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u104 (R u102 Z1954 102) 104),Z3763,(R Z5201 u112 112)⟩,⟨⟨(R u84 Z947 84),Z7454,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u46 Z2458 46),(R Z4096 u112 112),(R (R Z5491 u112 112) u120 120)⟩,⟨Z1197,(R u52 Z2885 52),(R Z4432 u106 106),(R Z5784 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5844 u112 112) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z3021 57),Z4590⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z6817,(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,Z1655,Z3449,(R (R Z4869 u76 76) u112 112)⟩,⟨⟨Z758,Z7056,Z758,Z758⟩,Z2189,Z3858,(R Z5296 u112 112)⟩,⟨⟨Z1028,(R Z7590 u28 28),Z1028,Z1028⟩,(R Z2610 u116 116),Z4262,(R (R (R Z5569 u93 93) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6716,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1422 84),(R Z3118 u116 116),Z4644⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z6844 u28 28),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u102 (R u100 Z1750 100) 102),Z3570,(R Z4945 u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z7097 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2255,(R Z3990 u76 76),(R Z5397 u112 112)⟩,⟨⟨Z1082,Z7698,Z1082,Z1082⟩,(R u52 Z2668 52),(R Z4330 u106 106),(R Z5634 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6744,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u126 Z1545 126),(R u127 (R Z3261 u125 125) 127),(R Z4712 u120 120)⟩,⟨⟨Z621,Z6894,Z621,Z621⟩,(R u104 (R u100 Z1855 100) 104),Z3642,(R Z5019 u106 106)⟩,⟨⟨(R u84 Z903 84),(R Z7355 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u62 (R u46 Z2354 46) 62),(R (R Z4038 u76 76) u120 120),(R Z5469 u106 106)⟩,⟨(R u7 Z1143 7),(R u126 Z2807 126),(R (R Z4384 u93 93) u106 106),(R (R Z5769 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z6789,(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3373,(R (R Z4796 u76 76) u120 120)⟩,⟨⟨(R Z701 u110 110),Z6947,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u104 (R u102 Z1962 102) 104),Z3783,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R u84 Z997 84),Z7489,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u57 Z2512 57),(R Z4112 u120 120),(R Z5500 u120 120)⟩,⟨(R u84 Z1213 84),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4452,(R Z5800 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5850 u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1339,(R u127 (R u121 Z3045 121) 127),Z4602⟩,⟨⟨(R u65 Z421 65),Z6822,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u1 Z1666 1),Z3501,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨Z777,Z7062,Z777,Z777⟩,(R Z2238 u75 75),Z3862,(R (R Z5330 u93 93) u106 106)⟩,⟨⟨Z1044,Z7627,Z1044,Z1044⟩,(R u52 Z2619 52),Z4280,(R (R Z5578 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6720,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1431 84),(R u126 Z3203 126),(R Z4666 u112 112)⟩,⟨⟨(R u11 Z503 11),Z6850,(R u11 Z503 11),(R u11 Z503 11)⟩,(R (R Z1787 u3 3) u36 36),Z3591,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨Z859,Z7295,Z859,Z859⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z4010 u76 76) u106 106),(R Z5401 u112 112)⟩,⟨⟨Z1107,(R Z7735 u28 28),Z1107,Z1107⟩,Z2735,(R Z4342 u112 112),(R Z5640 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6767,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1554,Z3318,(R Z4736 u76 76)⟩,⟨⟨(R Z646 u93 93),Z6918,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1871,Z3649,(R Z5037 u112 112)⟩,⟨⟨Z907,(R Z7413 u28 28),Z907,Z907⟩,(R u62 (R u46 Z2367 46) 62),Z4058,(R Z5478 u120 120)⟩,⟨(R u71 Z1163 71),Z2825,(R Z4400 u93 93),(R Z5774 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6795,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1637,Z3384,(R Z4811 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6961 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1990 7),Z3806,(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R u84 Z1002 84),Z7503,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2541 121),(R Z4198 u93 93),(R (R Z5511 u93 93) u106 106)⟩,⟨(R u57 Z1239 57),(R u121 Z2955 121),(R Z4558 u106 106),Z5812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6110,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1363 u28 28),(R u127 (R u121 Z3055 121) 127),Z4614⟩,⟨⟨Z440,Z6830,Z440,Z440⟩,(R u65 Z1700 65),Z3527,(R Z4889 u76 76)⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z7070,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,Z2242,Z3868,(R Z5374 u106 106)⟩,⟨⟨(R Z1070 u93 93),Z7637,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2658,Z4294,(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6728,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1461,(R u127 Z3245 127),(R Z4682 u120 120)⟩,⟨⟨(R u11 Z548 11),Z6871,(R u11 Z548 11),(R u11 Z548 11)⟩,(R u100 Z1794 100),Z3610,Z4985⟩,⟨⟨Z884,Z7308,Z884,Z884⟩,Z2334,(R Z4020 u76 76),(R (R Z5421 u93 93) u106 106)⟩,⟨⟨Z1125,(R Z7763 u28 28),Z1125,Z1125⟩,Z2757,Z4350,(R (R Z5758 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6772,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u127 Z1586 127),Z3326,(R (R Z4744 u76 76) u112 112)⟩,⟨⟨Z653,Z6925,Z653,Z653⟩,(R u102 Z1903 102),Z3756,Z5042⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7444 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u127 Z2439 127),(R Z4068 u93 93),(R Z5485 u120 120)⟩,⟨(R u71 Z1171 71),(R u127 Z2862 127),(R (R Z4410 u93 93) u120 120),(R Z5779 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6805,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1643,Z3390,(R (R Z4835 u76 76) u120 120)⟩,⟨⟨(R u7 Z719 7),Z6973,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2086 57),Z3824,(R (R Z5274 u106 106) u120 120)⟩,⟨⟨(R u84 Z1010 84),Z7513,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2548 121),(R Z4216 u106 106),(R (R Z5545 u93 93) u106 106)⟩,⟨(R u121 Z1270 121),(R u121 Z2962 121),(R Z4566 u106 106),(R (R Z5820 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5840 u112 112) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1288,(R u126 (R u121 Z2998 121) 126),(R (R Z4580 u106 106) u120 120)⟩,⟨⟨(R u7 Z339 7),Z6811,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1652,Z3445,(R (R Z4863 u76 76) u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z6992 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2128 121),Z3835,(R Z5293 u112 112)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z7577,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2585 u54 54) u58 58),Z4254,(R (R Z5559 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6478,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1392 u75 75),(R u121 Z3060 121),Z4630⟩,⟨⟨Z472,(R Z6840 u28 28),Z472,Z472⟩,(R u102 (R u100 Z1739 100) 102),Z3564,(R Z4927 u106 106)⟩,⟨⟨(R u1 Z817 1),Z7076,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2249,(R Z3984 u76 76),(R (R Z5379 u106 106) u120 120)⟩,⟨⟨Z1076,Z7672,Z1076,Z1076⟩,(R Z2664 u116 116),(R Z4314 u93 93),(R Z5625 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6738 u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u126 Z1541 126),(R u127 (R Z3258 u125 125) 127),Z4702⟩,⟨⟨Z599,Z6889,Z599,Z599⟩,(R u100 Z1848 100),Z3619,(R Z5016 u106 106)⟩,⟨⟨Z897,Z7334,Z897,Z897⟩,(R (R Z2346 u110 110) u125 125),(R Z4030 u76 76),(R (R Z5466 u106 106) u112 112)⟩,⟨(R u7 Z1135 7),(R Z2771 u125 125),Z4362,(R (R Z5765 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6783 u28 28),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1600 u93 93),Z3352,(R (R Z4781 u76 76) u120 120)⟩,⟨⟨Z679,Z6939,Z679,Z679⟩,(R u102 Z1956 102),Z3764,(R Z5212 u106 106)⟩,⟨⟨(R u84 Z950 84),Z7464,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z2479 u40 40) u64 64),Z4100,(R Z5492 u112 112)⟩,⟨(R Z1207 u20 20),(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z4442 u112 112),(R (R Z5786 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5845 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1328,(R u57 Z3022 57),(R Z4594 u112 112)⟩,⟨⟨(R u1 Z392 1),Z6818,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1656,Z3471,(R Z4870 u76 76)⟩,⟨⟨Z770,Z7057,Z770,Z770⟩,(R u11 Z2198 11),Z3859,(R Z5304 u120 120)⟩,⟨⟨Z1032,(R Z7591 u28 28),Z1032,Z1032⟩,Z2611,(R Z4274 u106 106),(R (R Z5570 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6717,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1425 84),(R Z3119 u116 116),(R Z4654 u112 112)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z6845 u28 28),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,(R u102 (R u100 Z1751 100) 102),Z3572,(R Z4956 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z7130 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2258,(R (R Z3994 u76 76) u93 93),(R Z5398 u112 112)⟩,⟨⟨Z1088,Z7699,Z1088,Z1088⟩,(R u52 Z2671 52),(R Z4332 u106 106),(R (R Z5635 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z6745,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u126 Z1546 126),(R u127 (R u126 Z3291 126) 127),Z4716⟩,⟨⟨Z625,Z6895,Z625,Z625⟩,(R u100 Z1859 100),Z3644,(R Z5022 u112 112)⟩,⟨⟨(R u84 Z904 84),(R Z7356 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u62 (R u46 Z2358 46) 62),(R (R Z4040 u76 76) u120 120),(R (R Z5470 u106 106) u120 120)⟩,⟨(R u7 Z1145 7),(R u126 (R u102 Z2815 102) 126),(R (R Z4394 u93 93) u112 112),(R (R Z5770 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z6790,(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3376,(R (R Z4803 u76 76) u106 106)⟩,⟨⟨(R Z702 u110 110),Z6950,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u104 (R u102 Z1966 102) 104),Z3801,(R Z5237 u106 106)⟩,⟨⟨(R u84 Z998 84),Z7492,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u57 Z2518 57),Z4116,Z5501⟩,⟨(R u84 Z1219 84),(R u121 Z2949 121),Z4464,Z5803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5958,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1340,(R u121 Z3046 121),Z4604⟩,⟨⟨(R u65 Z422 65),Z6823,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1672 1),Z3505,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨Z778,Z7064,Z778,Z778⟩,(R Z2239 u75 75),Z3863,(R (R Z5333 u93 93) u112 112)⟩,⟨⟨Z1053,(R Z7633 u28 28),Z1053,Z1053⟩,(R u52 Z2620 52),Z4284,(R Z5609 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6722,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1435 84),(R u126 Z3206 126),(R Z4668 u112 112)⟩,⟨⟨(R u11 (R Z514 u3 3) 11),Z6863,(R u11 (R Z514 u3 3) 11),(R u11 (R Z514 u3 3) 11)⟩,(R (R Z1788 u3 3) u36 36),Z3593,(R (R Z4972 u93 93) u112 112)⟩,⟨⟨Z864,Z7296,Z864,Z864⟩,Z2295,(R (R Z4012 u76 76) u106 106),Z5403⟩,⟨⟨Z1114,(R Z7750 u28 28),Z1114,Z1114⟩,(R (R Z2740 u54 54) u61 61),(R Z4344 u112 112),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6768,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1555,Z3319,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z650 u93 93),Z6920,(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z1893 u38 38),Z3663,(R Z5038 u112 112)⟩,⟨⟨Z908,Z7415,Z908,Z908⟩,Z2401,Z4060,(R Z5481 u112 112)⟩,⟨(R u71 Z1165 71),Z2826,(R Z4402 u93 93),(R Z5775 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6797,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1638,Z3385,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R u11 (R u7 Z710 7) 11),Z6962,(R u11 (R u7 Z710 7) 11),(R u11 (R u7 Z710 7) 11)⟩,(R u7 Z1993 7),Z3809,(R Z5271 u106 106)⟩,⟨⟨(R u84 Z1004 84),Z7505,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 Z2542 121),(R Z4200 u93 93),(R (R Z5514 u93 93) u112 112)⟩,⟨(R u57 Z1242 57),(R u121 Z2956 121),(R Z4560 u106 106),(R Z5814 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6134,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1388 u75 75),(R u127 (R u121 Z3056 121) 127),Z4616⟩,⟨⟨Z452,Z6832,Z452,Z452⟩,(R u65 Z1701 65),Z3530,(R Z4892 u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),Z7071,(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,Z2243,Z3875,(R (R Z5375 u106 106) u112 112)⟩,⟨⟨Z1072,Z7642,Z1072,Z1072⟩,(R Z2660 u116 116),Z4296,(R Z5613 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6730,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1469 u30 30) u61 61),(R u127 Z3246 127),Z4686⟩,⟨⟨(R u11 Z551 11),Z6878,(R u11 Z551 11),(R u11 Z551 11)⟩,(R u100 Z1799 100),Z3613,(R Z5012 u106 106)⟩,⟨⟨(R u84 Z891 84),Z7309,(R u84 Z891 84),(R u84 Z891 84)⟩,Z2336,(R (R Z4022 u76 76) u112 112),(R (R Z5424 u93 93) u112 112)⟩,⟨⟨Z1126,Z7827,Z1126,Z1126⟩,(R Z2766 u125 125),Z4352,(R Z5759 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6773,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u127 Z1588 127),Z3333,(R Z4745 u76 76)⟩,⟨⟨Z654,Z6928,Z654,Z654⟩,(R u102 Z1905 102),Z3759,(R Z5044 u120 120)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7445 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u127 Z2443 127),(R Z4082 u106 106),(R Z5488 u112 112)⟩,⟨(R u71 Z1172 71),(R u127 Z2866 127),(R (R Z4412 u93 93) u120 120),(R (R Z5780 u106 106) u120 120)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z6806,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,Z1646,Z3422,(R Z4836 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6975,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u57 Z2097 57),Z3827,(R Z5275 u106 106)⟩,⟨⟨(R u84 Z1013 84),Z7516,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2550 121),(R Z4228 u112 112),(R (R Z5546 u93 93) u106 106)⟩,⟨(R u121 Z1271 121),(R u121 Z2963 121),(R Z4568 u106 106),(R Z5821 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14661 ok14661)
