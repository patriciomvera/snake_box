import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473717) (lf 999900283352629284) (lf 90117)) (node (lf 846764701413179532) (lf 125353386082368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9076653868811560468630) (lf 8265042159511796252716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 7453160220494521352200) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 10268778629) (lf 3539301) (lf 999903583229689918) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 8855419039062914973748) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 7305586270103599759372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 1035911484024225803) (lf 14026940557) (lf 14026940557)) (node (lf 1044936280432230536) (lf 1080947480969347096) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698504387) (lf 1026930672914726970) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011328954544) (lf 7010456383720266088468) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 18143619768329) (lf 98961818288139) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124835161333678096) (lf 85767678853148) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1720516) (lf 8486529204579442917448) (lf 1720516) (lf 1720516)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3408193) (lf 999900283486847014) (lf 1597573)) (node (lf 10671579287) (lf 1008916276754251848) (lf 10671579287) (lf 10671579287)) (node (lf 1414162721943142426) (lf 9150593961442522431532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709957996704) (lf 7010501413119470108680) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 127558248497246) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 8486204919017992585240) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 1026920777309962294) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241481) (lf 828752500785184780) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094675) (lf 981870486713761803) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510458380) (lf 8412697165899917639704) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1035953265466703930) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 1116991672963498036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 1035913683047989276) (lf 3959840787) (lf 3959840787)) (node (lf 8120885321) (lf 1117018059967332438) (lf 8120885321) (lf 8120885321)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1044931881982099498) (lf 1409392645)) (node (lf 53330676293649) (lf 126452897726550) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309039) (lf 900818886352912436) (lf 4228309039) (lf 4228309039)) (node (lf 1859747) (lf 7674638242969750470664) (lf 1859747) (lf 1859747))) (node (node (lf 385035) (lf 3506559) (lf 1044949475913236548) (lf 385035)) (node (lf 11745419427) (lf 7379508360984463310872) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 8486403093894271664182) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 828759097855049740) (lf 7584211047) (lf 7584211047))) (node (node (lf 99516339626131) (lf 94567328645164) (lf 99516339626131) (lf 99516339626131)) (node (lf 846773498580074636) (lf 774704902110019612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62127843434569) (lf 126450683002944) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905775456441) (lf 7305649325995941199894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 1035927978913873974) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 810742495222071340) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 9150621013826612281444) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3391835) (lf 936849889374634032) (lf 1105927)) (node (lf 1008894837821505680) (lf 1026943867054456843) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033746499) (lf 900818887292551220) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 7305793433487435923464) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695919) (lf 83571943931928) (lf 1695919) (lf 1695919)) (node (lf 15637880999) (lf 9150404799263056248856) (lf 15637880999) (lf 15637880999)) (node (lf 128106595131529) (lf 9150593966940080570422) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856716849) (lf 8781505939988143390732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 1080958476085460999) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 819740897981153308) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 1117024657037197376) (lf 16174948497) (lf 16174948497)) (node (lf 17248952545) (lf 1044939577221431318) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329101) (lf 123154631229498) (lf 1946329101) (lf 1946329101)) (node (lf 11437512780695877238806) (lf 94563771826220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 6493920521460625080328) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 8781587015776552484896) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 7674737337554715590692) (lf 155655)) (node (lf 4228128799) (lf 126452897726528) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 9150485875051465343020) (lf 12416639129) (lf 12416639129)) (node (lf 6510338081) (lf 828747002958528520) (lf 6510338081) (lf 6510338081))) (node (node (lf 13490135177) (lf 3457383) (lf 936856486981271620) (lf 13490135177)) (node (lf 55528894341157) (lf 1117019159478976523) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 8855446060660679245876) (lf 15369543875) (lf 15369543875)) (node (lf 15638257893) (lf 6125012663782550487052) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879587985) (lf 1116976279532273688) (lf 11879587985) (lf 11879587985)) (node (lf 10994466657705893576714) (lf 8265042148516679974936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027366541) (lf 123151745466426) (lf 14027366541) (lf 14027366541)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 1008905279020367879) (lf 2214797333) (lf 2214797333)) (node (lf 11879686289) (lf 1035913683047809052) (lf 11879686289) (lf 11879686289)) (node (lf 1605780) (lf 9150666034429723279432) (lf 1605780) (lf 1605780)) (node (lf 3195149) (lf 7674611231267590848538) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3547567) (lf 8191210143922015158310) (lf 1597575)) (node (lf 14966579351) (lf 1035937874518523976) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 9150666019036560490540) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 828753600028393480) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3424633) (lf 1044942878440718398) (lf 95118293082253)) (node (lf 15369281669) (lf 774702703086764056) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 900819985864589366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 6272640659568023879692) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 1116978477548142599) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292621) (lf 8412724187497681911832) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1117019159478976570) (lf 7449862223) (lf 7449862223)) (node (lf 974903) (lf 5903651740395191353366) (lf 974903) (lf 974903))) (node (node (lf 828750302635278472) (lf 100059853537291) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282388643) (lf 8855419025868775440412) (lf 12282388643) (lf 12282388643)) (node (lf 6510157849) (lf 8412724223781565628506) (lf 6510157849) (lf 6510157849)) (node (lf 3211543) (lf 1044943975536443418) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 999900283755282474) (lf 4630683653)) (node (lf 87046201075363972919787536) (lf 131948912230411) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819284126) (lf 1026919677798334516) (lf 12819284126) (lf 12819284126)) (node (lf 1603336999258325028) (lf 882806691161735176) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187975) (lf 9060401163) (lf 8191291226307494019142) (lf 1187975)) (node (lf 15503581351) (lf 8412526029114077249560) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 1008906378532274230) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584210991) (lf 1044931879968833548) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537345173) (lf 94567060389932) (lf 10537345173) (lf 10537345173)) (node (lf 4228259887) (lf 8855211860285916020764) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1026940568519524416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754200477880) (lf 8191102048734865047574) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 981871590655615114) (lf 4295442443) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 103915996881045) (lf 8412526040109193527340) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 5534653800828964536328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326241) (lf 909828290536620064) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3178845) (lf 7453340386469849055280) (lf 581639)) (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8486403092794760036404) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 7453376393276635529224) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731789) (lf 900803493189845003) (lf 2214731789) (lf 2214731789)) (node (lf 15637815461) (lf 981868287690752024) (lf 15637815461) (lf 15637815461)) (node (lf 8560226109437932765320) (lf 9150620988537844842550) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192074449) (lf 8781541968785162420236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279781031942) (lf 1116987273641295883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 8855256896282189807644) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 1035937872303800392) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638235) (lf 131950724382778) (lf 103914654638235) (lf 103914654638235)) (node (lf 101717107859607) (lf 1035922479140782124) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087639) (lf 7305577260705321746440) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 1044928583178731558) (lf 286739)) (node (lf 6375596059) (lf 136348502523968) (lf 6375596059) (lf 6375596059)) (node (lf 16711622837) (lf 1035922479141011500) (lf 16711622837) (lf 16711622837)) (node (lf 794657) (lf 828750301493461000) (lf 794657) (lf 794657))) (node (node (lf 221195) (lf 3408241) (lf 936857586492899398) (lf 221195)) (node (lf 10773348923200854310916) (lf 6715317487938654404632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369576645) (lf 8855473082258443518004) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 810733704162213916) (lf 1204243) (lf 1204243)) (node (lf 11745452195) (lf 9150485864056349065240) (lf 11745452195) (lf 11745452195)) (node (lf 13557596300) (lf 1008926169741606970) (lf 13557596300) (lf 13557596300)) (node (lf 2023603) (lf 7305658332095684329492) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 1026919677798285323) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328720) (lf 8043681221830785957916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376054807) (lf 1080983764853276758) (lf 6376054807) (lf 6376054807)) (node (lf 3326221) (lf 8191147086930162090010) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3260741) (lf 7453376409769309945894) (lf 1335443)) (node (lf 35736342749213) (lf 1117002667811340360) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 819754093999734836) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 7674593206973476683784) (lf 15504023779) (lf 15504023779))) (node (node (lf 10537246853) (lf 3187075) (lf 8191264200311683235902) (lf 10537246853)) (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1026920777310011446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 8191102043237306908684) (lf 16040681643) (lf 16040681643))) (node (node (lf 7748434236364146507923) (lf 810742494416699403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511141) (lf 8855464059666025971736) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 1008916274136809536) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7305604289999667413014) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437539397651) (lf 900819985864507403) (lf 32437539397651) (lf 32437539397651)) (node (lf 29140480991253) (lf 8855446047466539712540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956272664) (lf 8486529214475047567450) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3326231) (lf 1044925284241145888) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3293521) (lf 7674701312056231444522) (lf 11074084997)) (node (lf 123705863954585) (lf 1008926169741606923) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356162593) (lf 900818886352961588) (lf 35738356162593) (lf 35738356162593)) (node (lf 127558718603460) (lf 999900281473581064) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1302667) (lf 774702707851493400) (lf 1071984267951456326) (lf 1302667)) (node (lf 8486322024707295297670) (lf 819738698957897752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1116992771199778870) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194343) (lf 936849886958714892) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 981879286095626284) (lf 10537312389) (lf 10537312389)) (node (lf 7449468971) (lf 810733699129049116) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 1026943867054456896) (lf 14027448521) (lf 14027448521)) (node (lf 2097340) (lf 1044931880639922198) (lf 2097340) (lf 2097340))) (node (node (lf 18143888236565) (lf 109955995090955) (lf 18143888236565) (lf 18143888236565)) (node (lf 846776247694688404) (lf 819749694476828716) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122060489244826) (lf 828739306377019400) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 7305766425083811184672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7674737344151785357360) (lf 1630343)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1008905279020646452) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1044946173351772168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 981868290979348504) (lf 3288473609) (lf 3288473609)) (node (lf 12416589961) (lf 1080947480969297944) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 119852807749690) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 1044957168736649228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 711652314142883974) (lf 98959939239947) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688749) (lf 85767678803996) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 8412697192288196706376) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 109955995140107) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015642742935) (lf 94563771875372) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 5682272789415183171592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 7305676355290286866468) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 882806693175001126) (lf 1106053)) (node (lf 10805829787) (lf 109960223178824) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 8412697176895033917484) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 7674566185375712411656) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3539313) (lf 936859785516154954) (lf 1269899)) (node (lf 15369281699) (lf 702645110525100056) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 900819985864540214) (lf 1613957) (lf 1613957)) (node (lf 132506789388489) (lf 8781343810401557757964) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812127763) (lf 85766202163211) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 1035911484024733720) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1026943867054456890) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 936849887495585812) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88520954912905) (lf 1080962875944468532) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 8855337961075482624028) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 1080987063388209238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3211591) (lf 8781541983078813581350) (lf 872488965)) (node (lf 53328528777241) (lf 123154362794070) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 8486322028001467220020) (lf 4362592303) (lf 4362592303)) (node (lf 1892579) (lf 828759097586614280) (lf 1892579) (lf 1892579))) (node (node (lf 139275) (lf 3383707) (lf 1044957172092092478) (lf 139275)) (node (lf 10846928735012479320070) (lf 9150359763266782461976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 900819986804178998) (lf 1646665) (lf 1646665)) (node (lf 15973564586) (lf 7305676342096147333132) (lf 15973564586) (lf 15973564586))) (node (node (lf 29139004497941) (lf 94561892663307) (lf 29139004497941) (lf 29139004497941)) (node (lf 846773498580123812) (lf 9150666008041444212760) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 1117002666804314176) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7305631311597431685142) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1008906381149601846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 169328347742228) (lf 9150620974244193681436) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 9150666044325327929434) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 1044926383752790048) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 8781541985277836836906) (lf 11074183301)) (node (lf 123705863905425) (lf 1117012563415990362) (lf 123705863905425) (lf 123705863905425)) (node (lf 175926222913568) (lf 1026919677798383668) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 7305766411889671651336) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 819738704125280280) (lf 1433735) (lf 1433735)) (node (lf 12416589991) (lf 8043600154838469885976) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614601) (lf 8855419040162426601526) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 7453340366678639755276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 8264952078723155656732) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 1080989262411497536) (lf 16174948553) (lf 16174948553)) (node (lf 210014640521278) (lf 999900282413105174) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1946378261) (lf 119856096297018) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 8855256905078282829868) (lf 34638307581975) (lf 34638307581975)) (node (lf 745501) (lf 5534689829625983565832) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 1044939577892519968) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 882809992917844030) (lf 9740205138888510980100)) (node (lf 12013854883) (lf 1080989263955099748) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715013) (lf 1116991671688151092) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870068535266394278) (lf 1071984263790706696) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 1026904284635267079) (lf 5436219409) (lf 5436219409)) (node (lf 828759099600830600) (lf 981868287690801176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695947) (lf 136347495432250) (lf 1695947) (lf 1695947)) (node (lf 1153054011731804368) (lf 828744804740546580) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 900818890580885556) (lf 1253401) (lf 1253401)) (node (lf 62125695672337) (lf 1035913683047759900) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 8412724213885960978504) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 119855827861568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076653869361651925158) (lf 1035922479140831276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 127555698196516) (lf 155653)) (node (lf 1302559) (lf 125351036977163) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 8412616112101741101100) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 7674521149379438624776) (lf 1843297) (lf 1843297))) (node (node (lf 13490004101) (lf 3359079) (lf 127556101013566) (lf 13490004101)) (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 9150566944242804670516) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404901) (lf 7453160222693544607756) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715081) (lf 1080947482513244184) (lf 10805715081) (lf 10805715081)) (node (lf 1044936280432214152) (lf 1116976278525181976) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027415749) (lf 1035937872303685690) (lf 14027415749) (lf 14027415749)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 11879702701) (lf 981870486714056732) (lf 11879702701) (lf 11879702701)) (node (lf 1720468) (lf 8855464086054305038408) (lf 1720468) (lf 1720468)) (node (lf 3293449) (lf 7010528444612839030810) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3440961) (lf 127555698212902) (lf 1138823)) (node (lf 12819095707) (lf 1008916274136809483) (lf 12819095707) (lf 12819095707)) (node (lf 11584834533905444192282) (lf 8855464070661142249516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140752589668512) (lf 7231862342004387381256) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 1071978769453793374) (lf 9887580933094851559428)) (node (lf 15369347237) (lf 9150287705672744402968) (lf 15369347237) (lf 15369347237)) (node (lf 47834058006599) (lf 1035927976698921014) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 7010501415318493364236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 981870490002604060) (lf 12013707411) (lf 12013707411)) (node (lf 1351104630041640972) (lf 8486484142194890063896) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 1080989262411497530) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7674737328758622568468) (lf 8121147447) (lf 8121147447))) (node (node (lf 720660063086346376) (lf 100064618299446) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282405043) (lf 1116978477548617756) (lf 12282405043) (lf 12282405043)) (node (lf 5839069209) (lf 1080990361923141718) (lf 5839069209) (lf 5839069209)) (node (lf 3227925) (lf 7305793443383040573466) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 891813892698193962) (lf 2483134469)) (node (lf 87045020344130017658339344) (lf 126450683002891) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96111964126363120197550110) (lf 98961818337332) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 8191147077034557440008) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3539327) (lf 8191264204709729747014) (lf 385055)) (node (lf 12282290339) (lf 810731501582188568) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897103) (lf 7010555458514021908492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10537312403) (lf 900814488306286599) (lf 10537312403) (lf 10537312403)) (node (lf 1433647) (lf 7379472334386467536924) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 131948912230464) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303956185273) (lf 1044925283570057238) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194820755) (lf 1035927976698888203) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 7379508371979579588652) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1044931881311010848) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3440987) (lf 999900284157935664) (lf 73735)) (node (lf 1008894837821472912) (lf 1035951068658057312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13356277955) (lf 8043681235024925491252) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 7674728314962298044424) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7600842271574581133446) (lf 83567178874891) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15637733513) (lf 83567179153432) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 8855464076158700388406) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317723713616) (lf 7453376395475658784780) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517438318590189256710) (lf 1080958476085461003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 819740898383806492) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353737) (lf 981894675970048072) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303889133792) (lf 7305793441184017317910) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10477894764999764770828) (lf 125351036928011) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 101717107957927) (lf 981879282807029804) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338139) (lf 828743704423596040) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 1044957170078826528) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 1044943976207532068) (lf 155659)) (node (lf 6375612447) (lf 126450682822667) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 981879282807259180) (lf 16711622839) (lf 16711622839)) (node (lf 6510338129) (lf 7231817306008113594376) (lf 6510338129) (lf 6510338129))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 999906881764573252) (lf 7379382255801213173892)) (node (lf 55528357404677) (lf 1117024658043895920) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646789) (lf 9150593965840568942644) (lf 1646789) (lf 1646789)) (node (lf 136905372803303) (lf 6272586616372495335436) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027071633) (lf 774704900767711243) (lf 14027071633) (lf 14027071633)) (node (lf 10994520702000933650442) (lf 8412616101106624823320) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13960298692) (lf 125351037157434) (lf 13960298692) (lf 13960298692)) (node (lf 1666396739890462770) (lf 1044923084412551188) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1677893641) (lf 1008905281637974068) (lf 1677893641) (lf 1677893641)) (node (lf 16174686381) (lf 1080949679992602652) (lf 16174686381) (lf 16174686381)) (node (lf 6376054867) (lf 1008926169741606998) (lf 6376054867) (lf 6376054867)) (node (lf 3244301) (lf 8191120065332397817882) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1044939578295173158) (lf 1204363)) (node (lf 14966841503) (lf 1035937872303685643) (lf 14966841503) (lf 14966841503)) (node (lf 103915929829532) (lf 819754092120686644) (lf 103915929829532) (lf 103915929829532)) (node (lf 6913040483) (lf 7010510420318724866056) (lf 6913040483) (lf 6913040483))) (node (node (lf 10537279629) (lf 3449251) (lf 7674737351848366751806) (lf 10537279629)) (node (lf 99517413499013) (lf 7379472332187444281368) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 100061330014262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 828753600296828940) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 103915460059301) (lf 8486511163792654336024) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 1117024657037197370) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302635262088) (lf 100064886784054) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 8120967193) (lf 8486511200076538052698) (lf 8120967193) (lf 8120967193)) (node (lf 3227927) (lf 8191291202118238208026) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 127555698245674) (lf 4630814725)) (node (lf 87046201075363972785569808) (lf 136348502523990) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12819218590) (lf 1035926877187293236) (lf 12819218590) (lf 12819218590)) (node (lf 195719848296484) (lf 891813890416492552) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1302673) (lf 123154362793995) (lf 1044949476047454278) (lf 1302673)) (node (lf 15503646887) (lf 8486313005409049673752) (lf 15503646887) (lf 15503646887)) (node (lf 4899512329) (lf 1026920777310191670) (lf 4899512329) (lf 4899512329)) (node (lf 7449927759) (lf 855785093665898508) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876933) (lf 94563771711499) (lf 10268876933) (lf 10268876933)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 1035947767908483136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136905708339384) (lf 1044926383081701398) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 981870491076804746) (lf 9328656442) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 846777897163571364) (lf 8486313016404165951532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 5682227753418909384712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 936849888300892192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3293533) (lf 1044939578966261808) (lf 1122439)) (node (lf 2885984291) (lf 1080987063388209163) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8855337974269622157364) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 900803497686532120) (lf 3288473613) (lf 3288473613)) (node (lf 12416491657) (lf 1008889885857628184) (lf 12416491657) (lf 12416491657)) (node (lf 1044945627757707400) (lf 9150666024534118629430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192074417) (lf 8191264172823892541452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100615582834835) (lf 819754097288069172) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 9150404801462079504412) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1080973869248593992) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 1044943975268007958) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 136347495383051) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802102669479) (lf 1080958476085575724) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087631) (lf 7674512142180183867400) (lf 6376087631) (lf 6376087631)) (node (lf 3440941) (lf 1044926384021225508) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3440955) (lf 828759099599880230) (lf 548883)) (node (lf 4228112407) (lf 136347495432203) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 1080958476085805100) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510223393) (lf 7010483398720960593928) (lf 6510223393) (lf 6510223393))) (node (node (lf 352267) (lf 3441009) (lf 999907981276201030) (lf 352267)) (node (lf 10773348927598900822020) (lf 702645108646051864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495621) (lf 9150620987438333214772) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 7674539165976971395084) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 819740903148535836) (lf 1543675923) (lf 1543675923)) (node (lf 783720904639398026) (lf 981868287690981400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13960249484) (lf 1026940568519524410) (lf 13960249484) (lf 13960249484)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 1035926879402246196) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 8265042150715703230492) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1117012562409111638) (lf 5839052823) (lf 5839052823)) (node (lf 3162383) (lf 1044931880908357658) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3293509) (lf 7674737338654227218470) (lf 1597587)) (node (lf 35736342749209) (lf 1117002668079775816) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211759) (lf 8043600170231632674868) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876195) (lf 8191102041038283653128) (lf 1876195) (lf 1876195))) (node (node (lf 11610988677) (lf 3219847) (lf 1044946176975650878) (lf 11610988677)) (node (lf 30239724199971) (lf 8412490000317058220056) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035937878814244998) (lf 1035927976698970166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15235375275) (lf 1044926382410612748) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 819749699241558060) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 9150611964845915668504) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1026930672914726976) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 8191048005539336503318) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 100064618528822) (lf 50031738724379) (lf 50031738724379)) (node (lf 169328347856932) (lf 9150593952646429409308) (lf 169328347856932) (lf 169328347856932)) (node (lf 1549304248285069336) (lf 8855464095949909688410) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 3162395) (lf 828753601639006240) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3342673) (lf 8191210146121038413866) (lf 13221568645)) (node (lf 88521223381137) (lf 1008926172627337306) (lf 88521223381137) (lf 88521223381137)) (node (lf 175926223028272) (lf 98961818386484) (lf 175926223028272) (lf 175926223028272)) (node (lf 127558718603428) (lf 127555697967112) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1433739) (lf 774702701744422923) (lf 1044957173300052048) (lf 1433739)) (node (lf 12416508069) (lf 819738699360550936) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147973) (lf 8265123229802647207990) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194319) (lf 999900281742016524) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147990677) (lf 1008900880973791239) (lf 12147990677) (lf 12147990677)) (node (lf 4228243495) (lf 7379508363183486566428) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1035951066443415616) (lf 15101206735) (lf 15101206735)) (node (lf 7449862207) (lf 855785094336987158) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 9060401210) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163456660) (lf 7379517379178834346028) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060489179290) (lf 7010393326728413020168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 7453340377673756033056) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8191246178216592326704) (lf 1122313)) (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1026919677798563892) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 8191291192222633558024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 5435957257) (lf 5435957257)) (node (lf 15637881009) (lf 1116976278525132824) (lf 15637881009) (lf 15637881009)) (node (lf 1486230763019452426) (lf 123151745286202) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 141303419314385) (lf 8781650055176219508748) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 819738705199775878) (lf 98965375107124) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62126769446959) (lf 981870486714007580) (lf 62126769446959) (lf 62126769446959)) (node (lf 12470404365078690807826) (lf 8486484168583169130568) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3449251) (lf 7305631313796454940698) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638229) (lf 9060401216) (lf 103914654638229) (lf 103914654638229)) (node (lf 135802505322647) (lf 981879282807078956) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 5903633718300100444168) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 1044928583044513828) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 891813892429758502) (lf 1138821)) (node (lf 10805829783) (lf 109956934729739) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629418) (lf 8486484153190006341676) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490593) (lf 8191075019440519381000) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1400971) (lf 3359091) (lf 999913478834339920) (lf 1400971)) (node (lf 99517413499043) (lf 8043483061248158040088) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 100061329965110) (lf 15369543813) (lf 15369543813)) (node (lf 16175145189) (lf 7010483400919983849484) (lf 16175145189) (lf 16175145189))) (node (node (lf 5570224147) (lf 900805696441352220) (lf 5570224147) (lf 5570224147)) (node (lf 24741897609229) (lf 1080947480969527320) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1035951066443415610) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7305766418486741418004) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 1116991671687872519) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 9150485866255372320796) (lf 3557187603) (lf 3557187603)) (node (lf 6510272585) (lf 1117015860944044118) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 936849887898239002) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1044957170481479718) (lf 1409359877)) (node (lf 53330676293661) (lf 123151745466379) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 8855256909476329340980) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 7010555456314998652936) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3408255) (lf 1071984267414585406) (lf 253969)) (node (lf 10847144907794593103878) (lf 6715425574329711493144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8043681236124437119030) (lf 44535120453701) (lf 44535120453701)) (node (lf 15168258218) (lf 7453250294686092181516) (lf 15168258218) (lf 15168258218))) (node (node (lf 10182728842672787832836) (lf 94567328596012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 792728653582860428) (lf 6641602571436743295004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 119852807929920) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 7674566193072293806102) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 1008906378532012043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447603) (lf 9150666010240467468316) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376087579) (lf 8855464099248444571744) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 7010528447911373914144) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 855785096081817648) (lf 13221666949)) (node (lf 725166411895472272) (lf 1117012562409111563) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4765294659) (lf 1035926877187342388) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 7674701293364533772296) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695879) (lf 819738698689216523) (lf 1695879) (lf 1695879)) (node (lf 11879637129) (lf 8264961083723387158552) (lf 11879637129) (lf 11879637129)) (node (lf 128106595147913) (lf 9150566945342316298294) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 7674701295563557027852) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650343447) (lf 1026915279751708683) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 1117018059967332416) (lf 14027399313) (lf 14027399313)) (node (lf 210014103650366) (lf 127555698081814) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888187405) (lf 123151745236999) (lf 18143888187405) (lf 18143888187405)) (node (lf 65424633159703) (lf 9150404810258172526636) (lf 65424633159703) (lf 65424633159703)) (node (lf 794653) (lf 5903624711100845686792) (lf 794653) (lf 794653)) (node (lf 3326247) (lf 7305793446681575456800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 891817192172601406) (lf 9740205143286557491204)) (node (lf 15235080355) (lf 1080989262411497483) (lf 15235080355) (lf 15235080355)) (node (lf 1459221259681833026) (lf 8265123228703135580212) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8781695141208057757862) (lf 7010429357724455305228) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432230564) (lf 1008889885857677336) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698504387) (lf 109956934729786) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731804336) (lf 7010438369321756573716) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 18143619768341) (lf 900818886352863243) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446929) (lf 1080949679992553500) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228692) (lf 119852807749643) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9076653869361651925142) (lf 1080958476085624876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373598) (lf 7010438362724686807048) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375413) (lf 1044931881579446308) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 7305766427282834440228) (lf 286725)) (node (lf 2214846491) (lf 125353654517824) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974297) (lf 8486403088396713525292) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 8191029983444245594120) (lf 794719) (lf 794719))) (node (node (lf 10268844169) (lf 3408231) (lf 1071961177267748926) (lf 10268844169)) (node (lf 55528357404707) (lf 1080990361923141643) (lf 55528357404707) (lf 55528357404707)) (node (lf 1614019) (lf 8412724202890844700724) (lf 1614019) (lf 1614019)) (node (lf 136904835916005) (lf 8781325796003048243212) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 1080947480969019403) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 900803494129762328) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 1080973869248479290) (lf 14027415693) (lf 14027415693)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 1677910025) (lf 981883680853491723) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849709) (lf 1008892084880932892) (lf 132503030849709) (lf 132503030849709)) (node (lf 14094467220) (lf 9150611991234194735176) (lf 14094467220) (lf 14094467220)) (node (lf 3326217) (lf 7305676349792728727578) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3473729) (lf 1071957877524906022) (lf 1204359)) (node (lf 14966579355) (lf 1026930675263766600) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 9150611975841031946284) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564843680) (lf 7305649318299359805448) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 130857454469230) (lf 9887652990688889487364)) (node (lf 12148056197) (lf 6715389545532692463640) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1080963973643714614) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081641) (lf 7305649320498383061004) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 14161191059) (lf 14161191059)) (node (lf 1351106279510409228) (lf 8855419023669752184856) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1117018059967332410) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 8191246162823429537812) (lf 974951) (lf 974951))) (node (node (lf 828750302635278484) (lf 100059450884107) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148170915) (lf 8265123215508996046876) (lf 12148170915) (lf 12148170915)) (node (lf 8120885273) (lf 1117019159478976598) (lf 8120885273) (lf 8120885273)) (node (lf 3277077) (lf 7453376403172240179226) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 909828291207708714) (lf 4630618117)) (node (lf 87046200935750735069642768) (lf 126453166162006) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015575691422) (lf 981883680853540916) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 1044931879700398088) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 81605370723245044590002182) (lf 9060220939) (lf 1044946177512521798) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 8043591147639215128600) (lf 15503515811) (lf 15503515811)) (node (lf 4899528713) (lf 9150485880549023481910) (lf 4899528713) (lf 4899528713)) (node (lf 62129856897071) (lf 7305703363693911605260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147925139) (lf 900814492534374444) (lf 12147925139) (lf 12147925139)) (node (lf 3288719403) (lf 8043555121041219354652) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 136347495612480) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754200477928) (lf 828753600967917590) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 711654513434574986) (lf 1080963973643681803) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 103916265447573) (lf 8043591158634331406380) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765570287405265141786) (lf 9150666050922397696102) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 855785095008075808) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3490139) (lf 127555698294832) (lf 188423)) (node (lf 1008894837687255184) (lf 1035951066443415563) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624713411) (lf 8265042163909842763828) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 8191237149027105013768) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187857) (lf 900803493189844999) (lf 1187857) (lf 1187857)) (node (lf 12416589989) (lf 900803493190123544) (lf 12416589989) (lf 12416589989)) (node (lf 1044949476249747652) (lf 9150611981338590085174) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317723713584) (lf 8191246158425383026700) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546404981246148614) (lf 1116987273641295879) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040452267) (lf 7379517370382741323804) (lf 16040452267) (lf 16040452267)) (node (lf 132505178546321) (lf 1008916274136924232) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162371) (lf 7453376400973216923670) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 126450682773515) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015777091751) (lf 1008900880973905964) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 7010429355525432049672) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 1071984265401319456) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 828755801064947750) (lf 286731)) (node (lf 2080595991) (lf 131950455947328) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 1008900880974135340) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510338081) (lf 7305604282303086018568) (lf 6510338081) (lf 6510338081))) (node (node (lf 1138699) (lf 3309935) (lf 1071964475802632260) (lf 1138699)) (node (lf 55528894275589) (lf 1117024657037197323) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369576645) (lf 8855464075059188760628) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404873) (lf 7010456379322219577356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 810733703893778460) (lf 14027202705) (lf 14027202705)) (node (lf 11745468587) (lf 8486403077401597247512) (lf 11745468587) (lf 11745468587)) (node (lf 114362766885004) (lf 126450683002938) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023651) (lf 7010501419716539875348) (lf 2023651) (lf 2023651))) (node (node (lf 2214797321) (lf 1008905279020367883) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833297) (lf 1116978477548437532) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151175) (lf 1026940568519524438) (lf 5839151175) (lf 5839151175)) (node (lf 3260685) (lf 828759098794573850) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7305793449980110340134) (lf 1335435)) (node (lf 8191210140627843104918) (lf 1080973870792310856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 819754092523339828) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 7231871349203642138632) (lf 6778806339) (lf 6778806339))) (node (node (lf 11611021453) (lf 3473785) (lf 8191246185913173721150) (lf 11611021453)) (node (lf 125905692565637) (lf 774702704563159064) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 981884780365217846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878283) (lf 7305658327697637818380) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 8855446045267516456984) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 109956934729792) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 828747003898052630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 900819985864507399) (lf 1269787) (lf 1269787)) (node (lf 819754100241744018) (lf 8412724189696705167388) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120770585) (lf 8855446081551400173658) (lf 8120770585) (lf 8120770585)) (node (lf 3277079) (lf 8781650062872800903194) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 7305766430581369323562) (lf 9463472261)) (node (lf 88521357631641) (lf 136347495612427) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015575691422) (lf 1080962874132086836) (lf 105015575691422) (lf 105015575691422)) (node (lf 125909316706469) (lf 909828288926007304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 702645113813434392) (lf 1044957172628963398) (lf 1433745)) (node (lf 127005875298467) (lf 8855247886883911794712) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416009) (lf 1035927976699150390) (lf 5436416009) (lf 5436416009)) (node (lf 7449927727) (lf 891813890684928012) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957909) (lf 981879282806915079) (lf 12147957909) (lf 12147957909)) (node (lf 3154468903) (lf 6715425576528734748700) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1080983764853276736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140754200363192) (lf 828759098526138390) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 981871590588432522) (lf 109955995090951) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 846777897163571348) (lf 9150395803058917769260) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120410684874907) (lf 6051162634893771505672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 999900283084193824) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3211615) (lf 7305793455477668479024) (lf 1237127)) (node (lf 2886000675) (lf 1117015860944044039) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 9150485879449511854132) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288199) (lf 8191246156226359771144) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 83571944112152) (lf 5435957261) (lf 5435957261)) (node (lf 15637880997) (lf 1026904284635545624) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249747592) (lf 109955995140154) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419363537) (lf 8191291194421656813580) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 100615985504407) (lf 819754091852234763) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 85766202408988) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1117002666804428872) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 8781541974282720559126) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 136348770959418) (lf 103914386186389) (lf 103914386186389)) (node (lf 135802102669463) (lf 1116987273641410604) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054863) (lf 8191020976244990836744) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 828755800930730020) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 7305703377987562766374) (lf 548899)) (node (lf 6375596055) (lf 136348770959424) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 1116987273641639980) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 7231844327605877866504) (lf 6510223393) (lf 6510223393))) (node (node (lf 614411) (lf 3457393) (lf 127556637884486) (lf 614411)) (node (lf 11611185315) (lf 702645109048705048) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 9150666023434607001652) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 8191048000041778364428) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812111379) (lf 85765799510023) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 1008889885857857560) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1080983764853276730) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 855785094202769428) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 1035926877187244043) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421747) (lf 8412616103305648078876) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 1026943867054456918) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8191246172719034187814) (lf 1597603)) (node (lf 53330676293663) (lf 119855827861590) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 8264961099116549947444) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 1044926382142177288) (lf 15369789635) (lf 15369789635))) (node (node (lf 11611119757) (lf 3416479) (lf 8191291221909447508030) (lf 11611119757)) (node (lf 56628540137507) (lf 8486276976612030644248) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177416278150) (lf 1080963973643763766) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973761226) (lf 828755799320117260) (lf 15973761226) (lf 15973761226))) (node (node (lf 29138736029715) (lf 819749693805658123) (lf 29138736029715) (lf 29138736029715)) (node (lf 103915728511117) (lf 8855473066865280729112) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1035937872303685696) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 828750302432985110) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 100061329932299) (lf 50031738740763) (lf 50031738740763)) (node (lf 169328347856916) (lf 8855464061865049227292) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7305658338692754096160) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 1044939578563608618) (lf 10000375941)) (node (lf 123705863938201) (lf 1035947767908483083) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028256) (lf 981883680853590068) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909249589412) (lf 1071957875511640072) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695883) (lf 774702708119928856) (lf 8781650092559614853200) (lf 1695883)) (node (lf 11208532105) (lf 7379517368183718068248) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 8412697182392592056374) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 127555697999884) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 1008900883591462956) (lf 12147925125) (lf 12147925125)) (node (lf 7449468967) (lf 810733700605444124) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 1080987063388209216) (lf 16174948559) (lf 16174948559)) (node (lf 210014640652382) (lf 891813891356016662) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214830107) (lf 5771837451) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 7231754255613330292744) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 7674701306558673305632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 1044943977012838448) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 1035953265466703883) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1035926877187522612) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1044949471886704648) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1008889885857349643) (lf 3288604689) (lf 3288604689)) (node (lf 15637815433) (lf 900803493190172696) (lf 15637815433) (lf 15637815433)) (node (lf 12175256455500754599946) (lf 125351036977210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789224625) (lf 1071984264059142156) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819742003801809030) (lf 98960341893131) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35737416605713) (lf 1008892084880883740) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794259) (lf 8855419050058031251528) (lf 1794259) (lf 1794259)) (node (lf 3482023) (lf 7453205266386399789082) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638221) (lf 5771886603) (lf 103914654638221) (lf 103914654638221)) (node (lf 135801968320663) (lf 1008900880973955116) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195679) (lf 6051207670890045292552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 828759099465662500) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 909828290939273254) (lf 1204357)) (node (lf 12819112095) (lf 981894678989979720) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629402) (lf 8855419034664868462636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345375905) (lf 1044923083607244808) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1663115) (lf 3391859) (lf 127557308973136) (lf 1663115)) (node (lf 125905692565667) (lf 8264843990133075312664) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 981884780365168694) (lf 15369543813) (lf 15369543813)) (node (lf 136904835899593) (lf 7305631306099873546252) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570256915) (lf 85770967367708) (lf 5570256915) (lf 5570256915)) (node (lf 26941055082509) (lf 1116976278525362200) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1080987063388209210) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 7453340371076686266388) (lf 991351) (lf 991351))) (node (node (lf 101715094446217) (lf 1116991672695062580) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959873587) (lf 981870486714236956) (lf 3959873587) (lf 3959873587)) (node (lf 8120967255) (lf 1035953265466703958) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 999900282681540634) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 828759099868315690) (lf 2483101701)) (node (lf 35736342700049) (lf 125353386082390) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638576148527) (lf 9150404814656219037748) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 7231916385199915925512) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 3441023) (lf 7674737355146901635140) (lf 647185)) (node (lf 10847144912193109417990) (lf 810731499703140376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899528773) (lf 8265042165009354391606) (lf 4899528773) (lf 4899528773)) (node (lf 130857051963562) (lf 8191120057635816423436) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10182836931262867980292) (lf 94567060209708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846773498580123788) (lf 6715389547731715719196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 123151745466432) (lf 16040845519) (lf 16040845519)) (node (lf 141303956300009) (lf 8191075027137100775446) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 87421711769747) (lf 1026920779659116598) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740181) (lf 6715425585324827770924) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586587) (lf 9150612004428334268512) (lf 6107586587) (lf 6107586587)) (node (lf 3440925) (lf 8191120068630932701216) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 891813893100847152) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 1117012563684425818) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5033730115) (lf 1080962874132135988) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 8191210127429340741640) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 83566776221707) (lf 1433759) (lf 1433759)) (node (lf 15637815463) (lf 8486322012608304431128) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035269) (lf 8486511180285328752694) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080995317645164718) (lf 8191210129628363997196) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 47832447000599) (lf 1026915282369413164) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 8855247889082935050268) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 1080990361923141696) (lf 16175079633) (lf 16175079633)) (node (lf 17249018097) (lf 7305766419586253045782) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830101) (lf 123154362794042) (lf 2214830101) (lf 2214830101)) (node (lf 11437512784544503578662) (lf 94562295431212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 191321466421276) (lf 6051198663690790535176) (lf 191321466421276) (lf 191321466421276)) (node (lf 3162411) (lf 1044943975939096608) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143287027277830) (lf 3424613) (lf 909831590682116158) (lf 9740205143287027277830)) (node (lf 12013887651) (lf 1080989264223535204) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 8412697181293080428596) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076843046387410583718) (lf 7305577262904345001996) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715085) (lf 1026904284635267083) (lf 10805715085) (lf 10805715085)) (node (lf 1044931881714614408) (lf 1026904284635594776) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 981894675969933370) (lf 1663171) (lf 1663171)) (node (lf 1085498367650955440) (lf 7305586274501646270484) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13745439023113) (lf 900818890849321012) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215908654132681342992) (lf 1116978477548388380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8855446071655795523656) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 123154362794048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076626847213796245654) (lf 1116987273641459756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 7231799291609604079624) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 891813892295540772) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 1044939578160955428) (lf 548869)) (node (lf 2214846487) (lf 126450682822663) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297269) (lf 8855337969871575646252) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338129) (lf 1044917586049024008) (lf 6510338129) (lf 6510338129))) (node (node (lf 13490069641) (lf 3424615) (lf 891820490707484740) (lf 13490069641)) (node (lf 55528894275619) (lf 1117019160485757030) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 8486511179185817124916) (lf 15369543875) (lf 15369543875)) (node (lf 128108608659657) (lf 5903651734897633214476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14026940553) (lf 1116976278524854279) (lf 14026940553) (lf 14026940553)) (node (lf 32438747504683) (lf 8043681219631762702360) (lf 32438747504683) (lf 32438747504683)) (node (lf 13624713357) (lf 1117002666804314170) (lf 13624713357) (lf 13624713357)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 981883684142137396) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686383) (lf 1026906483658850332) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 8855473093253559795784) (lf 14094467220) (lf 14094467220)) (node (lf 3178765) (lf 7453250302382673575962) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3522881) (lf 7305766428382346068006) (lf 1335431)) (node (lf 12819095703) (lf 1026930675532202056) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 9150620983040286703660) (lf 12685058205) (lf 12685058205)) (node (lf 140752589553824) (lf 1044925282630533128) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 9731940485) (lf 3408249) (lf 7305793463174249873470) (lf 9731940485)) (node (lf 15369412773) (lf 774702702684110872) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 1116992771199549494) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145161) (lf 1044925282898968588) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403111059) (lf 1035913683047514123) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511147) (lf 9150566928849641881624) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 1080990361923141690) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 1044943975133790228) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 100064618348598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148170899) (lf 8412697168098940895260) (lf 12148170899) (lf 12148170899)) (node (lf 8120967241) (lf 1117024657037197398) (lf 8120967241) (lf 8120967241)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 936849888971980842) (lf 2483200005)) (node (lf 87046201075363972919820304) (lf 131950455947350) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819284142) (lf 1008905279020417076) (lf 12819284142) (lf 12819284142)) (node (lf 195719848542244) (lf 855785093397463048) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187979) (lf 109960223064075) (lf 8781560015069509140550) (lf 1187979)) (node (lf 12282355879) (lf 8264952076524132401176) (lf 12282355879) (lf 12282355879)) (node (lf 5436416069) (lf 981884780365398070) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 8191147079233580695564) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516339658901) (lf 900814488306286603) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 8264916049926136627228) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 1008926169741606976) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153058410315186360) (lf 7305658333195195957270) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043492070650799079562) (lf 1116992772206690358) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 5460866824533992112136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3539291) (lf 7305766433879904206896) (lf 319495)) (node (lf 1335331) (lf 1080987063388209159) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8412616116499787612212) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 1044942874816839688) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1140957193) (lf 900803497418096664) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 83568655548440) (lf 11879620745) (lf 11879620745)) (node (lf 936859236700815496) (lf 8855473083357955145782) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317723467824) (lf 1044943974596919308) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517546408279848181766) (lf 1116987274648551468) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353681) (lf 1026930672914841672) (lf 132506252353681) (lf 132506252353681)) (node (lf 3187075) (lf 7674737329858134196246) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 131948912001035) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091735) (lf 1026915279751823404) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338127) (lf 7231790284410349322248) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 7305676356389798494246) (lf 548875)) (node (lf 4228112411) (lf 131948912050187) (lf 4228112411) (lf 4228112411)) (node (lf 12416622745) (lf 1026915279752052780) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1044919785072312328) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3375473) (lf 909835988728627270) (lf 106507)) (node (lf 10773132750418740527108) (lf 6641530511643681980440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 9150611980239078457396) (lf 13490495621) (lf 13490495621)) (node (lf 16175145191) (lf 7305604284502109274124) (lf 16175145191) (lf 16175145191))) (node (node (lf 7674638256168252833928) (lf 810733698323546123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611234467) (lf 8855337958876459368472) (lf 11611234467) (lf 11611234467)) (node (lf 13960298636) (lf 136347495612474) (lf 13960298636) (lf 13960298636)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 1008905281906409524) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 900805693153017884) (lf 16174686353) (lf 16174686353)) (node (lf 6376054855) (lf 1035947767908483158) (lf 6376054855) (lf 6376054855)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7674728331454972461094) (lf 1597579)) (node (lf 1318945) (lf 1080973871060746312) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 7379517383576880857140) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806307) (lf 7305658325498614562824) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3539321) (lf 1044943977952362558) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 8043555118842196099096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927851487757353094) (lf 1008906378532094006) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878251) (lf 7453232280287582666764) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161240211) (lf 810742499986800684) (lf 14161240211) (lf 14161240211)) (node (lf 103915460059277) (lf 9150593950447406153752) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966989007) (lf 981894675969933376) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437673631771) (lf 900819990092513334) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 8486511165991677591580) (lf 1482805) (lf 1482805)) (node (lf 1549291054145536024) (lf 9150593986731289870426) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3293463) (lf 7305649331493499338784) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 7453340383171314171946) (lf 10000343173)) (node (lf 123705863954589) (lf 1008926172358901850) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015575691422) (lf 1116991671687921716) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108474179749) (lf 936849886690279432) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695889) (lf 702645114081869848) (lf 8781650087062056714310) (lf 1695889)) (node (lf 127005875364007) (lf 9150395792063801491480) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101424440460528091144) (lf 1080963973643943990) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13503521126143398363182) (lf 909828289194442764) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 981879282806915083) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228243499) (lf 810733698726395932) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1117012562409111616) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105533) (lf 7305703369191469744150) (lf 2105533) (lf 2105533))) (node (node (lf 1286173) (lf 109960223064122) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 819749694074175532) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122060489244874) (lf 6272523563778688778248) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309861) (lf 127555698163744) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3244383) (lf 7453376415266868084784) (lf 1368199)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 981883680853770292) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1044943974328483848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 981868287690473483) (lf 2214731785) (lf 2214731785)) (node (lf 15637717129) (lf 1035911484024504344) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 5771886650) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 141303419363505) (lf 8781587004781436207116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6715326495144419672198) (lf 98959939239943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622125) (lf 900805692213379100) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151171) (lf 8265123239698251857992) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 1071984264730230806) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 109960223064128) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015642841239) (lf 900814488306450476) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054815) (lf 1044916486537379848) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 7010528450110397169700) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 855785095410728998) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 109956934729735) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424628740248) (lf 8265123224305089069100) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 141302345490641) (lf 7305631303900850290696) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155211) (lf 3482023) (lf 1071965575314260038) (lf 1155211)) (node (lf 12148056227) (lf 7379400274593406222360) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 100059853570102) (lf 1876165) (lf 1876165)) (node (lf 136905372803301) (lf 1044919785340747788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570207763) (lf 85765799510027) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 1026904284635775000) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 1080962874132037643) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959857203) (lf 8486403079600620503068) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1035951066443415638) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 891813891624452122) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 1044943976341749798) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 119852807929867) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592311) (lf 8412535051706494795828) (lf 4362592311) (lf 4362592311)) (node (lf 15369789603) (lf 7305676339897124077576) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 1044949475510583358) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 8855211858086892765208) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 1116992771199598646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761194) (lf 7010528436916257636364) (lf 15973761194) (lf 15973761194))) (node (node (lf 29139004465171) (lf 94561892663303) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915460010125) (lf 9150620972045170425880) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1080973869248479296) (lf 16040714443) (lf 16040714443)) (node (lf 136356019617974) (lf 7010483406417541988374) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 50031738707987) (lf 981884783385329718) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387137825643986964) (lf 9150611967044938924060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087635) (lf 9150621008329054142554) (lf 6376087635) (lf 6376087635)) (node (lf 3244315) (lf 7674593220167616217120) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 1044943976610185258) (lf 13221601413)) (node (lf 123705863938193) (lf 1080983764853276683) (lf 123705863938193) (lf 123705863938193)) (node (lf 1441187619047604256) (lf 1008905279020466228) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 127558718357668) (lf 7231979435594699227144) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1302663) (lf 810731505138958360) (lf 1071984269562069086) (lf 1302663)) (node (lf 15637733541) (lf 819738700836945944) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035271) (lf 8486484158687564480566) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507192058031) (lf 7305766414088694906892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6641530511650192507012) (lf 1008900880973791243) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 8043591149838238384156) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 1117015860944044096) (lf 15101206729) (lf 15101206729)) (node (lf 210014640652350) (lf 936849887629803542) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15944730714125) (lf 119852807700491) (lf 15944730714125) (lf 15944730714125)) (node (lf 30239992635415) (lf 8486322023603420708908) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 7305541231908302716936) (lf 794715) (lf 794715)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 1044957171152568368) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 1080989262411497479) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 1080962874132316212) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394310) (lf 1044957168468213768) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 1008889888743620632) (lf 5436088337) (lf 5436088337)) (node (lf 15637880969) (lf 83568655597592) (lf 15637880969) (lf 15637880969)) (node (lf 14698537163) (lf 126450682822714) (lf 14698537163) (lf 14698537163)) (node (lf 141303419117745) (lf 5903633724897170210836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 819742003734659206) (lf 98965375156276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62126769446957) (lf 1026906483658801180) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 9150566955237920948296) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 7674566195271317061658) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 9328836672) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010591510958326464662) (lf 1026915279751872556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373646) (lf 6493929528659879837704) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244337) (lf 7010555471708161441828) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 936849888703545382) (lf 1335429)) (node (lf 14966595743) (lf 1008916274136809479) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814563866) (lf 9150566939844758159404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140752589668560) (lf 6272631650169745866760) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1155085) (lf 3424627) (lf 1071971072872398928) (lf 1155085)) (node (lf 12148121765) (lf 8412417942723020161048) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1008906378532044854) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8781370831999322030092) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 85767678558219) (lf 10134659219) (lf 10134659219)) (node (lf 1351106279510458404) (lf 8265123213309972791320) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 1044939577087213588) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349897) (lf 1116991671687872523) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840803) (lf 1008892084881113116) (lf 3959840803) (lf 3959840803)) (node (lf 6510272537) (lf 1080989262411497558) (lf 6510272537) (lf 6510272537)) (node (lf 3178773) (lf 7453340374375221149722) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 53330676293657) (lf 125353654517846) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341815) (lf 98960341942324) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 7305703361494888349704) (lf 1859779) (lf 1859779))) (node (node (lf 253963) (lf 3473791) (lf 1044943978355015748) (lf 253963)) (node (lf 88859811120685952352403462) (lf 810731500105793560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8412616117599299239990) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1044928581433901068) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 94562295316491) (lf 10268876947) (lf 10268876947)) (node (lf 846771849111306380) (lf 774704901707366428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 125351037157440) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 1044923084546768918) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 120407194837147) (lf 1026920777309929483) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995733) (lf 810742494819418156) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107521051) (lf 9150666047623862812768) (lf 6107521051) (lf 6107521051)) (node (lf 3490077) (lf 7305703374689027883040) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 909828291610361904) (lf 7231862348606289805445)) (node (lf 1008894837821505688) (lf 1026943869403299936) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5570601027) (lf 1116991671687970868) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 1044939576281907208) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695903) (lf 83572212318232) (lf 1695903) (lf 1695903)) (node (lf 12416508041) (lf 8855256894083166552088) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 8855446061760190873654) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 1044939576550342668) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 1035922479140667403) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 9150395794262824747036) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 1117019159478976576) (lf 15101206673) (lf 15101206673)) (node (lf 17249018081) (lf 8191210135125922136086) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830093) (lf 123151745237003) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503578646) (lf 900814488306401324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 1044949473497317408) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9731907717) (lf 3457381) (lf 936853188446388286) (lf 9731907717)) (node (lf 15235113123) (lf 1117018060974129252) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 8486484157588052852788) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 7010438364923710062604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456909) (lf 1035911486239457304) (lf 11879456909) (lf 11879456909)) (node (lf 1044936279761125512) (lf 1035911484024553496) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1794251) (lf 1008916274136809530) (lf 1794251) (lf 1794251)) (node (lf 1153054011731607728) (lf 1044917586854330388) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1677910037) (lf 98965106901044) (lf 1677910037) (lf 1677910037)) (node (lf 11216124826914795126800) (lf 900805692213428252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14161584277) (lf 9150593976835685220424) (lf 14161584277) (lf 14161584277)) (node (lf 3227913) (lf 7305658335394219212826) (lf 3227913) (lf 3227913))) (node (node (lf 846763051944411276) (lf 123151745286155) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 900814489246040108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 7305586267904576503816) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 936849888569327652) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p36331 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f602990fca4af0c7407591948577019c15d4799a246161a062c79901894876033921ca4ab0434929c52f01c546ee8dd80a4a4a32d8421b8b6ca49f0e1c07147a591161e92914c45104851e4e06292290f2549368d6877a8ee3018c04a8771245d492e44c8829104e1162924c40907f1491e32f889d1109491604b809d0a1d0af615e80c4a3330d348cc52439072211e4598846a483180c2a451c1818a47040b143f187e2113a91fc84b0a9148f6037835b01c548ee2648548a4731b842a552378a5e180291ac3d90f5d48ce01c80a4a4631dfc3f0522f8a2e018c23084c309551e763ce80c4a45b03143c988b10ef601e2915c0630302058a90cc60f243148a6458884b0a95489e3bf884ea44b1e4c0625223a3360aea41bc837116220ac23e489d916a227438551cd80c64732910c0ef00fb018c03e51cd807a01d28dfc18101de0d1c3d7438188a20e028d3c60f0a9d1ebe03187af10e61f6415c8011000a469a3d7c0630f061ebc8e642bda37e0af290fc4311939206e445881aa43b0464106809308320f640dc92130f561eda8d5c017018a46ac3b4482f914620ba90dc2710679210640e8840a37746ec06247958f2a0312883c0c5220e152290cc0c50a9e441e8838792a42f0d7c37c52158efe1e2a909c11902c148461ae844aa41f10c4229520d9176204645a8810a417222c3f1520984460d9c22547e58fca21cc3c752079152208a3b7c76f10a51db6439876ca2bf22ec430c8b510c1203e8af880e915322ac454479b8f360312902c17b076944ae1cb83b48fbb1f74895837ca407114c3bcc779101d480629785350a1d47fe2ae86fea3fb1c9c2f28758a3f70e5c1d951f98446113a8fbc39d087e10728c7c0fd231d22de45c88b722f547d61cb841d23e7203c45c88a50e7547c629880e2907f03ec41f51e9872e47a28f7c0670f321f5c06286cb057d1f7e18480c523561f7a8f6c8b10fb91f5645187d4a3d71f143bfc8a30efd477603391dca3d30ecc8a8841ca3cf22e440751e5811e0c7405251e381be113a8f0c3b323bf45dc39d47f58fbe1fd41bf5123809e448a8eec03b00e945e68bc873a8f1322cc3c45193a3260dfa8edc6a50df547668778878a33f1c2c8cf8878a3af11d42c051cf8126019c13691cf06121f4c45987dea37f46fc3ea51bb8f2622c43c3483f812e013405b47d1809a013c0ff477190821dbe06287710f391d9e3e887d90ece1dbc3bd883f23751e5e3cb80c4a37746ec03c51d5818a12ac3cb883b914620ea8e9c7d910e620fa8e8c5350c01473e13682baa39b01d40018160a39702841be91c98f121fd645987f4a38f02748e2c52b01c5470e8e080c4a37b46f406247ab91461eaa8e0c7ab237f228c3cb51bd8f3219b40b047f98ede1fe28ddc007095546e62438650a31f025c0f8918e8f4f22c43d351b780ca00f40778181236b01d48c8c0c523221dea8d9c88b0f71468e8d187d0a36308340b051af91621f423dac8b30f6946b64588836a35722cc3ca51a98f8209120e4c09903911eb63d6888b0fad469e0b08075234b1e9c8d1c8b10ef5468645987a0a33f22e444d519d8ede1f628cdc7d9018a1dbc3cd41cd813207328ccc26d0571073609381cca32f1a84328519586fa464e06287f3232322c43c9518f80aa02da8c6c0cb019a113a8c5c40b0e8d225645f86e50eeb1dd444a5189892e19428c3c0990399461629c8600a1e31c7487851838a72187a8c0c71d0e7511262ab86f8888f112406e8446901b037c22547778eee20328a8d151101d09e613c827b0e3145fe3488744a2fb02ac289517b8e3a1d628a4d149101d45e61da9177914e1ff645a87fca2eb15d48b6477391521dcc4118452a2e7109c3a8517187460f328b7c5750b0545661159159089545b62458580a2d704cc1da51698266160a8a3c75d228d459e354874aa2cb447401b47798ef2207a8b1c7290eb1458611f8454a2bf1de440f8454a2bb11541ef915b903e201e45c8806a2b303842ff51578d461be28aac1490b051ffe3ff84550ee6208a8a9c8b722a322e43fd514f872a0ed28a6c08909d9452e0ae83de913f227c3855149917222928a3c68b0e8945163518744a2871dcc40583de90b322e442c51418f7a44fe45587fea27b0d8c189513b8ebe1d1289cc47d002e20ac4588764a26f13fc28551358eaa1b8c899c8b71172223a898c729086e0f72897c27106560c4a896c75f0e9944ae45887f2a253032c06785fca24f14e411485f8a24b130473744af80e212ba891c06b020606640455121907a19b644587ac8ccf12c4333866d0e31447e06a80db006d447613982750e31446e0388533095d446603887450e6212da88bc53d01c5445610f85f8a2271cc43a551118a2e1532887c1030436065412e42658192035c130425f84ca032c12f510d8c32442e2978568a21304241c851079162212a882c35f0db9440e30e87508bf7185c3a845f78bf6037c2fb5101843e186487fc52f0bf943f6035810709be022a87dc52d09b212ba87cc4290ea143de13b8312a1eb1cec32390f3914e21ee45a887aa1e31cec3ab88a521df22e445b50ed8e1e43ae3af90e9881a1d22873c12f038d43962bb8579006d438e1bb86e6a1c30e74217841aa1bf09dc1b082d0a1bb43742ce85a11a61437669685a71a79436e6a28d570b3634e286cc377063d) (ReplayFast.packedGroup 6 0x249c0a98995267227929a0c5a514854ce699c933f90264cf689f912aa67718cc35a53398122024c20f843114154cde27f85cea66b1d3c37c5333811213ba998c36308954cbe416884ca65b11d4322532b82a2161a994c6370c6a00da993c5750b9d4c460488093084a4c42992d20708a94c8e12b824f01c54c86084825aa63f054c1e85313a626282c21789e4a63b0ddc190531b8122023c04985d9124e1d442138429141626544af89e5072e0ddc210832126331fb440a5317892e160298ac6330ca54c4e0488093083e2792988c9e5132a4c3e1cb8420a3f30d8c8fc530d812a148c422530b812e03f40714f339e6608349854f339e663cbc10a8fa09e67084c10782171e6547b608591eca61708441078f5ea61312ac9268078a4a7087c0859252a60f076c05053058c721ad2981c03f097e12ac980d24d00ed4bfe26284cb20d94bf6110812703894bee2e490e6a55702849558244a5f304b40e252f7a25a098297ac21307b20582979c121043207940e252f188c64a7a977c1c5039204bc2e752ed8f120292975c31704d61fd2974c21d04c54b9e11585fea4df02d40fe46738c8249ba337c66f0ce61c62972c5b50c014b8e2ba85d4a5c311bc2368718a5bf109c1e5521387b2484c3d682b8a3330f6408991990f5a058296ec40908894b6e29684b0a5b3087422552d78916022a8d1c269239a468c15c52d587460f2a969c539096d4b4626984b0a59f146c42252cd80da089c07152cb8c32098a964c3ff00ed4b1e0e980a28ddf0d7c1c886ef0ea14b168ad8452a58718cc32852c18f0e028a92cc06d24b11bde37b8750a57f18ac32452bd81ce00e403a51ed8c32098220cc419069e1ecc8f692bd00220c2a95ec419041e06e2892c22b222d0a461358309224a0a4295dc6dd257318e435d52b78c2a152295ac45b09514ace36980e2a563047c0bb5273844e01b493952af8cb212c2956c0a325571e243e152a98a7a499288bc36b222d4a9e31986baa54b18e433e52a3a44e1522950c4cd0c2a01f48f5d1eb04894a7e29c84ae8fcb03d40ed80410fc94a761ff8074a5370e5c20d47e586321f9294cc1d702754a5e29684aea52b0ecc3fe882108a54a4e30a8244a5231bcc3a8528f8baa1802946c0cd0196112a945c77b24cd4a2619b87508f3f058c3d3879ea50f43f42c451a9908a46a2942c031055d4a0e1229281a3de1f1293fc463096d49f61ea8444a4f71dfc03c52798a7649de23184b0a37f03c426691bea4eb193c180522381e20d1418b9222a4cb0dac36e525d8a5a12da92bc55724c905be08f816ea47704948b652338ab21c023fac3450fea0c22918c36b089548ae3bf807ca44b1dfc03a522384d600f4184923100e947d601d87a100e91f9605087e5061147be3d1813a8fbb024c18b826b0fb9474e413845488d311a42338718a39f084442251cb80ea46948d851bf8dc214742a551bb87ba46de40387faa34f1d743a651258f9a1f8286dc0eb00860c7486d43ff8efa1e2405143f787ee1c441ff50dda3a612aa3eec3450fb9436e04791ca9173023c92b48b5811e46ea459c06724450af603382bc91631c8c8fa48ab86aa47ba333c0710ccd1dc628f87708ecf01a43b348a3840e46da450c0f32475227e28d91a687030d241c0489ba1ba436a44bc20724b92236103922a9117081c8df4889811e48ca443c34d239d220e266912480f3018c03c407580c601d203dc06300f501de0318076837302440dc42b980ce0ae2052c08f01490c260498308837702440dd44ab80d212aa050c08f014113ce04a84f2895301a425444ad80d212b215fc067057d05a6032816882c701940b1416580ca05920b3c06502cd058603281608147023c051430b81260c2a27ac09509e921fe455889e90fb22ac443480b9156202a43bc8ab10f91fa645a87e88ae7228c2b940179146005a3e6c8a30f991e8e45187a28ed722c43b54845916248923b2c8b10ec920a64588844904f20a4413481990522062402c82910091fc641487f090cb21dc432484390ee210a3dfc8770f7d21d644b888890e7225c43f48579172215a438c8b91105207640e887490bf207442f4853903a214a41ac81d106921ae439888c8f9f21cc3e74869911621c242ec88b10b91f1e44587c68ed322cc3b4482d916620b2385c8a10e15215e44d870a8bbb21a42ee485590d617722b9c8570ae51dae42a8572802f1dac00b47698ed2005a3b2c765002d46660339198a363046403291b0a27b026c89e51458eba4512897c09b225d43ee03890faa21b042c88642d180de0b42189c09b062543de04d90f6896301c4258416f80da05ba0bac06d02e905de0368176811701ac04540b7812e02da0b9c06d02e505c60368170a1cf026487341c78132071a0e2c0990389072e04c81ca896701c425944b580e212d28a3c731228d446e235911aa1bf01bc86f527386d647c23eec7dd0611477607a8115030e074401d91dca4e30634122526f8c7e00da936c0f123bb47743d0c77d11661e8409d526b864649a640087ed912e1fb2933c0f123b949963b08700a4c70d2407a845106f9484e107806707b2484a25bc071096d482e10f86008f73482c3dc52618bca302a92fc5590a151ece45887b28fb3023c075831d008602823b6c0170eda1f6292ec11302f6058292dc099044a495292cc21b01c5)) (q (ReplayFast.packedGroup 6 0x38cc03680711ed2131406b80c904c63cf4a04807100d61aa4814c48b09d53d2670d85931c660614a118f49081601c406b806f206a036446c83d9089a42b27a4c415284538ce038806d00d638142c98e6c9c37508c06c80d7147238cc7a489f31c3623b4206844d283626ca70dc0d7019201ac0bc823f04c6386a7a4c06d1472508c06c80d713e63d2481488ed081a11344d984371ebd40a606b80c900da05e411f82631e793d26a118415030a23b2719c06d01b2035c037806b1c663d240c288ed081a27cc22689b3086e40a2a11c06b28423944a109422a84f1c94a12c6c12269508e036807121263d64262859314321aa4850542181b6035c2ff42bf830637e20b4c2bf0f5a05a2a0fc1811f99507606b80c904c5506e036806b1c0a0f6472e50d7a076433432e90d6a147424c32e90a2a83315a484d541781b2035c037806d282b112c1fb5413886e458ca08c453281f209c4614a0b8852282aa06c7fd0769502e1b682fca8132884473823f13dd501e038806d00d63d5472581811f8d5016037806d07460ff2a01c6310cf950063c0883d098612a40038076a7ff1ac43598676a7fb0d1c45947678ece0aea8aec20d041e45728add15b08a94fee389871705014fe622d84bd09514fde1aa82baa4f7152493d884ea7eb013407d808a80530084014802f006a4fce8728584a7e314ec25853ef8db218e433b43f186ce0fc29f6c0170fc20c229f5c5c9230d4fa606480c708ca016c01b53e7831e05c224ec49d00b219529f2c1ed26854f8e3b0855d0c4d4f8603681710056038a9efc8a727bb21ec322525d89d6497427753db8e66102c3a44a438e0e0eda202c40514854f669ec88730c8e1c0c383873b22ee0eda9ecc801115a0edc9ebc7050e754f562ba86190ba24bcc8b753d3843a4cf24afc633254e257c35a53d189fe1442343c6310d0d4d969b283b4a79f13e428753cd874e05141e853cb8286080224ac429016a0cf2241c483092a00da9e4c43708a94ae604e809b25714f1e8468e55097e425a9e2c87711254da69b48880a7870a7c1e953c1892213aa9dfc09d01361c3435d46878d0e194275ac31d1d694ef604e80990ba54eee23091aaa77343bc3ab53b78d7e1d5a9dac6d10df54ece32393b190e620029d7c39502720ed29d6c097013207fa9d5c43f21e13b0e18d83171d853fde45387fd23f53a8e75183191fed4ea604e80970aba143a9d3c72f22954b8e04e809925c5199633287189e0b06cc7ca4e9b884a3a6a780c53f09d926ae21f843113553a6e14f833e9cf73c0473d8f0503ae3a6a9d2c8111011450e8a188bc9e033c047b853a38ad2143a9d0d2bb0d714c4601c931100ed4e7e2ab8626a73b025c04c81fca73721fc45e539981a200ac0bb4f019e02076c7464e7b83a2074c73d49d98bc627629cbc27d04fe1c629cac06704d21d92968c46325a14e4e08c91c0a72302542908844a71f0d4c10b8796a71b088c0e2538b8e4a1d5a9c4c109270f087407153858212087c07153838a7612d29c0c27106254dfe7e3905d20f64df610e89e4a6f7014404548b7916e22929bcc64b21e743cc39d53778dca4dd63ba88aca6034c0425453738b8613d29b8c78d014506e61068119037147be8f7878aa6df4854050536d81ce00e48f681cf01454d8e024813aa67b026c1b180e28f43132c3d08076a67304b48c3531b8e2e160a989c07526231df43c48888a38301948e051c980ba00da8e1c63b0e6a1c62544c45d08b641ba542c34504d60c5c1844a75a3920dfa532c221024e05da52ac5390969230629988c082cf081c8e1816694870e8c21383cc945744fc4114a0b816a08024f2c35d089d270e315864690cf1984431c87110f1104e20981470799171614f83ca86434ce454483210b8a1a8c542886314ca1d7c4f2931b14a917164318a6526722a243af89e514aa024404a874514861ccc2b685e91386171443388192625218e43189e5a2ea0c824cac5750b01257e1b2912e920314f436e48c188d612c2190d33915120c843af890090c7175c52a43218ea20c844318a75124e4ce4544869f0e89218e19088c102664ce454485810e1e4d8c3a4886310ce0f1489f8819132a0ee4988828912bd249e387858086432304099933915120c844af89010ebe1d4498884251026279499e8994920329944608a2b0bb6249c0a485a912011fbe05a834086430c8446047bf8eba1d42190c47502664ce4544849714ea4db44ca8153029a249c48083210ebe176c53243218f7e4ce4544808f01260c84208874d14161a941bb8a848f7f024404787ef0f7e078c11b8a0aa6db023c049828906461fac89f8877076e1c1c32448c1918228aa9b5c7450e1a194a9b4c805076543b61178622918345bc52a858326c6290c43285e911821c9c99c8a890b36168c532890121da270c50584370eb14ce699c8a2b0b42290a99cd33926cf122c2c453658e0e19129b1c091012a15ac2ba8a5514864d862f485c4a6bf11d489b535d8aea161a9adc431083d4d6634c8650a6af1ba435a5355892e161a9a9c7610ea14d463b085630c4d4d3e1ca843707bd4d3624b8588a69712342c4534987460f3a9a2c4ff0ba94d0612a8620a6734d0499c8a550aea13fc9a25347892e19529a2c9270bb6299499c8a550b9e17542fa9343824207129a0c1492682240299cc1330bb2) (q (ReplayFast.packedGroup 6 0x1c4036806b1c9637e42cb8e530dea15a431181f3123a4f5497989d3146a06cc7044e1f82ce12e406d80c900e201b40358e1f1baa39047258df90dee15a48818dcc9c83375425c80db019201c4036806b28a21bd42b484c51eaa16440c288ed220606a26eac0711baa38ce26284cd2121387e70f86169c4b01ac26284c11ce9387e3a884b901b6036406486f705e615a417283910ebe187418a8e1f098a388e0b3806d00d6163c5258e1d1c0e4604a3288a7081e10243fe897f229e26ca70fc07100d639bc0388ded0a1201c40368fdd20163dac77380ef030200f48e69215014937b626590be8c2f0db4038806b05e6220c30b8e231cd5185e2628e7482cf059c2628616918b0a241dc888ba762192a30bcded28d2059c30b80711116133470f9090911751a46f68167118a186430b80db01b201c4036806b111606a4a03855d120623b42d089090e921cc436e88ff0d82425a445c16728d237b446286190c2e01c47128fdd111638cca1a90ae9c6701b40388f6b040e0604077806f28aa40da445c06d00e23dac103818101de01bc81b80d90192009400c83d5111641d42048e330ea20f140ab8429072138ce038806d1ed601bc81b86f121a20d543d74e2582ce132ca348ded118a18640388e251fb638cc17992fe9c6701c40368f6300de40b444583d507b250d48534e25a8d237b40b388c50c2e140c3a88e431bd924be078807100de3fa4756803d063a4c4a462c61700e251bc849461780e22314262892f1c46185c83982f32199388e0388f2105e6133483848c5898a01c4037892f118a40d430b9008925f424c2668617212123161a3892f01e2061426688c5042648d2462c75f01b2035c03888c5089a22dc2048908925f01c40368f69099a185c7b348c5a156185c8564167a8d237b4038806d00d638cc4978dd502ce40247358dff1cde0bb471282691c3e1d843af861b05e6385c71f818301ee388c7208451118a15045064e4180d601c406c80d71c6f4b7472c48c5868e081c03083d908a20ae4462919a82cf37540358e3301b2035c037806d098238c47018e750b26387c3af861b05e6386472081831c46059c50884510812113472d416781ea018438e9181114a43bc3aa87590a4e114446281669c4723844848451116f22dc8c04e1f8c4e1d44705c19b004a00641e281f302ad3756038806b1b9f392c2608e4e925f37b4a348e3300e201b40358619125e392c6fc8dcd9c2206a4a324967863a464a49ecdcf1cdd24ce1a38269063a22d405284a50f161f5415d492fa8b637b4a348e331cca373430c861700e201b403589331bfe385c7128e610306012c3a8806b00e239bc1798e3f01ea01bc717834700da37fc1038e2504d20f1449e892f039e07dc6eb8967255524be03580711cde0bcc71f80c9004a00640ab80b71bae0c74497493d878a01bc038806b1c5e01b46ff80d901ae009400c842927ca055c70684092426111472c49338c32036406b806f00da01ac0128019097a38b46fe8e151c46399c134818305e638f41a385fb078a24cc21493e502ae382c2049213088a395a499c0c900d60064499831d289a3752499c06b11a21024a1a893d126610dc72b4dcd85da0f1c30c8019004e17ec6e6842925860aba6e6c2ed078e036406b806b004a006401381570b0205e4204871325f61944157832b066e11146e68dcf897a399a6e6c07100de01b40358dff1c5e385c6eb8e0d1c6e39640e9921c92cf03640358027062a0c4c70f8dcd062e373a497c92f082a10244b38933251f1c8c8ef914e9ccb37b4a348e330a06390c2fd4e1f86320c7470f4e4381ae4f9406d857f251d38ce038806b1ca239b471984c1097a39cc73b8e6505da51bc3a7876105e627cc5238e430a120ddc1a08948a8df035c06486230336096ca36c1f30ea151ae7e584c31f8d51861e28750a8371ff48a7500980e201bca0d90329e4b13348044f21899a432a6f6cded00e201ac6f48f211e4713347914f2180d601c46f68de91e4a01b477e94690c32068c0c284cb1e4245bca1b850900e23c0c78381f928c239f2a34d45b1c3629bc2d08a389bdb13146f6546381b6035c8b78600a8c3074c4664ded80d637b425c94611e9201ac0368dd928c651946ed546790ae2292a32c1830b2623b2a31c6191bd713046f5546180d637b40368dd928b651846ed84c10b2637ac30c8a38a8c301ac036945f845e068aa2ec83d107619b43cb800b02c5516e3019444a8b318c43295457812a228aa2ac3532469514e2ed892a8cff1ff41dc467b8cfe1c3433d5451898a4252a27c4bf211151360fb80b69ee74a4437b83009d3b51347b981d71d3951360ed81d11d1d512e038806d1e7205f478354498e3a1d52a23c4ff0d69059e1ec835302cd511670d85a70b36292aa21c5cb0bf9510605a8512a87f1aac17982ed0cb238f4711943d84d24ff2a1dc43122f550e623084f4a72708349c9543781ae00948c3543581b2035c226543385e61bfaa18c7fd076550be3158644a85b0a2432551efa3de028aa15d4211c9550a63ff912aa613102ca0b4005802a001498454238d4a291aa10c4c30992421a94ac39525294c0e22d9302a83701c4037806b098213347175409a6d2270a70dd4211c353d267a49409147216a450c54098b3e168c5104f4991e6239c2cd88ec9c37386ca118f49082a) (ReplayFast.packedGroup 6 0x73c06b81670f3e13240e28a889b8f01c4012834706a64e348334a8983a2061c077807100de01b40308e9d1efe3e5c7988fa31f52081c2838fa505e6025428b8f8f24ce0d1c8c84897840e371a19bc20701de371a121c0d901ae01c40368243040e08242258f5c84871e7c0b384b901b6032470a856904860cdc44b807125221bdc0c3803b1dce41d44e9921524cd225e06d80c9097215a428280710ea24a4437b86ed21a20d540c380ef00e201848629075261a4a2a19bc0db019212e42b4807100de4a4481b42438972036c0648e150ad21e7c0b38243066e1bd436f818701de00ec06c80d700e201b403080750ef61df43c187a70f121fe44e98e811d8a225c1c083d5088a3b5a19bc2430f3e059c0c380ef007601c403a877d0f12274c773424381b6032425c8e150ad21e7c0b3818701de00ec03880d900da006401385090a0a375c03a877b0efa1e043c191a10f8e1fe41218a89066e02dc2138313055e1a6c6f58f63022604ea6f5c03b00e201bc0368061206e3dac8629057022637aa544c0ef00e20364030802715120e2c37886f50626388c71290d1261a4312712c355069a4162544c6df01de00ec038806f00d6018417e86e915123894818903906964c32712c0ef01b2032400c8027068e0dfc18a80b703de0c4c7124a8980e241bc04a8a889c4b061c077807108a20d1c1bf8e2523ba3de2712c34701b2035c0388317234649f48264e2380e201bc0368f472062403c7f49039012a0d4429188a2951301c4037806d202a3d3c8368ff902262a249ca4e158f3e059c0c380ef0076385470cd2250f893856301879f02ce061c07780d700e2009412281cf1c2a071474e4e178b2223b270ac5091bcf04cc2c44dd78192073c00c80b703a2061c077803b01ae01c4037806d00c200941978337038a3e947bc8f851f463dfc798845d239a044c6eb877c8f3f059c6f3879e9c1b183ca224deb88ba375a4e9c1db13a5375e049826d0ed1274e07480a28f3f01ac038806d1bfe05fc09980d7004a45bc3cf8dd713a638340e381e71c15274e099916f1bd6247451a81b313a537ae035807100da37fc0bf8113041a058c3d491a10f6a1e7c6eb8133039e04ec0dd80491cc2141c73485c31cda37ac705c1a311d937ae06d80d703ea1d4430d85f88f3f01ac038806d1bfe044ca1b8e0d041a1e7c6f54de782ce01ac038806d1bfe16446f38e6c9bd7010494c4de981ae00940f481c49bcf04cca314de18e1e160a6efc4970ca2377638985869b9b166c2d08e1b14dd371e0c08a47a3d601d2464c77d063a4bb245ac42904b51ebe3b7854c8de709a415c461d8d82197a30bc6c1086e4e2a1edc3d71c96132c84343d7898a12f4724416782ce0f5c6ea8deb07b6187471285df097201ac260858f0c2e3d2451c819b1c311876038806b0bbe01b47358dff1cde182c2c88a390c2f187c31087430336292c2d688ec87b737542ef807100da13142668f67030a164447684150336292c31085a714710f5e30e84c502ce185c30e88b51192177c038806f00da0f5c7888f47099616446ee902d206e4a441ed43d782ce185c30e88b51192177c038806d00c20f5c77e8f4f0996377407883471ec63dac17691031e823ce4281803d031a082c7b2807527221dea1ebc1670c2e187445a88c90bbe01c41eb8f1325fe37742c8875120ea1bcc1edcddf148d0f5e30e8185068e18740788167042a22d43d783db07ae16444768415081e292c8bc897e919312e403884c51e92232451c8e1f0c1a3c9c0cd8fdc9193166c2d0841514dd22d630e861700e2059c06c80d700de01b4262905d1eaa406c0788215030a0d1c3d7923507aa111483d461d8c2e059c038806f00da01ac6e3861d1c72392c7148df90a4a163c25e8347042a394c7248e1f0aba291c2848dd11b9a035c064910303e6096c464806102f227cc1bb837b116a000c8e0461d9b8e059c25c861d1e92066c6f0858f1c3e390a6f0c07100da01ac732461d82ce177c6e38ddd0c2e18746f0875122061d7c7114de180e201ac737461d8bbe377494885df1bba01c4036806b1bc238fc6ff85910ea2036406b807100d61d0c30e8a4b13e6385c2d684511c6e23b26f0c4b90bbe3774037806d00d614942c784bd1192291c6ef8e3d0ea21d0c30e89f31c2a0dec17685811bfa38b4103943f0e2619526efc53f05da14241a089490ea21d0c52589f321c64dd48c04ddd8e9e382c3114dc78c2e059c038806f00da01ac0308de11bd2378c6ec8ddf0a4a08542cb8347097a37bc6f389f31c3e1574523850906f60ddc6e388b505da010c6ee4e1f8972036c064856914721b7c2d394231495185e03586171c3e378c1798dee9c3f185c26280711e2e0bcc7934deb80e237ac2628f229bd701c40358deb1bd1185e0b38e1f1c82185c6ea4e198c1a3862720c74f06da177c25c80db01b2035c064807100de01b47208ead28a21bd42b48623045e07cc884825b064e0cc419a817925e613147aa901b1ffa410c7668f97007a09a41a680e72396484c1ea937e9d5b1d3c2ef84b901b603241728e0b0c460bcc2b486f1098a01c46f6850300e201bc03690d1201640dc7b58fdd218a14a41aa94569c831d3c2ef807100da01ac7208e0b0c460bcc7218e659bfe385c2c8860d1471390e035858f1472183470e4e418e9e177c25c80db0192)))) (q (q (ReplayFast.packedGroup 6 0x41627d1c69f1f4541b639286c10ea941663988676a0af44fc1dc504d87161bfa81cc5e91b2d40de51584588f2703e43c950358ec21892818ce250351405606e8262a01f4c3c8a891faa01710c469250098d0219e434884ae9ff3155c30f4ff18d2219e27f4c6890ca53f6e2ad848f891e144a7e8c49b055a19527dfc8a923013ed6360938a9f5f08640714fa7902243827d2c43123d125e601389789f470a8c32b4f8f8546194a7c2d1410771246e013891a9eff1a5433d4f7987120d027b9c43f23ee3da690687569ecf03cc93d4f6581d24aaa7b1c0f325411876392861c9d8703cca004ea39d863a8a7a7c067271d3d2607792709e8f084c8cc47e5868a1f923b8c0f30ee137ae29f8dea9c3f025c70f4f41808647926f6c4c51bd93ce612a86229e6703b40514f3186ba4e22793c041260d3c962b69360913f03dc44f438181ea0e02700c5171c0137c61128df09e4708943cf494981fe25224e9c04113a53c8610d93e687e3089c1f84413884e104a789c43722c53c4610f91ec9113039c4444e23844a388a202c14708093bf611292fa86c30d8487b4ec58d1e1a9c25849e39d4a278a757c2f105ee1bf2002c65d00093ab635384e89d4b0244049930e9d0314f41b280e29cd30a241914e65882a1d32721c70f0e91390639387549c7f1c3c3a24e3d8e6a0ff471cc7150cf938de38b83fc9c4b05d495881aa8ecf0c5c9314005800a1d9a6f5c4c31bd5220e71288831ce938962628f2080eb00e403a4e23825e4faa70fc06b01f6445a70bc26906a60ae270ac5750ba1382e11293429c0b18f401b4e0388c64a5a700c45d09e937f633593f080eb039c9b780749beb04bc2e691869be314d4a214de98c7e13f435a4dd788524d4a6eac2270899373613782d09b931b043ab88bd101621f41ee87070cc1219e31589c30d82219a4a4c32911a3015c05b4837898e011428c845b11a220dc9fc48d1898e0114076859f119b11f49978548916b014c270808a83af1c7c31593df0e75059e31594670e75018632e93f6804f059c013806103ae1314036806b0266035c06484c1097a380c6fe8e070a0614241798e011b9237dc6e688cd1c0a163c4688a4b0ebe188c3a882ed1bea0c744a4841511692346036806b01ae00942d6916f11da28d40d185c304aa071c6f848cd80da01ac09986190bf6068c6f982ed0312076c6fa88cd063a10a44684dcd9c3e163c6e64dd18fa60ae26e3c1dd04892a262da85f88f3f172c0e343d7840e03d48e042b3811e025475741d782ce05fc013859300c204cc0eb88ed0566095448e916f0bb228d2159ca390b4e105452541d782fe164c099806d00d6382a0d0c70f0e2e1002030c16700c205fc013806d00d613146fc40619baa01ac01383d702ce01ac03681d71bf201bc71480270972036c06480610a1237442818e4d0a3e11840d085690566384449787a90f3e08347048de91ee524be42384f28f3f075c035816700da37e401381130b26058a159c041011e044c10389d301d21e2c3c387ab002e21141598160834306840eb802702ce04cc036806b0c32069c728858f11d90686035806d03ae37e4013816702660684a328e1086fb147c23084f2848708542cb816283af1314013c79f02ce01b403880271eaa05f4121806b026638cc0d3941d0c32385c849402784861e7c0b380711bae3854013818b099a41c483a80710a123b14073803b03ae1df403a41d781ce01c40368f4f00de405401d80250f12028c17681cf03ae3fe47c78dc723464e341ec9066804f12e470a824302ce1e7c01d807101e238940be8113004e0df42849009068e499c3bd877d0f0646bc8d087f905da3c9413482bb0cb2035c0648019092e04ec0e780b7062a0dfc36f825b082a1aaa1bec0711511009e712817d01e2035c038806f00c2009c7908ee70a0640dc862834724ce1dec3be878926da38dc86640279c4a044c0be80f1007601c406c80d700ea1dec3be87a70f120bb4497834725ea009c76b837d1d49009e0388027014a479418a83191c4644f47f84e37842a4e42712c0f1007601c403684cd03163d9c03a8f6b0efa1e242848e81014a0c741768f409c4701c40368f41200a044c97a4e159bce059a706c37708b137ae85f84c92195375e17980710972036406b80c900de01b40128f211bd6375c130825b23da15740bc9109064e10240e284451e6640dc7b59057233242ba6ebc4291bad37ae06d80c922061bdc2b44dd7839e01c479080d901ae0324037806d004e0e4437b855d03d250740bc84090626111481b8f6b20ae3ea490e90ae95133c842848dec912f07d43a8424380e2090c7e388971f7e01c41798fdc948f084ca2a489782ce1e7c12180711f8e01b479c81130266512c0378fb524ce1dec3d392f51fa20d1c0788fdd00de01c47da944b112e0bb47d7489781b2035c1bed27d2345090e3cf807100da090c1be8897148e081c2668f66948f1e7c0b38187007601c4037806d148e40cc7b39071022649b2523c79f02ce061c077803b1bd6291a44bc37d0f3e03bc0b3803b00e201b45448deb1bae225c7aa4dd7951237ac3cf837d02ce03bc01d88971bad37ae3018e0c9baf01c403682f31ed52a261be82430f3e059c03680711ece044c0c380ef23e90df6121816701ae01c401281cf03a22a240e28fa6846308c41be4a89804a) (ReplayFast.packedGroup 6 0x52ce01d8076a95f52cca57559787fa56560958718ab271aec36a8312ab23050401b558f874a0e9c01b558b8752562aac6c2290351562e1d58036ab131d543ad87251a5210c46af558786d20b427b1c18d1ec5561667c843f196d560e2f28d92ab0310c43ac920d083d55fe9e683d1074a00daabed09f0ea641faabdd0e5006e050c2c155798bbe3efaabbc0b50a1d55d638b83f89ed310c47b4841e993710c421b8c9aaae710c420d54f3a9e62c7c2f48b14aae31cdc38c556f886e10c4653556d8862106c906875aaad7202c45e55698862273aab3c123024a1c62a93c71d2a4d559606780df04c5094e10f85fe849b094c1265563881a0fe2ab0d1fb08624542aafc397072a327a7fbcff7230155762188fb49f7f3efca24555b8a7e08bc31355598a7213b2aabc43721e15556aaa8bff0b5a2ab2aaac5a10b4a2aaa445c88b0765554e6968ca902ba2bd2aa8c6a709c9553e0138944aa9b3f3c83284512105552e37087aeaa931d7c9ed55478e4a3692aa2cc270512324aaa1c08b05f1550616183fcaa7f118c259553d8ac613b2a9dc55709cd54e62ef8f12aa6f1cd433c5535aa1e0f2aa99c43708a554c623a81d6a9e31d7ca78552f8d4a1d12a96cc2905123252385c2890e524e3ca7c8395100a16dc385552b8e664512a94c3772821549e393872919a15496a078756aa4710dc8e991aea2ff1cc48bf55218aa6189a8bfc75f22fd547e0678600a06b177c81a551d8abe154c071551b8e2654662bb94a09c0b18ec702525f8916497aa65c63d2995545e42987c8aa2b0ddc871861308b1192643b913f07720ecc09987070c92161a935c39524d5544e2bb8582aa2312142c3550f852e0a9401b550d889a0dac1b3867aaa170e54394887eaa131fa4410550781f21b841a591928acb0e3c2b286fca7734ee44474869818a21a42f85505886e334aa81c0b1040154060d681fa8c9311d432454ff8e2e45b2a7ec5e30bca3642a7dc545249549862f19260a9f33c4c8a99388a4d70a2493554f788ea5232a7ac4850b0153ce2f185e5162553c63548744a9df0e54a7450578512415c191524ba4961b9aa76c37721c653aea6e8452a9d34584a73ca2b07695396245948ca427154490954e3a7621922a70d2e1096d537e06785fea9bb1dd441254db847e2abaa6cc12b02e5535e205874aa9ab10343a554d38e4a35a2a68c3770dc9533e438888ea99b082ca2d54cb858a19f2a64c39507bd531e11f8458a98b0aa432b54c386ee1dca935d26b0765530639487569b931ca46e454bf872a1c8c1ee45358a6a17fa9d1c097013a031c06a93a291cf009c47354bd8c6e0a6432a54bb8b3a3182a5cd4b91582167c63054b98b52166c56154b78bca178c63754b5a96a2b1c2d28c70a96b16ac2ce8ac2a96716ac2ce85a7160952c606380d104c64e72a57d4af0b4a16b46b254af9612168458a4fd59faa42d430a8fd69fab18343058fd4a95b04042b454ab86ee114aa54c7210e463322a4dc735059618c434486788e1315ac384949aa82350443ab4e418bd23902a53c56b0b0152962f49448a6ef4ddc8c054a38d821b8aa50c67d0cf2527e29d84aea93b0c5c372549ba2d6161a82bd0570fd552663498746a92f1a4c88944e9907e13a2a4ac4a70c39524e2a294318e4a1b042f29134a7b31c749ec529586ee0a2494a53d9a30243d4453870728614da614493d902664da4a48c4750b114da61449379285a1c149b4548f80aa02da8afd15f0eb152360a48588a9171afc37d528b8bc64a2aa44c43723f9521e09c823720e1521666d84371a9d520e2838588a9031cd431e87189b7b36d42eb8dbca8ff015407f80b6a8fb17a42f18d9aa8f751ec6d785d9176551ee2eb85db175551d6389870f28e951e605884990a2551dea3b8b590bb231eaa3bc5d70bb62d5a5c1cb830bae2e12a3ac2cd0d0151ce8728580a8e317a46ca546f8b423652a34c87d0cbd519e099914ea8cb18dc14c86528d0718c43418650a8c70e6c1da545b81ea50f2a2bc13322dd515611d93c8a89b1d749b647738ee61ceaa25c6bf06da1bfaa22c43725294f9e1b693e6a88703f405b543f8d461d32a1bc871114950d6315871f21e9508e1ca872d10ad50761c78700a80f15748f55217a42e1c02a00c73507f94fde06e825aa72b1d749ca53eb8aba18929f3c22f08b14f7e2ae86f8a49f0e3c927468d8ab21a3437c51578ab2455a9cac7330d4a462a9c8c71f0e754e3e1449389872a0eca9bfc75d0d2e1be29b7c74705b21bea81ac22f20694db635286f8a6c3009c4d7532f85961a02989c52923254c1e1b68338a0e310dc83852ff87161c028e9d1d311854bee0138a20a5db14ac2b452dd8e621a02955c6a909c94a860d98b94a533050c01b528b8bca363293ec499265549ee0908156926703ac4995271804e28c2936c02713dd499e1b192358446112a912c1ad261d48760189186a427156c07151f58ebe1d428f6c36d08b147ae3b0861ea3cb08bc50551dd87160d028e5c4750a7e51028d7c729086e1d5a126c24d01c5468e09981ad03fd466e08581fca33315743b0904ca2ef187c29f86e2a2a3454494d5149886246048a4929aa28344ac89ed177230111c623884650ca1445e8368fbf9f7e22f287bd1530ead1a1e2468686a0eb088409381c6a0e7042c2b450718ffe453a837c6850c62)) (q (ReplayFast.packedGroup 6 0x140c2c051b78e5246daa0fc5c31ef9503632e9094a2871ca48a19162a38b086404c810b238948e607c9238a80b07ac0e3522d80c648b29fcd12d0e9a1d742b452fb842a1644ad651e18a4a4fe27bfc51f08c212a2531c4d125e109fe189827f0d69297e306820b1e911e8601d87a094b3116c25e847c946b1a8498a49fd8c661ada4eeca6310412556038806f1efd24ae393914323f924760b3891d146a24744fe8e1b125629642eb8166925716740b3491d92aa247470d857502ce16744ee92fb125527762ed8166923b386c2ba81671496176ca06891c92ab059c2ba802722da26e2132c1670e1e297c39c8e1b0e6647844fe895504ca45548b789dd0266167c4bf90dd29dd099652f8e1b13fa45bc1328a5f00da01ac012801902ae10540d44a5f82ce50142ce8a5ea81b059c2d5859d22aa23b2a02c16728a61c3c97d8a4aa6eb503cad052fb82ce167c8aa8908a3c3059c5088e1b0bca27ca86ec9f3086e26ca537cf59283e3942534c52704d24372531c8111471297e0138a19149f1c3c8b64a358bae28d251cc3970839244e2ed8912944312fc86049fd82ce17942f18a3493bb179447649b98bca28624c5c49126b125562f289b282cf059c51c48f380e201ac2ac84ec8b1b1b94219d3750e75059e2198a6302ce262c2c689b911e610dc4fe458d8e6a100ca0241678866298c0b389b925f629bc0138a210d2a1634a0648cb82f611520b3c43314c6059c038806f072a009c51086950cf61afc47983d9119523ce2198a6300e2009c510869507aa059c06d80d70bfe16442c9950d2159232e4fe91af2ad644c2219c9dd004e28842198a5f0d8718cc246865088674bec5378721149e26e4479898b0e7622bc41388ad0eea0e544ee8167119601bc03591e105060a2417e895506da0e2c4fe845914d21dcc21983d90dca38d436188a291e7059c52789b902ba23cc4ee8071081e164c84a4a4f949e4bec537840928194d3e0be817b1c39293e4ee92fb14de1c84037806d00d60c041fb836d085a1dcc4fe49dd949e26e497d8a6f0e42009c51086a114be4d3c4ee898aa82b0e5c42b534f81b2035c037806d080650524eed2fb14de1cec453887b0c56191423a88a513ba4d2e3fe83970e12215a527c16725f629bc390806d00d605744798a4f081e009c39d898b1442229c1ca86a10ffa297c1da81d7026611d4a4682650345293e52792fb14de1c84037806b05f20db497d8a6f00e201bc03580270e76288445388ad0d4e1a8443d877514d2297c4e186e503ae1b9c361804b1ece38f6714865d1c95293e97d8a6f0e420a0c013873b1442229c350887b1386297a2c6c07100de01b42048e3c82cf4bec537807100da16342d288f30e423d54204840f1372262c1ca934b026645bc0b3856d149d4d2e479806d00e23d54207898b081226e41ca92fb22f229ba2c6d2fb14de1c849a7960d0812103c4dc898b072a16340b3813322f1059e97d8027144229bc038806f0b064d2c387871314be059c53186950cf9583697d8a6f281b1694479534f80da036c06b858f0bfe3d6297dd2fb1c36164451c52fb9c364bec2c78a38a5f74bec479841500e201b47aa52fba69e1aa497d534fa69e262c208960ca69f4c244fe81790192035c13189b9072a0364036806b089a1ca421b934f1bf63cdc4048187281958360368f5aac170e7421783dc9c2f377432a476d84d21db470b48678e4a219a761c17b1d85517605a85109c3f08ac70f4f4181d63d0279cc75f1e713c9e0748f269e43047c79050eb8e6643aa499c069126546f603291bca2bb08148ae530180ca517286ec65d21ba0182761c2072b592236264803f00ed000e0c08ec3098619b4446801300064c029c9c091272558260289164a06f40dc8955607809e022a2e2c4250b89581632894650905580e35f86e2ac0310943a855ff821647c2992d3250e75115e1bb8456abfb0d7c9c254e7a9ce5682afdc5e322c557e634d95f7892e4b0aafac431282157ce04b809d0a2157c604c809d0ba957be3a78700abdb0fec169840082d705ac1fe55eb872e10c43ff55e9870e1b5437e55e78e6a0b2ca5051b98c6a46e2af2c4311881578e16c8400abc31c5438683faabbf0b0c14055478e3a551aaeec6750e31576e2ef8622abb310c456855d78456112aaeac7350cf9574e2ba8579230d5746998821d044607f2ae7d3ad029252c2ae6c0cd2029572e10c9186ab0751f4ac18daeab9315549e755c7886e30aaae2c099230e035c01b55c38292095431181f91c46160a846c427040207f40a0908ca1ef10c487b91faab831b54ada86feab6f0c5c2294489891200a290ec6d10d6d423604c8036a1170d84adb503d843a4a341314fed8e9e080275ad03d1d6a3fb281fd21d06253fbe83c908b0ea64232751cea3207e3adc18e8feeab5f0274ad755bf860a4d6aadec43708622f3aaddc431083956e629785feab6f446c33d55b586b20d7c35b55b386b20c4aad8c22102e13cce0228f32ab5f119401b55ad8226058aad5c3fd07f2089c0b847ff8ffe0ecaa8fc0cb2a3d56a6408889d0b821072aa3c7272a8d14d629a85d4ab4f14e425855a5837a07ec10d8130ab471ca49a755a188621152acfc17107ed51aea358e10a36f4e248db934eab3b06fc2e855858e6a562c38c556faade5612acdc4311931566668f85e51a1d) (q (ReplayFast.packedGroup 6 0x501286dc0f526014106aec8437087e2b8a7fdc1db21b51db608983d90ed93fce7f9904106363fea7f9c31d06323fca378c35f0de20e42967c0f7259d5c1e36e85370d75473627c9304a34b05848d291ccae0b118c2575703909e152203cc03f099201e2b66c4c300f14c061a58796801f146410381830982164c980800f2d994c060c184c1040e164c98057018c661952b78c2092de15b8623196e0ade3114412451f1821a47c2aeed6f102c519c633895dcadff1e1442988a08f5b082c3d656fd807e3d9ab7dc4d7252d4ade28c92b6a3e30d7c8f856f981de063403b5301a60212a2b7bc7610c4d00a62318028adeb1ec442f85aea56b12ec95a56f38de215a2b78d1a500f95bbe31c86b10cf112b62cb84acaddb03cc9165595844e05da0b4c10924b1003628b845d09e5002e005800d02d11e4e3708792a43304a4aca47ad8a36486215dc6e106fd0056009801502c61eb415d56eb84120d2442256e981260d3c3cb56e7a5c243ea8e4c46923915b9611481708023004415c407981e601e2b71c317110d19a699f8a388ccb19a433256e189a637f2b6fc58322aa4d0ab6dc38f0e02041c181566187165a8aaded391286e5b6a805d00b1ab532866508cb1087e33d2650c43708623282651d661086e10c46514f3dab7a2f4421f8bdc9e7737341814f359e76182c79e4e119c22061479a56dd995e10fc67956db8c56198a77bc1850316063477b56d988561d42b6bc0f525d55b5608991bca623039c98856d38a9624bc42656c3ad860cfab68c0f3099a153c9138076ad9f1cc4b0bc6d12c2d5b368e093012d97004c25456c984a2188aaecd5d915a55b1e31c92dcab3710c421b8c9ea77f041cb035217886e566a492c75d0e8a24942ae870f0a5e5b1a492c9250eba1be436992170e021d149df93850e1e58b4b63c5f70bfe08949a254d398ca44ac67f4e9b8e4e534a529d50f079d287626184bb1ccd27be358850e924b009c3ae89250e0228741b687450e6626bca0989ee924b15744924a1d8eba1d142ef870f266e009c50c85e91439249670d8167004e26e2491c827241d00be04b809b1d35008e0118097005e006c01692e314a65b1c84689230bae2492b63c9870bae4ea44c74925a7522492529c5db0bb24ea452956c3803600b4b6156c5884e054c9d6565bacb63c4ab61c38b055d5b063a794b0ad7f0e2c37d54e79f8a06047a954d7872e539a9ddc73329ad4e7628f93ba9d3b10a49ce4e7d9d3a39f271cc7111c715af606980d108955aee06880c727520982b5cc09d01361aeab5bc1d304895ad6354918aad67230496d850ead6300d401983acad5f0b2c1c5868f05f60bf420493f506821d3c9da4e17892e385ab56c0330af607162ea81c50b9d2e2e5c58fb517115aaeb558d110bb62dcab55c5d90bae2dd25c1cb830bb617646a356a9890a13ec28844f789ee17cc2e756a78136027495356a58c6e0a749a356a3884a0a7c19c552588625494ad056a189f2142a90ad21511115a7e081937aad3b270c330828305620be2b4dc5df266d22ce10a88b282cb044c0b256998e46477c9c456978e0e0ecab4ad1ad10b501ee03d924da49a3dfa919c6a7071648ca8cfd19f0c895a4e1349691868e0aeab47c5190a915a368d6882aad1718aca11568985a20be2b43c2132b592236079888cad0b089431156838456188ab40c723264959fe0d182f703492cce5678289166559f6afe86f894b3012452c567b8e6a1002b3cc6390d6d59de8118f5b07b2420a7d3cfa710414c1e21790e108a60c1498356758ffa11d4384559787f20ff4113959702e159ce2ba85831c17175470585ceace31a24318918884bb040c12e55fd8a7a57f2b37c4b9295d462e399918a9bff018c6ff4bfb97f23ed45fd4dff80ca01a46ff42478c1e091a86dc4510692436a941c113040e4a0ab36c05b0b0159ae21f839d0835487631c921ca473147491c56698fa61e247a052d588064b52b33c55d0a1559963689304acc71604abac70f2ae9598667b843f196500162938004acbf039c03c479d841203dc3ce565d8a5a12d2901d0e1085e480ab2dd40f27913c0e30f810b0c4539f67818e7c9e0f4a9436e4f039e0e074c781443388661b9ab2cc03d00ed0afe0c682be9bef06340c18df6acaf00c40ab565580720282b29c11902c55946ab38156ac9f04640dd564d8db60c4435b4e19a72e0c4a125ce190495592e3e488530a91592611485830af205c2b23c5b5038d3cbe1048f2eac8b164c2d744d189a2380a255c4610a3e12aab21c03900ed59060958176ac7f0e7420e41c5844a0712b1ec22902e958ee04980911d1558e680d83d920f520d641a8790ac6f1ccc2059166ac6b10a48fa56338d524fd25d7cbaf154208fc5c45631958e1794561562f8206086c131562d8ebe189a949c0f7252558ae31886850ca556c609395b0ac53040c131562782ea05cc065801d01155896299846b096d4ade26092b687c3019403383e0ac471eac00b856f2b59064e0c99621823e05cab0fc22702e9152e28b854aac3b0174157539ba7361d62436c5f103761ed443653c58dc64f14322561b8596586639a96178c7219e2b0ac42d05620fe2b09c875117d584635482fa9fd318cc7f44441842e11048ca560f8d364c52b06cfb523b2270aa34d4691179465607c851b2329543602e95aea9df) (ReplayFast.packedGroup 6 0x2e345be8bb30c22230cba55807835a2772308c4290c222e344138455300b10c45be5803861e600632082808c2310a43088bb2afff2ee423a8497285e2edabfec5d916a15fee2ec8c80aff3176463e57f7860a107abfacc5516a206cc61f57f38d4a2492bf8c5d715894ed634793b4901f10bc40797bcafdf2eb42ec8da8afdb17646b74ff39fe61bfabf5c431240d5fa607a87de93bb277422a4a9d8bb22a72bf3cb7502722baabf0c74f0c3e189c2ef97e0aa7341c48a7822f0ff6188c8779538afcb176464e57e3986617645a657e1845e596a77dcde5030a3bea6ecc1831bb15f7e04b833aaf7f1d3c2969182a40f11549039180a4234844bdf57dd964e5f6e2ec8aa2afb300ac0ab57d7846e3bdc6ed57d58852040c12d57d396da176467857d18db64c12be6c07109da49b2928d7cd24a15f3e14a82a1006d5f36218843f16c53c0e781825b0c455f2e11795daaf9303f412d57c7987e47dc61657c583aa1152be1c1392f6956f638f95bcaf83176c5be57bfa6620ceab94d72916715ef6217963e950b10c454257bb84765682bdcd0ef27153c2e785934f1e7d5ede83f905b0dc24212bdac23729ad5ece27f850e9f1f1a7c7c757b18166055a78acf151f8a05ec7a957af8d661c621a7c353069e4032bd6c2831f495eae9468260950b5e9c90795a1040a2a12bd4c1d12b415e9e2188a38ab2b04a4aca56f3887e47f2b67c43f22c55afe09f814b006d594e1029652ad6f1a94b5f44ad8a4a12b2007c0f7001d5ab627d96aca597087c96554398a3e50e2b2fc10d2de54ad628c92b49ccb1a94732564d882a525ab21c68b2d9d1bc608686f0ac7718f4b2651978c66465ab17c0e72c85582601c965eab130654b1752fb82fe4bea8f0c58f23c1159635385649ff31d7c7fc517183ca45c2110c08f2c75073611081ccaa5f01acb045449a8925622a83c75d2a5d520628e9506a0131cc48045157875252027edc75d22ad029e0538fdaacab358c2f28d6e9c07446c701850e9e773cec180516580b24592b29c0e92d6d4bd61069652a17b06749df40118f561f5400892f49cd70c64b2a4e6380ca084c3cd496781d6259a53ac0eb14ea028271bc70f1c6d398673084c5098212f47314e619cc2132c2638e6a9cc342f42668e60a85750ac84857a58ebe187a97bd2f720615e8e1b986c50dc95e861b6853f0dcd5e7e2059496af3b111c841579b83de143abccc42f2efd5e5e8b6870f22894a6624b91b90ca21c4c31b858724fa4a62bcac49729193e8e24b8fa2af27202c1ee579182ba5e22bc7c69509dd5e36277927f09d95e2e885852f019617fabc4c43f073a24aabc3c4290f7d5e1611d965aaf071d7c3a457818d2644eabbfc39d274d503e3938431241e503c3ac56418c521912958d6412562160a241c6a109055df62408580aa0304cca80577b8d8243c2bbcc6c10e4a4ee2bbbc41522595dd61b48300aee715dc75f9510a7d71d849f54683892e1a0abb8c62b0cbd444e3489112a6971c7c0eb84752722229c9a588a4aedf0a24a04576d8c8e4ec41db54e7a9ce391ab79c5312de5584e315906d2c261872bb5c6bb0d6a5da61b286dca7734ee437157678d824f12b3ed67d0e015d960f9825e8fbf024c3ef57639f6a18ac45d887b23ae1912bb0c10904c55d7e34b8652876f0e5c1db575d88161ccc34f874aaeb73ecc7a281811c515d660ae8f52a8c31c3ca308748aeaf177c70a5755836658faba9c6c126ed5a761ce889cad2f18ac45d88bd10f621f4b4e4a85876256ec08a929b2b761ee45424835808a11f441a80a294870a2452153b7851221ec3fe96970c8d1c0e3148703276e1adaba8d7132e9f1c4c9a2574da2aa1054721574b886247f2ba4d5d303f10eb633986ba84f30b2c33a867104f20eb2ba3d0f124e1000e28c8002ae8b081c122574383124a4ab5fc75d2d7d222e1cb888aae8315d427f8e0b0b0d195e2468656ae7f027c18c8eb4a5c34b8425753f7819a4fdab9ec69323155cee292860d0b1e12a4b4ad6950b5d02f641c877d095202f403b573999fe08fc67647a1822a1e829b9c52126e54e7604a939ca36b018c1a391b4ae6f031c068826094a7103c0a685830e2e15dc2bc8a52838f04840e35171824208640e34407880e45c2655cc9b19555cd635d8507067d56762fa959cac0b00d418983651bd1579e32097129ccb1d747324a4390f61ff45218646a3bb0a848ee54c5885e08dcb4052b38aee579a241d60528ca4ca424194c4a2a74e248a991ae8dab1b5495957338932161ab98c42903f55cbe02c8051034d5cb61c5972b8aba1c02a75d4eb0dc94b56212829f25a93fce4f7833a88af0ddc22b94dd0dc93afe019802102ad3a9e7f98ec91d4e0c5c75f5729977604e464a57278aae144a0becf571e3205f47275077a1a61b8483b57259b1e17946d55723a9fa36b2b90c5d716293be624585129bc7378c77c818b1bf1378e0c2817f1bc55c7e387871707f55c7631c86330d554f1631593c49c23043488542bf857e3842934d26907654d6624885850e264d62b8dc6bf13f94c7e213931eae3303d48c9571787be16448b15715acd647dc18487b98f7206eab89c4ff0d75514ea298166ae23142c288970f820202dab86c0b109321442b85d5830ea95c2638a870d07f157661518fe8a80b146c10b8844a70f0dac9c353018242))))) (q (q (q (ReplayFast.packedGroup 6 0x163439d88a521de1b848d749b3804e068c4d78723072a16348bc81330e7622bc413806d00d6517c22c49a3834623b40138a2d135e1634207897913460a0c151954f134f0ddca2249a391da009c0d189af081e25e41ca872322f226760998e16930760ac7af490d80e201ac81441a3a9ca23b42078415034601c40359367026645d424584e70aae514c391873b114e1ff48a78983121925fe23a899492d70db4489c4290fdd02ee05d80768347068c2ab807100d6122c27341a392d6059c036806b03460524489496b91da066c0b385d722de26da476c9a312d623b4504941711b125ae4b580d7019201b40358deb03520524130496b941a01bc0368de312d625fc035806d035237ac11781330b1a41c44d9497f9bd605344bf49838bb2260a4b5c99d1bd60534504941712d526764ce872100d601b450681a904aa08bc6f5813300de269c1fb89bd148e01c40368f550b1e3d624dec72100e201ac78884e708ea12448bc873b0e0e0e5445393dd1379291e882806f134601c403585930b22392c80d90931e2242440798a46a20b01c403698291ea5269e2c6842d26492676035806d035237ac4d3814d133a08bc099858d282e41c44e34de39c6e45b2504c58d01b2035c1ea8437089a28224d1c06d00d60afc06c80d713460f54226806b0b1a01bc93681851c8e0f6471449a380da01ac6f18133045e1634882941712d6535c4d153618ec25802936c06d086e3d4a882c17901ae0324036806b220a096c0a98de2a20b01b403582bea1e7054c2138a118b0e1c5c1e64a0d8b1a269c938802700de01b450683f7085a284450c8721045e4c92868c5a514312846036806b035201b403582bf11cd283601389af01b2035c22280271432163421b8a0980da28242c98f529403177c45b49a7a82e269c3528a11141a28044d3858d00d61ca40138a2d144a38e48d788bf0eea1b941b686932d2e28a271cc07100de1afc36096c714512826038806f00da2822508c69f134d2836500936090c718ac253864510c61872504d6391eb92386038806f0e624a922c6d26d11c216345088a018d52269e896891c8b1b269c3508a01220a28342c68a090c5650d403588e100de0a0c17c8e390c8a11d41b6871f00e2139c780c53f086538e638f90f2934f4414506858d1412238406c80c900e201bc03590d106020a0c1b68391054628044e1887b11223c04373458da20a2834470807100de01b403586950cf638e435f830106da5f34508858d2802269abe6d17f12391636391858ca1a32384037806b05fd27e6248919693e7511c389933691c3247447090d1142123864f985a511c260dc393873b114a43bcbe685e913f245bc99389950336140c31057cdaf9a49b47df906d0d7e25545045837a4da036c06b91750c014346be689f30dbe49b406d80d922fe282436e86c100e201b435490d10b263dbabe6ca0d220b49b448e856324da01ac35397cc9443441435b4a1d943a39d451090ca9bd701ac03681a6943b37ac50e8e6eb06b0e741cb8c34b067446c99d46c38d3a1b0ac18c15d236d43a639990e8b05f559c2bf9164b02b2e942f48b9e9f5f02647d754b7a96e605463d582db05a3b4407c8ec0b05b03ac0769060a1a71d3c3114fe39fc618548694ea1862e3a82748c08f012a3a427e6cfcd1da6074c7ce4f93975617a45d14ec99f863b240e98f92b05716442c990ac9ea33cfc7b084511ea14756034852723a911fe024847e9e9b3d4c2288f4c8af715f42bd803682c3081c0c18160b053164c83d58278a3a1b842a74fdd9fca3f7432e8fb8b04b189c10f861eb04718ccc10d7d12ed555462b19550b03f1a7c8c555ddabba34dabdac5ad0b422c6ab94cb392e5234ac6b097b5192957766c48c6b2292341273ec4a71cf93dc60238290861309b41a683089e5f190418786b69e530614aee420f841e083410382131ee1083e7948205041e3cda794cf2f1e51607686f86b6a78710949e14e8181363a028e7c091239d606e2c892f4800b039c0025819997a33742538cc8b02f032c06f8568b02b17a463858118c7e1904b5f580b8c1a182c7ef540da14a503481147938a3a1e4a890d12125e9601604983450f2d5ffe0868568afd352bc6bf859f16213ae6049808f1d71490ea1c92431efd5dc638b85770af2543c98f51d3a3a63ed2aefd4af163a35b42d48d9aa7db163c2c88f5c950b1c4438a867891a3143c468850a910b1a9c92b47b7861e1904aef472b861e0a02308c42930122edc308842516be2df41cb8929125a2e345d1874f062a2a141c592330aba1c0437f8b9b0d1e1afc5dc872b0c56129cbb888850ffa204444e83b30ada15bc2b88287051a005cc0287b70fc228e494d81bb01860c22542c42930122edc494892d16fa2e342128b5f17460c545dd980b050e0a3439384312ffe5fa4895981108ea605445d88c310f6204441386452f4e4a6c9078a850c5a06dc1a293ecb02b1c9c3ab87590d7e17a45d5981389fe4c12bf4c4310ff61ff487791e710421d5c3ac929b2b42483c36486c704165fa2c08cde722555ffe1cb8bb90c56557445d887b0ffa2274bff8708b01f4b84340580d8af2055ac05c429171a10945af8b7d30162e8abd8c5792f61602e8fd87fb21de1c9c2188fa50eb206b42dd85df1c2a2eaac04c49705465c025d9d3170e264d1a308c4291746) (ReplayFast.packedGroup 6 0x570c0a482550b12142431352538bb62e6a00cc019305d493e00c93f29d0300647404faf80323eba2bdc0190af548ee00c9810a2cb00648b2521980325dc2909c0192f9d47c600c96bea3930064b3e51c780324a628e2c019249d0eb600c83ac94a700645294e058032381236ac0190da9469600c91c6a28b00648e4512580325432882c01923e1439600c9386a1bb0064ac250d180324ca2846c01928e541c600c95fea05f0064afe44838032120a126c019049940a600c95ae9fbb00648464f6f803255ea7b6c0192b1d3cc600c951c9e230064abf4e398032562a70dc019242537de00c950e9bd700649e94de380324e126f0c0192679358e00c8f30951700649854a8780324c8a541c01924a529fe00c912494f3006492d4a7380324952071c01901c500de00c8036949700648724a47a2361a02520c237027250a251ed2ef0ba528c600c80b514165104a2e91c503fd28b6229830506da1252514c42f0e460e5c8bc88b10ee65a0409981ad06ee08bcb988c02944b4e545e94a19a72a3262504c2552c59273e18286b6938f1fb443990d90c8e0c1431486b69383095450549b9816a0cfa4dbc1b5036e46aa4d9c62b233d26be2e18d62934701542c34993ab6a25e607f839092ab1a7c96149459122534248ec7190ce70064339491b803254d2486ce0d29ba5342484d7e92bbd240e182971a91ff572c10048fb8432079412d48f38032025c01b90e529e923b60f8923b02ad239e07891a491c300640a79590871b006405a8913070a0e3450581ff1f5e155427c957688931d8422448d9859a54da463c11f02e1167e90c81708b1b12fc81744ed9c6e160a002c355000913ae22d847c84cb1a54b3b41a38506244a0b3c56b0b05036e98d83cc81b3009c1e840d782a64c6c98f40c983023f72038d31b07a101be6f0913a80db1464254406b80723d9a013c7170b0d009614f931e8033009c00c802500de28a4035806c80df006401286a90d2a01ac543406d8d261a54518406b804e0064012806b14821a5450c406b8b1a1ce4013806b00da55a4ba3406d804a1a5400c81a300d901ae00c81a30d7e01ac4aa806d8b4a23fa035c1a30b4a239a012c02502ce01bc038867b0346009c2c680db01b2035c064806d00d63c1c4708735089a09945188909138e292c276843702ba37ec9f6818d1ebe4b2c79b426581b201c4037867b01b63c1c39a806f00e219ec35f826521ba43c2132c1a300e201ac2d2902911cd059e00c8025150601c40358027145213ac276853f08ea16340d188ff11da009c51480d901ae01c4036849114e6059c54384112612264c22689c114820e5421b815d27da450a0b3c06f00d61c749bc8283281610ca012c019004a009c34786a71451009600c80250346009c0b389b724e2434447341678346059c47992710b56239a012c027228e23cc514401981b2035c00c80250b3e1d743a28733089a068c47680270b1a01b413289b711ce26bc50c843702ba3d82132c02702ce386c13289b88b3f006401293090b3e006406c865901b61b74037806d118e23647a5865d1edd236606c80d7089a01ac0c2859321ba397a463c07100da01ac73781851ed5167e06c80d7089a196406d86dd0346163448188d90d8210dc85d4025803223ec4638a7f00d601c40138a3109da14fc27584752ece23cc5454019918e009400c81a3121201c4035848b09ce292c2ab859f02cd0096354801991f6231c476802724e22894208840b05e60bb44bc89af072a50241448945122625e40d188e70b1a035c064806d00d6009400c891a91f7231c47d86a10d3e49c247dc07100d64f0447d4265a28a104413248fb918e068c47680270b1a036406b927111ce10449848979135e113421b88fb145a1d749b58a19050660c247dc65901b6036436f8e390dba42ea463c1a311da009c38f891d11f626cc39d88af104e231c4738a25121a4c5417282a31346553a486c8ed05da009c5d98a24918f2434350891d11f6231c4d949a38b1a01b403583771bee3832463c65901b6036436e86c1118e28f247dc91d004e23ec4d18a2514124b0a47dc91d0346009c50489cf11ce124447d4a098d4e1a6c51249cf939e26dc50449cf804e125c51249b780e201aca9e49b3804e01c40358a2d14f21a849e0491d8c564e44453887b136626dc4e7891c941b10bcadb90e0934701c403586a709d52476a98858d0346009c06b80c900da01ac0128019134628b44bc9369128a2474a20891b84b6246c0ab81392fad24762ae891c939f18ac4769391114e21ec4d989b700e201aca988403139e139c2ab8a098b56059a4e7c71f004e26bc2c0856b2d3a273a4dec1530b1126de0d1807100d6239c48186a7265a13aa4d9d391115a1dd4453887b0c56190c39c865900e201bc03586df1386191414184752ea60db417e86ab09ce14fca5149a3923a01c4035953a834723b420481a2918f01c40368fbf0b1e16447b648b388520ce20d1c8ed004e068c4598415146122ce47681a3118e068c01389af11661b7c391858d0e76229c4089699004e273c21790e10ee65b5cb4048b3834623b445988c7881e25e2459c027034626bc391858d145a268c512873b114a201c87788ad0eea1ce4463806f00d60e549ec8283050e26cc1b6837306f60bf43558659136e1b8c78986c72b4622cc89849b78e46)) (q (ReplayFast.packedGroup 6 0x1b5e623843118ad05b60b683f6859f1cd436b82cf0cf15dd65d7823704762caabb8c63723e1098606780df04c15cb63b0972caeb31d8492a51838ac61d848a69333230649fa756c55924be122c91996250a2620fc7565757ac4a3ab2ba3c4811edd5cc62459332a8e351c46d4572b8c821ada13fc27f0d71537e06594deae371b4437c56c7abaa0b34b5856bf8aea1c62b58ca4b21b916160278584a99b0554a66549f88c6527ab4bd67d0b06160424291f0acfb15dc52591f10932162231dc63d0c7559de2ff82250ba918ee389863b2cdb47c42c1565586da1beaaffd66d0b0557f6a0391c927c543b68768454a7bf1d849ef55df8ec25caaae5c38b24ad4b3696681a8ab0b17646c5554f8a5a4b820e5c1210395166624f81590b3153762f4943aa9a73c842c1532b8e2e38e4249932aa99b051401b4b87970e17646a4416b875605aa515d1fb1456483aa25c2cd2ba9502e0a1924ea70f047c1fe5283a35e512ca99525b949653d2929c4fd2e2128a60bd928292d70a0c4b540d7944e035c6bf9253144e035c6bf8d391a0e33146c28a2918da175c6bb92190c12504ca7c836d0506244c92d40d7944e035c5cd94cd1a0d035e9c38a2718da035c3b08d391a0e33141ce8d85087e495458890f924b6577a9c3ca271a0e5614514ca29144f289c06b9217270e502ca39950d0e465374903823704762c24aa785df0bb21d646b788bb22de1ff4099814d29a5553e903823b2a9e47dcaa9c81128a5553e0d681b31c2a35baa6ecb93240e183445b540ba70e1c8c90b94dd073a28045bf940b0bbe17643ac91431a5e22ec8b787fd2aa604cc0a6914f18a1502e3b086230c3e4f54a054a018ec2481c1178a010c4553766768d659aca572cb2d538799322d9465494dd25434a846b295a0a543207c87795cb2875359611793e2944f485c5138909029245bc45b8b05acaa178c2f48d64944f4a84aa780d7242e1d8492a8a2715ea16946964a278ec2289cae190f9270e57f45558b05051246dc2c894f8abfb0e742d28bff0512577aaa7c0d72a9e33fc2ce8cfaaa9f1d8492a954f15c9577e8db81830ffd572e2ef9406ab3b08bc9f55537885249ba950c0d7254232f42ce8cb8a5431d8492a953681af035c68392a12b0b2e6ca66c5d9299a35da99ec15d073a10fc99e93a6a99b331469c8b910ff60e7490c823703ba2c441da916f029a31b25c8c43f21de479c5c89162a98b0574495533d9012450c4088b918bbe2e44b1f52a181ae4cf46bb857522aa035c6628d071a724a8499e8d77243215d4223843f082e2c4411f8d7f2b3a05d4bac8d6ca67b4a8406b8d3918da341c6c28cc5087e1ca4a6281491ada17a43ac94f911860a0c99e925aa98b035c6838cc5073a10fc5888d6d282f05742f49142a543035c5145219acb6203c65dc5df172306b470a4a2982a628cc90c40d79452035ca0b92a1197610fc8c088b7114e177c408963f035a3854aef843f116e177c8c088a7102258fc0d68e150ffa0e745c885d903b20ed46314cbba82e30bc8a0945719754a8665f8c67087e22c445b81ad2eae4a82a0bcc9918821c8c1ca917928ae517a5c8c43f073a1c8c8c093ab116e229c45286c90bbe2044403966b23ee0f7c1ee81ad0422046413694c49453073c06b92171452460445388a51022201c5c894170e460e74b1f841b07be0f740d6834d041a046413688b70bbe531670a88b72c7e16ec63193692e29505e8c088a7102230bcac29369228228e41178bd302664de60d6973097234604452880721de485c68289d11932310467690f10e464f64a5f88b71f6a5a043b986c729992c1e27f81c4944f2c2c2d28d6681af572cae180d7144e485c9bc814d230222dc45385df102258fc0d685bb1c2a2e4469794c5160d4de690b916f0b06162438b84750e4646049bc88a7115e0a0c4089417104e0f44b1f9681141a10940ea8b42a8a7229c8c04a27944e294ca2955df973206cc6ba55cbab862d9490b8ca92b96053456a82372b09572e8b78cbaab875b140a9921881af035c90b88b728be177cadbc575266d035e64c872301ae3402a9ec0b527b9035e0a980d70b120a0ca9e55af860a1c0aac8c6392e25563e35f981292470ddc49152a1a54235c2ac5c3772a6556166629207195155fe36c86db01c5485e90b957f19510cde01e8336aaff485c21f8cec8a671b649f785332609291e5239304aaf7176c5bf55698bb631929a5c62b2695486690c8582aa9f169467d553d88ea4de2a9bccc515aa169465c55359496160aa98c7172b2d547611b8e0caa1f176c6be550d96fe176c69854dd8bb632f2a39cb6f0bb633fa098c1312e6600da65dcb650bb232eaa2fcb6f0bb233f2a29cd011b0a34cc5ca8b0b298a32faa14c4250b0e03642bc857705560a6c01b438987060e24071541796fe502e2ec8d2ea7e7086c0ba53e7819e037c12d53dda2de160c2bc88ff91fe07fa9e9c5d71a5d4f061419322a70f31b456085a518c14e16bd09440a6d74e248a7828302664c8a99ec82726454ca6144888aa2b710bc11f915b2efd4c8e50593e71225496e92d8c6c937310a44dc4a299a0236146c18d33197e28a4633531f8d564c2617f930905f54c2e17f82fb00a64c26082808aa5df0b145258278a5675ac4970529986be5dd2938c713256549b63898717301d496e1448c08a4ab) (q (ReplayFast.packedGroup 6 0x160a478c3cb054a0a5c03f88f1079a0f4c92d48f187820f4cc218a10879701fca7f83ca919f17dc6cd9583316a3d7a1e9c44711ed01fe46783d300fe031cc3082971ed9233ec2680d1018e096c22392e32732026415f904111be233c78288f093b31aac72f84c5215d23de971939901aa034412f85fd11ee539c53789ab13b2278247bc8f70bae23c2c30d8610795496e92d94ccb09b63141e593cd0e2e0e94a7a984cb18f0384c1751a78d4a469a9f8c4b127e22304070827ea1171a3c90e96650da2422a929c48524a5564eac986b4b18b0a5c1528f6da4b63db2c13c033304d630e06e80cb07216156bba8afead130e44b4454fd86c20be2716d4fd1c5a6152c60d4f3210162fe3b18750b17b12dc273487790ee1c1c32358b78c7e14d2c20c3132065609e28081c49f3b08547ce511f8c7e38c488f86dc8a6b13f435d450d8a6a1742155ce531f9e06047ad429b918214320a7c14f05360aacc204f29a74619ca785cf5720fe0f6480f4eff82323ca2738c5c31ce139d6785818703023bfa733ce670996131c73a4e679cce133486056c58a16230450e4e33ad8a054c719534fa69e381ab91c0cf11a15bb659885a51b3d52be38b8577299a0f42227c21d089d130e2618e2892132c742f48b268b5316a44844f6d9eda62da2d4d4af0b5151460c28f44a45b5bb491680e71da1130e80d84c3203d40ceb8386b6a05b0d941894e318d6e1ae404e86729c5f3f9c755831b201938b68408f5907b240826f6d38308e516362c68e311c5a12ec717458d8b1a1324261902c8b1b1634819493d9bda24f2a27cab90b463052a15d4511ca54dee6d085e91b690f4e9bd808b02aa0f4aa10d42b2842513c7274e33890a609a2d4ce330b52166c58e4e33965e168c6cd4dcf9c66373ab48c2692cd25a42a7ed4fd2e4562ee2f29092b1731c5423958b7a99a0f32c5acb2f02ba3382b91cd990bd25c8aa10d421097639228f1c0e123c54b9e11592e701c2113ac59c09d0a1962c6354912ca9331cc42089498a643158c3b09351304a4c82a1bd4370e75599ea8f8620a3a31d84a03855d2cce60948e857c9b04a5f22c57c5ad0b422c5ac52c0890aae6292c56d6ad1c71470e8e18e0521b95ea6bd397a9225562ae1418322b153463c05b98a78abe189ac52d33309ce1a54be750d1ad4e385c9a3813f02964342c51c28327b1628621f8fb4b13f385c24b96a5055a493ac4ec1dd2791626e04d8097067d5b0e04d80972d860cf2c4cd3e3231e5cfa4e0c14913815feebfd8b5c82bf10d40af83deb12f2d3c2ec8c44a38b471437f5569aad22d4aa9ec429029254f2c4ac0c701a60e42c49d6a72d4a59f498b5891ad4e125c98b94bd2cf9623eb1284e6a3071a9c8c1588d8e9e4952c45c6890ca1609ec1383ccb1135a641418bb2ab0b56145cf58879532168454b58858e461cec4528807073a10bc1ef81832d01620e182966ab103385c9a3987f82a2050c868587d9c2e4d1c0a881432d4e4342c3dd441205255da9c2d38512254d9623a813326c961e690295a2b0ef1a248c458758aae1882757c6bf1d5d0d6e1ad82d0b0e361c45c058738d4e13a2c38c5db1a7956962ed8d96a78700a425943a782e605d409495a4804b5b140a98025074e4f0ac37c1dd1c192676141899c8c6b4d1cb5386351c2d612e2368580b04f1c5cc25438d88520e32735c0f9304d03060738e6a8017030400552b781ee4ada123c0f7048d000e0778002b0db1a6432b55cb8d4e572a46cc63d11b15d9611181c8ae7f1574289559583365d92965c10b25953a460488e9087df0fbcaca57178e4e5c5ab11c11b2c451db6033876cada7145cb69539d882a06928dac069273903c607891b48f270d2c3c9424b81de092a436c21110d924ce02189328f430db4b9f40bf83161e82005c0bf00155bae07a96eaa59f082c96756dfaba65b7a123c20b048d471eb5391c6b0d758840b998698af2161ac33c4770c5a1912bfcd7f916b5615e2d69856a4db1c3c93658658c023c0a7bcc0ad1ef1618ea7a94cc897f42bc72f84bf21510e9e38b83a68b8b4f0c2e2815530c31c5ca7a8f6caa331c3ca8c55fd8aba4ea4afe585fa752294ac2ec7170af215dc6fb83ceb0b7176c928585989021602c2bc5a115ed259e04789668047031c06882630045615666c85d719bd614e24294ccb0a3175c2ed8ba6aa231c5ca88984ab09f2cfc2ec8be296272a642ec8b12b09b53346fb83d2b0970e94a6697331ed90e9e1d283a7077a5ccca888036b0930ddc9075847887e5dfa249c07d0a2e4a8a240c49309025334a9a5845858a0bec17f828106b2021c1c8456f8ade2272b92c74f067150a60b996210af2160a5d8cbb10bb236b2788d4290926120414f8f10a8e3111c12f822c924f19ec33c84d1124d4a2e9459470a3bb10a405791dca0735c942f19038afeb5fd4be344e98ab2122c92f85132c4a13a2c21c49309023db2247c0b1091d053e21392df07a6053c7b65841884e23847b683ccb07f34242d28aea82cf059c44e4a278e72289ac1ec1990b0560ee38e8756b073082cb8c5837823e5b92c18d3e70c4160be0678390849b093410054038c62500c23194a0b0530a9c5d958118af25f32c07cddf0286120abf4c5770b015f5e2bd85ceaf9f589428557cd85520a6401b566d949659b231ac6350c6e5332bd0c42726a5) (ReplayFast.packedGroup 6 0x199438c944709d21c6c34085a3174617646c9468195462bcc5818b27121206ccac044e98e3a1cec45388110b4216b456b966b15cd0f4e2c097110e1e446c3588680879f52bcc3143c98b061c3ca8d43bf80a6161a1c7ce75269e37ba153c0230822103c2d4427ba706597437c420f8daa4712013c8c127e200d45084023841e009cc2f8023041e0534213827b27325cdc0d2427b841e0534879420f854e122c013827b041e4ea4879420f8046009c13d82a7084e1d3c1e7820f07a643ca153c58904f713a42458027234e008c274874f004e0a9c1e4805b071e09ec78280230e9e009c15383c909d2016c1c7827b077e109421380d700b6233c01a855d31525acc6e748cf828a016c39b8469275200da1c7c69b28ca5b6c04582aa84f713a402d8023077e009c3a781450afe09ec87e808b018e0e3c4e586fe84f713a401180d700b60f241538027084a109c3a788cf2db60aac181930b016e00d486f827b2d66220cb2f86b6919f008c2138425054e13a41e48027119e249c37486f529320be2493c0d71b9e2304b9192d0919f0f4cc294885aade16b482044e989d2008c0138425313113a6011842702aa10943a7802707920f3cb6d80b7028a0a9c27493090116437c1818e312cbe144a1e7c0270d4e1a942d443cda6422212153c0230e9e1094013868f0c721b4490e971b06c2249a152c0530115083e02990fd283a022a0e5c21b2561009e013848b054d009e15380230e9e009c354874c804f008c0e583c9004d072e7b681cb054e008c213874f079a0a9410784e30112021c35643cd83960a9c0118425084e0f341e746adb04a096c31343cf80460efc7b68425084e05540a2858119361c4c35643cd907e5c9a1d2c1550799072e0e58026854b42fc1e7420f804610941d24027804e161c14b82a50901072e01183c9077e3db415384b9088e10942138155029a16044ca825f2c421c4c2bb84810396083c41f80871c86233c9a894ff0a21233e2fb825f09c63f54c6088cf0b4a5612721d56f11aa1694820420f888e083c2fb82bf21964104a7984b71fae3d7c7d08e5d01de60ac77f4c9b9936390a9a8d2990d6e0d8417d52ed8c82326a7b6d2b91eda4bb414b82a5249d4bb67b68026a53356d41c84f6d804610941e482a70d2a0efc31c9845257214d4a6646ada1965dac3569350874b0f3c38a83a51c876104ada8f6c9c5b4a64aa14a539c86160a153c023054e0f244d5c297054a51c2153d2ed1c5a0a9c52989ab00461094213874f029a3c143a4870d2b1a4fdc819910929f956363a786270c4614bcac3c5032ed5550e85384c51cad54eeac69030935726ac0134f6d9eda607417c49ab854e26ac01154618a6a00da9a8c6b706c24d4417c46ad8d5a53fc7b649ab8e9e51842c042a793560a9aa7fc6b129c35c1c16082809357294c4d584970d5526ae5298e2d0046109485f83cf02aa05347829309055626aca4cd0df2e5542fe01184250e2a0e94c2080cd2b6a42fcc0e82fa854f008c013814d028a05545298425054e1aac98490df1c6232ac04589aaa5db4c6c1e74f058e9e05348918f04804f009c1e75299899612f472c4a53a572294c879d85d0b05294e011874f084e109471683bf07924ae45298155293258ec16281552572294c31c90f30afe4bb4982944709f2140c30f920b0c4d43ce879929905f1526631c92b914964bb435b8361062656cc0669542a5db19c433293089c5b008c9768e2ca8e312042c152eda7460a9414b83c92a6938b671683cf2746544292dc26120e5447e97685109c5b447c0118425084e05340aa81452c424e8c223867324b64c249de9471107e4efc04582f50a1e32aca6f84ff2f6e38b2a38c25f05f20afca3f95b5072243cca6f810d1c063f546e78b08a77b485c46a85a320814d46ada90f2a53320fc9df8512a4b7437c7948e3106d240ca88fc0230e9e52640a685a8a1e751fc1c8810d0a2539f6928921711aa39f46514c9b8ce6326c04d8e30a19703840679033072209dc17c50c1a77a15ec2e84f5b9f9e060c7ad50bf93d2561c17d4f6d995627a4b44836905f13c169df86269d931c5cc5c4e338d264162153c2a72e01366e31f8535ac0a14d2011c0231c6643cc0114cab819a033c36e4c9b8ce61abc069911e942318fcac949e986be0e424d5d2990dba60bc79d48f78e521d5cbc988bc91ab32ac21f8c9b19dd140628090c1098242fa280c4c7097a432a239c50108e50f2e35590ba87831a3c84586d108910d6e6928dc31ab655746e042ab86060d6c17f40db8d7640b435a40238046053406d407fac42072c2fb9470804701fc1e58297054a008c1e692e301aa034406d829f07820aac043825b0c0261d21e6ca4b30b10aae223925b0136025c06380d101a64e6412d82ab26a2410446a839113d10f06011807f01b60f2c15282970d2a1aa417783c10e6e0f34240985925c61604c2c84dd01a20354478c6010c41120638996b914950f369f383cd0902031c068825a879b5384a9d402380fe0f2c4788297054a23dc1e683af004626aa4f4d05520d60c6476f49cb8ce61b44ab849aba99a292cbbe48f1879623c417782a5052e111c4e58a4b0aea420c4d596aa9397111c03f83cb053e097c47888f7079a0bbc173883f052e284404c908324a23cf44d58ec913d20ddc4e54a11aefa533247bc7170782)))) (q (q (ReplayFast.packedGroup 6 0x2c0c2ec8d4f267a351214fc02f00fe1d84b00802f00fe5e841e0829f16c632c465981d708ea1764ba08cac853f008c017807f081e5e841e0829f07a216945c08023081e00bc03f83c1053e5e841e895532c7e06b4b3583050b4a06ccba88d3a87a32a545698aff0bb24e4457c8b9111490a7ebd08cf519ee075c23a93532fa6056e1e2935c80ff00bc03f829f071613a40ad83bd016a616a0adc02f00fe598418283150046104436f840f07a2159468f8ce114da355c5978a710e5243841ce920310262064408880b11862084b0583df22c646bc22a835502b614a4b8c45658046103c017807f2cc20c141e885650e3a189433285a5199243841ce88131022202c41083df03061152332c71d15b647cc87046258046103cc1f456599e632bc20dc71d23e659aa1e8c02308220f44017807f2cc20c141c5829f09d2103c20d80b52f82159411f84551042207c40890ef2cd65d2c668456595462b847d397ba883732dc67c87292cd6206446195fb0eb21d5c1e98d4e87a301fc0179661004610441c585a701ae1a9c2ac86fd0d62497a1ded59b2db90e9608c886c86b754146a340d9860a06b4ba8407fab8600bc03f9873051e008c20880d928f50a3e27f967281b3008c20880d7081e59ba03fc02f0046103c347921d2cca1b4495c908b0d1a0d8427c84ff0ab215943a78a852bd24e04071807f07a101c641f850e805f60a406c80710046104420783a5005e12e41d7828f167235846758d2b06b6570c5dd435b8bb208dc90c8db8851f55bc20d835b077a189439286c11f6a18acb0688bb117a22fc43d887d0eea50bc330865f29a2012c13484eb051e1f3c419462599d2309c1ce8377241e504c410881f10222e4420e85bb1b6d0ef66948bed0d823ed489994d086b70d6c69283bd1849106e6af8d5b196e2ff467c86c11f6a58341ce88bb117e20443ba949d08350ef649188c2874b036403880230c4a00be14f8425279a00bc78883bd02aa0e943398f2f061e5382312c02301b21c7420786650cde19d431296ed272250d40eb9207114e22bc23a8811104e26f422980f525d619ecb35935b03aa2da233dcaf1046e2dea33acb010b4a350a337c73b114a43bc7da8ca103ae11d44de97410775199638e8ca30cca2cd46938ce7310a3572332c6650e7622bc413845306ee2ad45eb988517d1199657f85a51a8118fe36591928c4b10c421b8ca4884f0334655827e87a7177c35f89f2879f016c02a972687970f2c0c681831bf50f2e70981851e6d036606c936700e10e0e0869298854f4a6417e40d982a6008c1e283bd078e01c4208838309160a9c2858513257213f441f80d929990e0e011841107060f141538070870701c4245978f00e10a9e2ab98be853743bca6040eb9cbe06047b04071854e03ac2138023081e01c49fa82eb02a608040ff83d1049e095c99c808b00a64f42038c023082201c420783cf137a03ae011841100e21aac20783af0536035c1c193f505e20bac16f844701d6014ca9f8885011642bc8038edf20d640ac65582692cd201841e540eb888e0f4c8038f1f1dbe41ac81590a900920c740758269051e1f343c581e101410f4e9ae83ba8707008c208807101ae0e0c20783cf81ae111c442953f13b10e0e1c1829b0046104403882a7079e14142a98ddd2ed50f3e35596c48707008c20880d70046104403886648537008c2088071081e0f1c1de83c507064fd402790bd0116031c06b829b0afe4f34339957085371aac14d85008707008c1e283c7082201c4355838305b2437c1e780552d46035c05b970f19565b1428386b8879f437c35580d707a6016c9e683cf1106140c97686ba879f230493c86b88707008c1e3841100e21aac17e83cf012e51fc1948383206618fc32094cc879f008c20880710d560f1c17e83c50c4a00bc1e746658d560f4a312c6ab01ae0f4c02d93cd24a64bb4b599299021a220a1e9c511118224f2038c2a70046103c03882f727ea0bac16f83d3084e054c10083d104ae1c4438a808b004252821e9c02300e20b7c17582f1081e0bdc15393f507a613a6212834087a70f4c27487110c7214d4a5044e9a7ea0f443a784e900a643f404581030c4a5ecca8f44e98c7254642c343d3809e448c85e808b01964d0c1e9857f0c424d14a8f43d3819e032c4ca88f080e3570c03843c98a7a1802164c5092206080206cc639058a1caa038c3d32636008c20882a707a6035c03880d909d2134431c858307921c3c28182d3059219dc9f783d1084a0d8495d44e989d2008a1ddc3bb24a113a62c183c911061c3c38b82d325c25efc1e840d98c72161c387857729420b1416982c901b2109495c853306c2493c25786b72576017c2828a1c87a718e4011841101ae01c41e383bd078a05540a283d30afe1c6427488830a12199495c83cf867e0c3c1e746658cde199417e466f8c720b141b0867520521af2332c6f10cf513a688d866f26090f4e01183bd0822035c0388e67127a1604296870f25c10eee2ec83bb086e10fcbe943bba43e32b2038c02305c20bb4208840f07a6035c03883bb0b0615e42bb87130e1e01c421294290b1245bc24c8447148e4ae435f803705020c14274956f289e19942d18efb1b4e35140c4890c8ccb549c34043d380460b84176840f08220ef41e280d702aa18e495c83cf05020c1418783d30afe) (q (ReplayFast.packedGroup 6 0x3cf4458928f167611540ee890b16922bfe30b8afe96772f745fd89098c72273a458cb3d17a25ea45e747b9838a1c7439d88af104e229c40888a50f7222c4bfa8b3b12125ef421797c4967749445ae94c3167522c640888b103622426626958b177d22c65c88c3e8f7330b461d8c2b30922ef236acb73173a4384bde960b02be0c2408a87b8838b071436a8909169a1b7c18a88b10bb6494445b859d0bc62e72458d181115e209c45387fd077a557c45b90f1076614a4458845308aa03d41a5820b25d60dfc8a487f313be276c42248b199e632bc5c28d47036622c25a6c71d0e7622bc41388a521de229c40897f516ae2d34bdd95c719652d5e63d83bd186a2d64baa8c46969b49445a695fb16ad242639c86d509fe599438e873b114e21ec2ba9741264e4d1423a82250e6e590448443d3a35e0f4c78946d5838a1d8438e83ad0aba1cec36a8def0e3a1cec45290ef075a37dc8cc86bf294a23548784df78e3a1cec4578827114a43bc45388110ffa15743b08ddd2506352c9a58cf09bbb377465646d5915e209c45290ef114e204436a97f5250630aca6e8c309bdf15743b086d12099377664e97a916cd1b564578827114a43bc619928318a90eb69d4855d0ec213fc3a891370a1e015c0568335065e1bfcba883ad03861b520e2c71d079a1cec45381c519d215d499b85df1e7a22da0e2c87b26d20714a3b43cd8ec25b620e2c57509fe5d040e2847500620f343224d27905248fa675c6bf260933a667485d70bb22d1a674cc170bb62d12668c63919c11a362ba8cd10d1a5d02670c57519a3511c99b86bf2af1273e8c088a710224eacb3586bf139d32ce11d9206996317945ce4ca593865ee443c4c9b80b24a140ab4a2994520f7a5ebd0ef100e5c5a5d8c8a7115e1ff440888272f512da61828b689753230c8d74b698d7e59e259bc63921b92cd68a484312b5d2cbe182957295ff5a641ca95572b4654cc21b8f1322621b1c10a945b2d01100e201936929692b863159494946310a4518401187b2004256bc57729e92b4e01192ee936f02444db4131aa2604c213cc02304f12ac60329622849b4eb412648f380aa23ca3b6c0470ed91eb607b87ac950b1174b6948ed80aa23b2538c0e1304500461a9801094db204494d43a58a520e92527d3b12859291e1a5954a947b4b8c2ba90dc943b52dca1d4a11a0525f5a406c0e110192806166840093b31c4cc3f85869397160caff927a935715d44d549098aea2424b5f48ff803a054447f49bdb0d205c22ffc5ff2b7214f437f49abadbe1432493c2291c29248ec4385ad0b4a2e3a48dcc4b0c2e30fa484d2f90a1920ce41985a7297523c6bda8d6b0b4a2c3a467c4ff288e5dac29e80df1479221690a92bc90df235490b84a7194520ce63885a118c91f3e12882590da919ee10d81768ccb14c4468463584d259a403046258ea2080412a8762815302a48cd4565861e5cd2274ce1b0a250a06140871889033cc40388a8b0c4d0a061408a4a882318e45234403880616ac2ce8aac88072ac42d28c0c82ab3ec47a181811c4d00bec2897ee804700bc20183a30aca008a0a2c0cd0ad1008e01780232c6e13a4011802f0e664e541d18411274618940a28155029a1202312c023005e4e5427493a3082243ca274c02f2a92008a14bcbb10bb6175c5d440719e62143a011d5c3005e4b5427498730746100c3e7814502aa053401186250cf619cc01a829705860a0448d93090e9e01c433286f50a6a16a2274c7cf005e100c96a814d028a055431292ed0cf60a5c31a84e88f9f00bc20189ab2691126e24d86548f9b5564bc6466f818e022a011c0230aea4b8c0a69827028a37dc33744818ce6565c38c82c309011cae16182c7308111ce23980368dd70c1490146bd807a5b32346c62926591a06376850e8cf7189433a44738af611ca038c6b10dd61ba403882f88cdf4d240a281550ce60e8c96f8575304e53341618281062219bcacf83f704524bf470a46758ce651820b6d51f0c0229fc0b6466fa46a575c2e846658dfe4efc17c462581a25af4b5c81712bc115ceb06961510cd159639a82cb0c721c64acb814d2572617229ac61f2a3e1ab2274d349029a05541d18535299a0b0cacb8a4f263d112632284752be5103eabf86b6879b18a406d43c58c5619821e1c53d2ed50f0636094d08777623c285429f8bb22dea0d8d7bd01b243820adc6a7089101fe2ae943327bd00bec14815b005e4d8403f415b836200bc03f8023082255bcbd08ca10782328c0eb847526a6056c1dd41b180fe00bc9b0807f005e5e841e6829f0046104427481b1194e2dac11b84550bb2207c66d90ef2a4e54941e9875883630f3414f802309d200bc03f84470822103c0d88b4b26a60f0c1e2839d0aca08bc9f585df1e26450c45d88c302f620444138a0d1e191596394880f2cb654942dd85df0d7e27cc5d541b1873a1ca4301823708aa203cb2d95251042208c40f915d036206cc294887b1022202c877966b2efe0c142f8870310de3684322969d08be15ca207cb7d046e596ca9185df0d7e17644f98d16879b01fc01797a10046103c20884e9053e01fc223802f26a60f145798ae11546176459383c1166e5ab41e69219163a12cc06b81dd094e3c6a274c02f00fe280414f43d186da522a14fc07f005e5e8414f802308222e3467c8cb7081e) (ReplayFast.packedGroup 6 0x539c5378b050ea64f1a03ad4f31ca23b4c7e6807491ff0b0c16582e305ba0b5c489805f0cca144c02a908c8ccb097c2d487331d3a199202fc2d705c60b0c48e88ff00bd247616188e7893254d213fc5a904fe4eea33ac74f1fda07fc10c962884ff09fc165871305ba0b8c1638f368ccb17dc1ea8499123a044408f8121057e273ca798e5120c640044738f5887e314c436e427f8586390c16597730966097c355873305c60b1c74e86650bee1b7433a85810b0609fc946923507e2523c28182bf29e6373c7e68a9680bf017c92750cbacd21bca85fd1df07713f96041953505863f7e759858296672ccc55c4eb38e1e3aca7e1c031003a0aba658c06704d9161604588b50b09195632a98148c6f3f7c7f286e11f850d3631b90a90b0109b6136834d0fbd19562f18cb08c6f18dc14e8654a1531c4c7e88a4aa0b70864bb0504da4260cea814c735265d1d1e399875f0e8d3ec6b12965d2a7e142a7d3c75f303d3e76399978293171a644c5935923725dc26efd465237247c46ef4f6f8c6661dc319849721a252f41548a4b249e29d48f84f6d8e6a1a24165940325853c1656b8bb330224c5a33ac361058e1ccc2b090331e0a5784aff8583023e19d264bc735192d3d7e46191fc8aab30b4a6843ab8e2e0ea41d595ff0b0615540ab4f439d7e00a2332c0cf09f2199413f4f37a0661cac796d38105f13c7eaa387588f6f0ea43db4f11a2ae390a468c0cf09f2154c4684ee79dce37b2786d367079e100a782d3950e261cac7624eff87520b0c88e939730013b9e9a281c125d93b5635f865e9d8b1ccc759c7132a61249ead889271bb911ce9ae8151028619cc2394e9d8aea37b499b93450e2a56c48ac83fa9ceb13f4a2e4e4395ae3dbc24c81510b11389e00e95ff0e2e56aa70dc62b2ed92fee39a82cb17f5380e88d8e030a21384e8ec942e93d332ac4f44df7a7f616023dbc2950f6d37b699b94472e264d14a6f82251d0137762ba850c99d71afca2440db89fe44dc9e880db003e5c3a659c4f904fd325ea00811f2b5530fe2dd943a985b1afc4e34c2b819e156cc5e4bfb8d1e585a29bce310d7614dc8724b91ad1a13aa47fc0b3249d02be05788fe96f702045bd4141828261ea5c2c2cd2b552dee059814b0932017a53ac4851bd213f46f6491d949600dc48e84851bd213f49c18ec88f2762dc24284fd065a144227bd5f109ee038a2b2c09b2fbd158601883a9058656aa2aad7472119100e8b6980d26cd0996011848b22da4d9cb9398a52f6105860d78265016a10a418a81610dbe073c39c80230716477424a830d088e100c2ac85550ac24a4412684170116394c8328ed521060d242b2424d829209322b2c03914e9100e1328161035e0e2c48984950c8655dc27c84fd0d621bf43538ec505da0bbc6e78a2684cb058413285590c86289c2ae802316f509960b08265035e4d4c9f181f5849e095c0fa42658046100a03ed22700f9083e3fe88110f7107d63a781f50a1e027427c820e82c32e140d7856500462e440b08643170a155c132416180462e440b0864304cb289c2d685a12aaa4da45614161835e51e439c80231722105c5c28603039e12e4245917522da4d9ca1495f32e4e2d8c28587130af207ac0f884f92532188430080dd040608ac7218fc520fe3e547a9905b030603dc048811900ca5d143c987c5210a1eac36e8ad304ca05825d4c507044a2ea25e8d61f210515962148ad717a2440ca20957728f202747b782950c8215925e8cad708523a745058b3b02863dbc9098bcf861e26e25d4c50f0d6a1aec0558e8097232e445c281af04aa2ea495c863902924554a89870f2cfa0b14a50967f2562299411490d303f52ea65c281af04aa05248aa85890e262ea42a995869753189c3108fed0a0e0f0a5c8d4e5035d0f0e1e186b4970b008c5c24b8b89fa00da5c2c1af08061ce43b190f88807100c0d7953d035e190ca728a2716f720cc2d085a726d230320a7d5f328ba13f40a74b638ab645f25b0cad71edd2d5e13882f8969b13e4298850a96930c3424a4b3b82a2540a57fca4b1239273e4e78f9d1e59273e10682111eb1242e17b84e492134fd428848b186d61ada3dcd12b2a0228e20d7c023035d1b56759865d1dcd1a36857865d2055071687093a52c1506c60d8944710321afc5d441af838a1ee418a88b10d1a1c8c947873b115e209c36a989d0e461cec45388a5100e4a3c0999699050e0a3448488111d4a1ff49d783950e4610fc4e7966b23ee52fc1ef8629061206bc44e8ab10fc124262ec916f19e11b56391873b115e209c452880721de229c408928f072a0c5492894bf1212242c0d890e12f7a221c31594230b7a1b52485cb7b122e2bfa484c7230e7622948778b6d12122e2a346c8b128a6242c3468b3b2fca2cf65d8918096771a34408925116c22d9c45b85bb1471246ea2b912a8d1b21ec346490b992e2d8c8c09141114e22bc09985d90ffa2044413916f1bb922c63dc8315038a1c7439d88a7114a22bc40890ef100e209c458890b1236625c87097bd085e582c1ce915d08aa114c033826d069a03d43ef81d516ba1b1c8d7491b89fe06c4626955719d6246a485cc3f2f8e5fd44e781ad2e9d22c638e873b114a43bc6168c2b086250ec87885df0d7e27ccbf147b9838a1c7439d88a7114a22bc3fe881121de201c41387b926d2))) (q (ReplayFast.packedGroup 6 0x11ce34c980e87d3008c64943e5aade058465043c5a57255fa1b4c36921be40ca19bc945139d06062ac925f09165d5a0aacc5719120ddc5e340eb8e3a008c16c82df05a60b84158873b115a21d450d840907ca0fa416180eb262a055462c83c50d7e1b0462e86fb0ec2315c2eb8c5512fe075a0aac0230e3a1cec4568875262a055456488d72b7a0f1424f86bf0d822b3437d8761158e075c2ed84750bae2a3c2398ac482ab008c38e873b115a21d4457882702aa56840c083c50d7e1b0462686fb0ec216ac62341818e3a1cec45788272b424c5462440eb8046316c0758aca82ab08bc0c0823f046e05547a883371cbd03ae0118c4b2fd610c40754a1ba62a1c7439d88a5100e0ac40b08c59186e582c6244a17803e595a4a2c4cd098a42aa173c94505ea0b6c1739003204629a485249459caa197472982dd1c511a0e2da85f68ca700dc71c954082a305445254413845637820a3cd371436104c0a38d8921e21afc4fe80230ca5104e0a38d8908262e6401186828d2f45448954413828e36248c088a521de2e3c8bd85df0bb256dc6ba41478d2e35f40a38b0f1a6e251468241479a6e2e3c34b8d7d002a47f4461882711761ff46308cc317fe2e6450b8d83028e31ac9c7936b180d051e5ff8b99145e051ca88841298c300545ff8b99080a31ac34b8d7d171e285c6c191fd117621eca46964d2a7a11d46c38ef7180d2ffea8786979a6e1d7c34b93db19851a5e00a8d050ebe1a5c2ef85e90c46187c9ea8d748d2f2ffc5cc8f131186421434b4bff8ebe2e3c682954919860e7400a8d3717ae49545874bd782ba4e9c8a1880b0bbe208c8764b8f9a0a10c469b4a1b8862341250bd75d0d2e00546828d37088e330c21f839d142e2c3c50d8bd70ff6207c8a795a1026608bc0d2815914ca5e248a18f951afa177c0e88f391731285e34b8a171a090f7639483dd2ad6458a529c395086e53a250bca1b072e285c3af95491986005421f93a710121ff48a7813314a5285e6be8397142e330c00a843f2989286e20580151986008c6358415161e057434f8d37236e0a0c98a4a17aa9235f469b8945847e00543b5d3752e951a5e0118c6a8d07360c6359369180e1a0c1418ff71a091a0e39c89b90ca70c14aee40158d06005469645dda6761a5c9bf85032585005600a8cfa8b7b1cec45387fd077204cc9a64015802a3a6c1cb84310b7a43dc3ab82831176230c4088827210a55cc9078b8f060a0db418b88b317fd16f62de8d67002a35a435f86c11ad618cc4fe83052ac20a0cbaf91491ad916f600a8d691436285c74d8cfb1a5a18c46b685bd1ad61d742ee828921ee28ac35f836d23b5177600a8d691d3633ec69685bd1ad6194c5ff45bd88620e5c3158fb523a65de445d88c30c2621ec3fe8811113a4214322912b2f4e045c22f85bd0ed61772329ca17143600546b48e9b19f634b43188d6d272a5adc65c86bf22a646bc14188bb118620444139085260e10a45c7463188625fac8a4936921e222dc3b980f504160d44360931288374edc4a240159a5a194c00a979f197100567b68d6b0c62359c20d86bf0cb2286c50b80150d07008c6304015a35e230c41388bd101622ec3fe843722a60e548a795a308a61154143828d226248141038ec302260dcc3d480150ed1194e7b68d6b0ca60c5420d86bf1436285c6b6871d26ee43c47df873b0692085c45687750dc61a0c8ca4f6d8da2106a341c43119f5194e3188d6708361afc5ff802318c20a243298cb922a634b2329cbff004631843188d6726d25e7c6b646319eda57645ff86831ad634b465c86890c62194c1bb802318c20a0ca22441ba1ca35b40118c6121e62ffc20d93691acd106ea4d89fd21ca35b465c8cfb060a106a879d5d921ca35b4513873505961042872c6391c66446c982506fb06641ba869d64d0d26434a500c7170e1e2802869c70f2276097c3a2874f27b9432e617828917a519be00d866ea11b07cc2155085904e201440c97a8a0c734e46bb8c6d1736341c0d98fa4a0b734e42188d06855b5794628429d855a0a7401b50158bca503a800c70d0e2a578caf04feda082420a7e6c65d0a4e4ff27dbc069012a147c3cb4f59868e1bca5d7c179175e5dd411c8d529d97089c4634e5197f60582726d27d166d38267268e510b86382270ec183030a3872002d0171c8e41ec7658005210924f673392db12793cde1388023055d384e709906c965f1c1c59787029df708bcad04a71a54e29c49c04c3d851230f277bc289257d3b4e95984ae9d8b0524c468255040130f60118c3c9d7f155c77c4e9d8cd64e0a722d1550e1e1d2a713c5171141376e4148e008a4b1e9c8d685970a4a5b2c1214dd9807e01dc44680ef1f6d2beeab28cab202a1b7256dcef715b605fc0c48df295b73bdc6ec8dda94df2b6c21b8afa93074fb44c14a55861a0cfa4e7ce590982396a48ec5a311a923fe52a84b52cba60c2332cefb031605fc6fd450d8402416c0ff41819ea211440c08e4487f755948394075868e432a02fc05f00ea16a402f87330ac21ccc7138e4304ff3afc0ab8e39270d01d62d48ec50b05017e02f93950b51017e13f85a927760b2c2d48733058e0b0c17182dd05ae244c02f8ebf0966199447f98172b72231c03a80551c72112c1fd4075918e244c12f831506820cec288921127ca1ac4b8f850d00ea) (q (ReplayFast.packedGroup 6 0x71c7be44ab81ca032c4e980a3287212aa196c0fd1f6603fc80980fb1c52006480f901b0a3201a43cf80e5007e4c0c03b86590ef61e143bf882910a60cb436f86e1204a4aa480b82092dd2149e006900d0d624072196c019203e03f47d980ff20261464034879f01ca152c2a7901d0c0637c47be8091040a436cc02852684eb03fc180406b8032407c810860b204201ac80d832d1d5609d47d984ad820631aa13ac08f00d2006480f851b0f3e039435e82750032407c28d879f095a38a40829013068a403465c884f109a20ec42386b1203a11847bf937309ea165c7be85b5039a3d12256c019203e146c3cf80e52e0600e43cf877f2df109d681282752026041471481091f6601a43cf8019203e032c3b884ad113e213c3bf962f02f21eb4bad44ad84ea404c0848fb3020a38a400c901f0a361e7c07286c52e061e7c065883b0efe12b4b178f4502f21eb60c38c368ee33ecc0478019203e146c3cf80e50d7b4b3c91f4275811e01a400c901f0a361e7c072834b0dc239ac3d6884d10963ecc3c48845280a473c0818215202e3df47148f45007209d2196c06b203601a4810879f0032407c07f80fd20263ecc624901d012a0cb4812834b0dc21eb2196c0fb1c52006480f90210f3e1af419690188d7b146cb7e432da03a025407e8fb3041603fc80980fb1c5201a400c901f0f3e0cb480683450ee231843d6432d80ae407407f80fb1c52006480f8c930d7a0cb493a8f368d7b38a435e8fe69927006480f851b0f3e03943bd8785235a214c917854f18c3196436f8caa989331243c288530f3e006480f851b1925312607d8e290032312480f406b8032407c810851b00d6330c80e8c611d5603ec7148cb9109e1dfc624c50718913186810806b198640746308e29020a404c1a583450a4f149c8124d058efe5822661c019203e146c3cf8cb9109e21343bf88470f12330c80980ff021204147558fb31c5200e4b7c4cc38f3e006480f83490696405c6618eab1a0a4064b048cfb1c5134167008f330b6a170c0e797651ef933ee067846309aa12ba661c0fb1c52408c8128019203e5b84624c079203101ae00c901f2042146c0358eab01f603f465c8e291f66006480f879f01ca06346244cb98f3e006480f8c9381ca1522624c063109e212c3bf92cf000201da035c019203e408428d879f18923ecc081806b1c5131ae7148c618072006480f851b0f3e3d9a624d0210416023c00c901f0a361e7c0729107045e1e7c00c80631c52021c3108a1e8f3f006480f80cf0972131c26090192e0a406a255cf0f046317fc80e40198202041c7558e2904624af400c9025020e38a437684aa8f074e347be46ed8996131480c90232dc2406a255c231003240940838e2902023aac08690130ace12aa2ffc1cf03a63df4090879e8b973c8c7be4567a6220c64293c6b1201912ae80e84ab0a4e406a255c77b235a006481281071c52018c0808eab011e042c7d9810d2026032c28f8f7f09565bac2c78659202e408495486ed0ace17fa293c019204a041c08683010dd219ac6554231820e38a4085818d1f65006600c9019021a404c1a581071c52018c0808eab0072023c0858fb301ca132cb7c877b04624084294820b108908c6072810702023aac0858fb300324064714803909965be43be878904624b1c7be42318efa1e243bd810d20260d2c0838e2900c604047558039011e042c7d980e504625bac4229017040e3d1413ac1270146073c9c64231819603340638523203a172c798912880330434809834b020e38a403181011d5600e4047810b1f660394268901b0a4e1314b7c877b0efa1e0cb7588450f121fe480b8205040e3df47a280191fce1f6418e82308033041c0858019035656c200cc127020e042c06580c71c4a0fbc1f9914508d209d400c4c37918e3c3a613c503203905be7d98e292eb6061c0b78f0e94f313fc21f8a790d7e27cc35c85df060a458c906966a980f13fca2383c32ed6174c298979b0ea12ee65dc931487a351141e8915297ff1cb421b86c128212ee627f8a70890f02d49e8857d09fe511c79786b90e261c54386830d268a121c8a28340975f07fc1829224973310a48c097eb0862229c457822f1022209c937845306da06b4bfb8494884344ac3fd91e7072e10a44dc8913060a0db42109037035a08bc937442f885e25aa2bec1c10afa4d125c7c7332ac52c3e11495b8951f10c44b54a798e5210fc3ab88bb102259ac06c91f694d30a0c4d34a2f8a0e1752516cbaf30a9286ea02923e890f55dc53c85ce853b273c0a184870c663f44b53829d179e00da243c4871ce9273eb53989e933b5a94854931683ab0754694496b92d604cc89587fb0ffa479c4108a2d253525ae05a8429141607fc1179806928b0964c5343e9a25626748fd41d583aa0fa234cc575160d07566af8431075e1a641b6894523f6558440087fb060a21cc87781d5092a309c1bb8dc50e0657e43238dc0928b1a641d78d5f128a25ac613954506ee3704afc8dc492d725ac34c4945875e075234cc3af1abe10c42298a2b10421ff4408912b253604cc182828303aa26e4aa28e171b8107566af843119262ee484288c30d3244aca6b87fb23ce075451c46998266369478f85e922de36da2d5c431016a16ac41087fd102244ac8d18a388b575684907822f06da49bc48981ad2f59) (ReplayFast.packedGroup 6 0x43fa003c0070ef900f601e8fb300a238a4a28818b1e423c3a028c051203e05e40728f0f277e138c811413d82ae03fe092858081cb014480f817921fa379a052d36727e901460bc8003014a00f47d980e504b60294028817901fe4fd4132883e81ff00f47d9821b01fd0396052803d1f6605e412f40a580a200f47d981f11e1e0294028803d1f6607c478780e502fe3d12094c069000622d417790191fce116c02492b5107220b48d0876908fe0a1c09e40e580a205e49fa803d1f66086c0f880971fca05d2028c0e500a203fea288e2880a3014480c81790006014c96b40e582f200f47d9821b02ea3acca6940a5831638a203cc8b52045014675580ed02f2000c02884b90976132480d8e2920460bbc04582f51fce0084809831d1e8237f43c790250ff20d2c15d40519d5611d429f8051014a62cc7148045007a3ecc03580791ece1df43c485db1e6502960288e2920263aac682878b1092213c44492390632149c81240519d56039401080511fce408c02280a505ea404c7a0878b0f2220bc4299239204a37f4275901a81cb3aac0bc80030116408c052c4db106e406a035c51d0a3640948179020807b01ac01e81891e1d00f60bc818d1c52000c027808b0916047c0bc8ecb2cc605ca00cc5811d665362003c82d09d5000e06380cb000e1c440528fb304623aac07d8e29007a073c0018179030e05bc78783a300aa09fa001c2311d5603ec714806301fe404c0019021014a3ecc1058019203e183c094851b000e1e7c07280cb24421dec3c087850f8e214c99c8249113e3df41b991ce807b08c401e8eaa814b001c06780cb019a2a2c0848eab2026029418a8319201a09f418940a5838e1e2c06580cd019e2a2c75581031c5200e407280a4838f071c78780cb019a033c5458eab020638a43cf877f031658ba0e3c129000640848b88f7d0422001c0e38273019603340678a8b1d56023c0818e29007204248098019203e000c810851b0f3e5824916877d068a1e248068313062a22220e3c0cb019a033c5458eab020638a401c810920261e7c0728fe711925822094c003000e1c5c2da85d10252073c00380cb25f104a600c901f0006408430581291f6600f47558003095a4082094c019203e000c810851b000e0394307820b0252405c1f78f45038e17c440e87c9030609120e3c0030b224082094c0032042006480f8129048e1144809810514be38a2094c0032042006480f860f0a361e7c072964a807b006480f80032042001c07280fb01fe03f471490131f66018c307803d07de405c2288349048e1f04a02862113fd00f600c901f0006408407e8fb30c1e03ec0728f452eb65d143e2877f0079000ea8f8995000638a407d8eab000e0cb47d980cb0252073c0e992f91ef904a609480031c52001c1968fb304ea006480f92930f92214c1f981c708c64adc80d43f38032407c094832d1f66001c13a92930f861e240018e2901f63aac07280a284eb0824103901707de3d120e3c0fb1d56001c3888717018e010c0208fe71e1e048ca974129865a3ecc00387150e22032c0bc81830b3e3d12001c32d1f66006480f80cf019601cc1f981291e8a081c30a80032036118c25784d3007a1e043c287c710a63d24234901d038e09d475541c783b6071a234c019203e145c65c40038b26000a094c073065a001c09496e50356001c065812902ee0ea41f79017065a3ecc9f48469039e59cca8f4469841200647b1901e87e70cb400387150e22032c0bc859f2eb50cb600387150e22032c0818e29065a031c06780cd1bc6404c0658a8b1d56040c714879f2c5e1df43c48007019a4c447a0831506323f9c806827306250cb60bc859f28a101ae0c18f44807b38a43cf9220801f21742d74007865a40640038e2904623aac07e8fb3031a006480f861501fe404c031806b0f3e039406580c70a96406c28c85ff204a0d2c3708e6b001e5b444258f45000200ec01e96eb108a38947878fe7202e081408f83f31efa11a48b285c9260117fe1188eab000e38a407e8fb3031a1e7c9108019203e08c475580071c5203f47d9818d0c2a03fc80980e50f021f1c2ff96f1202d17fe06592308a970cb480c80cf08c612bc255c4d320450cb60038e2904623aac07e8fb3031a006480f861501fe404c035879f08ea0cb46ec878510a639ac7139025203a11ac88d92d30cd613ba118c0071c52032c255854b2032031c067806b019a08c47d98de32026001c714879f0032407cb1793110ef61e1418c882910a640348df90250d62003480e454b818e033c03580cd04623ecc6f19013000e38a43cf854b26220c5418e83191fce403402e8f370c9e408a2a7c5172039152e0038e29019612ae0bc9451031630da118c0071c5200e4035879f0032407c30a96f90efa1e143c488530f3e006480f80e50196274c05185491e1e145c11841c78bfe3c3a003c06b0f3e006480f80e5019603ec0818eab1f6618542559019000e073c0ed81d31e1e3df42ff81c7203a16d428b8d271c01001e07d8eab0032407c2559019000e406c08290130f3e3ccc3c888532472409481184db1d3912ae0038cfb2035001e00c901f0a32040c7d980fb1d5601ac3cf80cb256e213c426883b108e1e244e98f0f0956001c25485931e8a064446344ab81f63aac0818fb313a63c3c07280cb014612ac0e781d30b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1334b17878510a61e043e380e70032014430185490a36147428b9021204a4074791809d0ace3df4809965300d63eca03ec03d0a12407c0b78e2901e6133403e824682df142480f846300b6047c04b800300a21354045912303221884b1698910afe3d14ad382731c0a437406b411f88c6016c0288603007a000c018802b0222047c0908f451efa08340b78eab0a12407c0dc827502c61ec442982471c525a5c04542478a12407c028860301e6133402241b9807a12e426a8e2901e609720b7c4630956047c7a281211efa0834092812302220144301803d04ea058c3d5866d0f8a1e04b298fb3224638a4b1784cd203e408c296866680f305bc427403980a2180c01e96ff1119006601e8039203201e480f80191d5607c47d981eb1efa08140288603039e03dc12287c50efe223471487c910a61f04310850b098e152428e90251c3e1ac480b8419201901e601c901900323aac0f88fb303d63df41028051039e180c01e80791c5200fc07782450f8a1dfc265807680f3006475581eb1efa07dc02a81cf00a2000c03c84d9011606447a281190c06141480e85fb2042170c2c8852110d901e601c901900323aac0f58f7d03ee014480d84bd0a0a155c80e85fb2042174c2c789ae80730064755850900323aac0f88fb303d63df410281cf00a2180c01e901f01ee09143e2877f007201e471484c3244101e680f80392036146400c8eab03e23ecc0288603007a073c07b86210982098c7a28191306d00e600c8eab00aa000c01c82bb1c5100e600c8eab03e23ecc0f58f7d040a0144301803d039e407c07b82450f8a1dfc01c9220808b141c2a785488073133480f4019839e011471480191f6600e480f84cd048d00e603c8f7d03da00647d980451c5201440e7803901ce028c2fd878d20421f1c52f407980323ecc0228e290072039c02881cf0c0600f495696528033011400c9019039e01440f2824f1efa01e47908f4480f300f410680790c324084c0d87a90f6a593c2e18c2680f338a40738063011e407c81181b900f2146428b901b203a134c88d41b99c5200e407392c080f3083401e87a70f6621148d881b9068610f41ea8445202d011600c901900a2000c0228fb304aa01e2022c27f203e014400c9019008a000c0e78603007a0c4c80d84c10a32098c7a2819100f1098e10397450b26098c3e0431380b60aee26a8149011509fe00c9019029243f2022c0ed01d2407c7d9825521f90066028801901da039c074901f1c523ecc2ab9122803311d40e782bb1e8a0114714819100310116022803d099609fa15dc045039e0144301803d0626164c2c8901b20420c640f282ba863314e402281cf00a2180c01e8f7d041a046405187870f1a1ecc3e381bb2e8a16d49058fb2862701140e79371039e0144301803d0cda1f1c97a97451efa07947d942bb9f664ab4ba2427fac5e039c1ff4263a35a1e9c254801302c5097628384932039091e07b803d00724b220b7ce29007a48aa028c133007a014480f816f04ba406c1318f4504e609fc71480f3048e118c15d8b09029a05240d48c65172608bc13a85af10b621743d3878125ea58bcb2c8f8503c509d62c882748577097480d824708c6014480f816f0c1609d694f9020848f09fc7148051203e05bc12e901b2032265413a803d111a1e144298e27048d09fe028901f02de097480d82631e8a09cc03291231f6603dc30a82071446408c56b82f51bfa404c8128e6b0a3a0d2c3b7427380ca131c2669019204638a417782f52dc2448c7f39013204a3ecc07c851d06961b8430a820712ce3aac28387af012a4072131c16f00a2407c0018263098e133480c90231c5215fc0c8858484c7014480f816f04ba406c13990210c1600f458481492236098a139d2f1132a449a131d01d20424c9c6b79075283d0976028901f098205bc00a858f0b26098c8108f4502923c841148fb30c2a2e4c4d597ec82df014480f84b902de122c80c899504fe406c27382b304e6097475542b38b26098c0c88f4484ff00f426d8e29111a1e1442982751c4e4074b12866b204a1474450425d8916265480c816f0972014480f803d04ba406c26d8e29111a1e0442e85af04eb18543058fb3204214e488a425d8916406425c8051203e00f424f92b509ce20f442e85af0c2a182c7d990210332087c0f8825c84e74ad40228b9082df05bc028973084c7163c2c99021306e3d120b7d17502dd091e88d901c82df00f42fb816e80a3014480d817395ae5bec81140e5ab060584945405195ae00f40728fb302e640644ca84bd08b65cec02890210aa217e4101822b044a08a41fb8f7d1e8a04642c981630f521ec4416885f08f605842d9417381ca3ecc01e8503203a11840b982311c521314b9d8b0f204108c60c890fc838f13140e341738a06407428f850905663aac0728fb300d2000c7a2859302e6408c0c784c5116a38a20c7cfb31e8a00f409f814903520bbc17a8fe720263d043c587870f565bac97a8783202d05ce2c98461007a5cec7bf9243204220f42da852f0bfa19b411292f51ef9039601e80e50a12122c2818eab203a05cc891818f1c523d140e9c4c50b26071e926962e82e700f400182630432087c70a816fa9e64082072c03d2032265488091711e4240847be8f450b2244848f04051a52e406c25e80150b26163c7a290210452) (ReplayFast.packedGroup 6 0x12e4026901900921174466404d809a406c00c81251d56002480f860f0371013625c80c3203a11840048019203e183c07b85210a92213c022883b00d901162c780088033030400c8009041600f43068045048a03a405040458f861e24284800700a23c3a00cc0071e1e076c05040098186407481080090a3e145c80d901f01fe298c80c4009a042002400c81a9203d0066022902500121bb471480a5097201ac80b8209204208bc061901d012a001c00180ff203243f40d2822925e23a0480d900d069e01a43cd90230ff20bbc17a8fe70ece404a004c045204a01ac80b82092042030c80e8095000e3c3c00180091c5200ec07796f9031e1df43c0834f0f121f1c74080790032089475586151efa407c0e880bf0a124062004c045204a01ac80b80a5001201341a48065848e404a004d02100ca00240348f45203608c41069018814b4084117800701ee03a407a901f1d56404c04b910504520694052404da0420114812853d00d6405c10480c3203a02540038f0f00061e543cd88450f121fe43e080791d56025c02680ed039e074405b8f7d062a0894071835f24c6404a076c2090186407404a88450f821e5c417803d235200fc94986032026407cb2f84df01da406203cc209000e3c3c01e81db024a3c9c01f83150de2404a022c06b202e082481080c3203a02540038f0f007a1afc1ab80ff20320114755804101d2076c0928079031e298c80d806908c2475498682e70f8200fc809418f80c6098a03cc0ff2032408425c80791c5213140c74079808a3aac09280071e1e076c07480ff203201ac80b835704124084061901d012a298c80d80690f2a408c3c482ef00f23c9a022c0ff2032408402281a904b90116035901706ae0824061901d012a001c78780451c52018c01d80ef04c74644b7c404581fe4064035901706ae4084118901b00d2011412ec509203d0116061901d012a03dc30a80450f3908c626a92f0841b030c80e845d000e3c3c024803d08fa20ac41888290f4a13d409d85b5039e074483a8f7c81db030c80e845d000e3c3c024847c80d701ac060c0070b1101ae81080ed00d638a4811822b000614bc6f0900d05de0bd47f3901304d6001c78787e501431424755406b81da01ac26284d1203501ae07780071e1e00ec810822b000603b42978de1201a5be43be87890a123aac0ed80a1018238bc035901281db030c80e80071e1e00f480f812501ee185475580ed1c5200ec00784cd2df240643c2804590a60112076c1251d56407c30a80f72042001c78781a9041a406c118901901da2962118d02309c208c4123c2f5204508c611781251d56408480f81a90006025c53f902520261b840a396f722b10836001809714fe409411580c3203a14e4071834306ba404c73586e110a22a1443590190d9e118c26a92ae835312e426384c12032063e978901a82df0e04b7587f2824b001c78781db0025047eb3b85f681ff001ca4840ed905e213c95b40c381863aac003948281cf000c10d8195011600740b840c3800e030c0038f0f03c2004a061c5030b1101f6926807680f33f9c18e90132046001c7878041007a0bd471480e72539004e009807c80d70ba4811401380260bbc8114013a04601f47f380071e1e01e408a8f7d0132044c7a28013203e03b4020803d00060bd445a9013032a0c743ec8fb30f1e18547b28ffb0ff2030c105901706fe408453f806a80fb38a40038f0f203e03b4020803d253901e680f80ed000e3c3c020803d23dd01ae37090248027407c80c84c7203e406401e80071e1e3ccc3c587a301da4d8c009883480a3274c755403f81ea48a201cd2a300ed00660038f0f007a08a410f82251e8a3ecc7be81d12e89003e44692271c4d001e0288079000e406c0078f450032265479086210452461200cc007203614b400c84af000e406c03c984a8033155c028400f801e01e407f400f800e406c03c9019001e131c0b9901e801f0564003901b00f20064028800f1efa00e401f8e29009e008c0ab85810e1e1c5cb7386210a720224970403f9f6601e480c801900a2180c01e800300e600fc0d487810f8e594c755809700aa523c2e28156807301e480c801900a2000c03e90210c36087c30c901f023e38a403580391d561474a47902525123a046fb88f2823f013c0cc802302ad01f60078f7d00a2180c01e85912dea606a007c079001e26548b8400f80fa40842c88007203601e480c80510c0600f47d98621023e38a401f800f0f01047e26c801480fb01e400c8efd0b0100fe01f96f8800f01e480c801900a2180c01e84bd0b0204940038f450b26591442d91ad0f4e14947bf92f52042172c80e400780f21604092901908b612f401e8f211f665cec81096e5032238a401f80ef000e01da03cc01900a2180c01e807d203601e480f85091d5605bc80e818f023e38a4b1781c70f02163c2c987c720423d1430c82291f66594c9a18f7c823f063c03e811f2035063e03e901b02de407428f8079203e1424755808f00d212e42628e29204608c487e91231e8a164c0c7416f80f2140c80f407980fa406c260816f1c5203cc03c80f309821464920805082df406c260811f8566122c00a407d80b6000c231807d1c52135404581911e8a09d408f901f04e6005208fc07d1c52118c87d407d80fa134480f407d80fa3aac08f806b807a)) (q (ReplayFast.packedGroup 6 0x144bcb812729722b1a093c8d70ec215740938acf02535e94b1686a52391049e39c805080a74f442ba935d00a64d12028c051157d04960f6934480a32b3c0928acb0c72460445290ef114e204402886bf0d6e604c55e8305158a50ec2dd935a824b2b3c8c088af104e22948778abf00a21b0455e8acd287656849508609158d03fe8598f611cbe3b7c0e990ae81e703cc2908529218d03ce8618523219d03be2ec8b9a81db008c63640e9879248dc37f40e780b2055a061c0230855030683d84c51c8d02fe3929410817b418c8c088a521de5294697801719f902ee5cd85a3174502de2fa85d2814b2fb42188bfc814330f4672407d842e110a03dd62129b20e9a03cc023187501de86b87530d1901b62e690e680cb0484ae240579332015c0358c8123022294877806480d715d42be8ce124fa19ca032cc7718ba53746264063879e4d9a02bd7fb0aea266456b8995262e57fc23a8c8d03ae06bc59b8c9080a7015409081eb02ad014655f8acf002e2af2026d5e101d61002024c7130c9a161a022d45d09fa053c1e38bcf11c100f621480b5175e26e201dc71f286e1982010c03500420aba01cc36d0d7e504200cc2832c55005e21890f0802710dca08400f89a654fa006d38f0ffa208439483950ff6215c403870b22a651148db94f922624f241aa8375042a1654294860910d10026c058fe2800f14ec29884e48007000c00680ff09564062001c00d000612bc2368009000e161a001c0092032000c714800d0186407401e852d0a72407c81084c9111a003c00a877b0bc2376a004c0031c52002480f80f30186407400690232dc240942918463000e3c3c01d803d099a01dc3c288530a92182c81093052b4d0026268800c8007408c00680c109aa118c0048fb30006014c04581951e8a09d40038f0f0226030c80e8013203e145c04a803d2dc20bbc17a90251fce404c1a580f90dc2470497582150426403481090170a7237aa009c173001b00247d98007002e004c0068195250d003680d8e29098a001c787803b001a030c80e901b007a01ea009c01300123ecc00b84b901ce130a009d01f002603cc07c80651c51004e0048fb3002e00f40038f0f01864074006901b1efe21043c294b31c52065400c81cf00263aac0f38f7d022a407c04a8129204500660068017203600247d980c3203a001c787803d0072407c00c910f1c52130c01d80f300f900660048fb3002e086c00186030032065412d40198072407c061901d2036147c71484c3003100e60068017203600247d980c3203a00f40228603007201240ca8e29098a5a547bf404980124fcc7d94039807200247d98045001a005c80d81951c5213142ab8014808b00340048fb3002e030c80e901b08c2001c787803d221e38a401d81c7098a3aac05e8509105a296480c400d80123ecc80d80070b1e4084006901f22de4402006d01b002e00247d9800d008a443c71484c50186407401e80071e1e00ec07980770ef620a41be4045a036163c81080091f66005c10d80c3203a147c3018619203e130400c80451c5100e675980508033001c787803d007603cc01c400d809238a40e780091f66005c80d858f2042006400e96e504aa00247d9801704360134adc8eab203e015c00690188033406c2c79021009238a40048fb3002e086c003806304aa0062031d01b098a014400b812b000e3c3c01d81cf00123ecc10d80c3203a406c2308069012a00f40268eab012e079cadc8f7d203e0454079800d00ee40643bd84670eca099c01b4051800e160a026c0091f66005c10d95b9002501260048fb3002e086c022c007032a00667ef8174802f406c7a285930186407480d84610a3e005c49787a8802f030c80e901b1e8a118428f8019000e3c3c0898069012a00f40b292f52d0e0f547be901720460bbc7f3804709e6212400b826b23f2403200ccf452036030c80e80071e1e00f4714803b008a012400c8f7e809338a4262901a808b3d142c9901a801b030c80e803d111a1dec414800c803320f4420866d0f0a02ecad640098032013480c80490012407c30785df045e011403180691c52406c310902305ea5b8480990250dc2299c347953e808b002400c901f0c1e03dc061901d0a42082c04a80071e1e00f402281dd2351011600c81251d56013480c80490012407c30780f701864074290820b007a01447a2806b008a527c812834b06a2404c80680a112921b7c0e7854d2a2e0912022c019203e406c26080c3203a118441d8019203e0114036406b80320494755804d2032015c04b8009203e183c07b820b0bbe030c80e80071e1e00f400187c5109e09141249111039e07441b980b71efa404c1948333024e41d450893fb0b9d014600c8009203e183c07b820b000e3c3c01e8051202601e436f80a1204a01ac3d587c51b8d01ae0038f0f0226013480c8049001200f403540a1868600640928eab00060d448068329072101e60038f0f0032002480f860f01ee030c80e85210a9a213c3d592fa80a3001c7878113009a406402480090032407c30780f701864074290820b012a00f4523902500a2153442787ab00d7090ca4f901a80a3001c7878113009a40640048019203e183c07b820b007a0dcc81182492dc21f1480d87ab0485013600c80c308ea142a024c0090032407c30780f70186407429080071e1e) (q (ReplayFast.packedGroup 6 0x35e458587510aba43acbf08cbe85cf2a3c69942bba67a0052131c2631a650ace0118c67072a10dc00a892b0bca53140ac965b161608bc0a4939c84c7051c68084310576098c6c290f10d820b9c6c0426385763404159875f04c6462a15dcd01197e035c15d83091af20e74218801512561dac8ad831902b208bc58581492cfd0c668ad8b0b0627105472243099a02035c15d8cbf073a10c43af801524aa2f5c58542bb972a0aec6c087310bb635e4131913a85d3008c63342e788620b9c6c288b721e2481c35f86091af2098cb0d42e784da0ace01182b28577051caae88c30046421463342b39af2319c0a38d010862176c5ca896b18060ddc80a801484db1d7cb9e4263828e10c41318c0306ee483ca7588230d8222a46c091810d263612131c431028e0c541318d85004643c463386c91fee45247b8914084c758d45ca85d9051e35c2123ccdd086e354a0d8c247186a09b45ac81c704c6321c31c8c570bb206c463d426d84c6321c0b18c89048e30d462b8155131e09b413fc30f1c8509b6b3c84950d7e0db444a91ae848f098c64386d704da091a13ac6932c3509b61318c870c7222dc87891810bbe1afc45389f30d6e204463d81c7060a16ec20f416384c6321c8a38c8b0c721b44a238c7b243a0c140aa81c718ae1b5c5cc918116b2229c0d98811083d04668d788bb10225ef410890e1117a202c21b80132c1654941ef80f50612046413687e10fc617b42f587ab236606ec11b816284c7055413a8263191646044578827114a43bc62b83151312263436b90f122f61b2c36681c72b4260e4907427584c6322c8c088a521de09d462b426384c632243608c5704fe30d430b88bb117a22fc43d887d0eea0acc63286c3190a18aca1786e30c3a11d429f849f25550ace0aa82731f46321213fc155131e09fc4ce8c8484ff58dc1318c8918ae31941398275aaba071a139c62b0d8222ec45e88bf10f621f43ba942f0c3a12ec3714263af2e319463885a304c5092639686c10491055662b8181191205546438bc70e4a1b0436b952884d7125c4aa42639cca2b1a0c0c181191639940289395186a31c462b843704c631eca0b9835038d098e0c08c8b272a39946388c3500a24cf40e341558302322c13181550e621d74b21868b26dd055662b82630c72060464586932c3630d40aa9413288e52da131cc57178e1afc3688c8902aa534444c8827241e071a12ec6bf0025092621b9528848f5e7c64542438e76229c45687e90eea075e86c890329a106061218c87030232240aa97528303090c64381812bf232140eb8475132a51da0c0c243106631c43538c870e3e1cec45290ef131e01ac0c0855918f617dca5b94a51d5e4282121d671190a0584b388c850e722fec6458643048e090c6688c8684873214123897f0485091e6458c89048e321ca5b9116848f31ec4c7863923022294a3b90ef1b36393463894a50d7e1adc8e6836124da5394a5a424383ae322a0efc24305120ddc19281df03c20ee20efc7fd1042077c706424385121fac3f6913f104a61bc1dc41d18916155c2c085130aea523c8c79666838f071c0e889f91a3107461218023188e091c0e88d1e848f0584121ccf30046311c0e382312a56347c12182471a324604453867f0492071c118952b1a3e008c623936917ca0e2c141891307161a9c2ac925f1d5a1bf4358972484932fec1184247838e08c4a958d1f0046311c343986d1a360a0c38f90be848708c40118c47038e27841218d19131611ccbf342438266071c118952b1a3e008c62393d90506091a118c2311a3e58dc0e342319a3a008c62381c70486122c68487210e76229c45687fd0eea0ee41418a351a324da45f293850461091e68487210e7622bc413916f1c2e5aac68c8023188e4da49ec93c117c9090e0999367038d08c68ba96aa838f08c468f81d30d3e071a118c23119fd074e67f81d31a3e08c62d08d08841b1edcb4b41dba70a4d9499141d39a32008c62381d12f3e34640118c4719e633fc0e893951a3a346c360841b17ca34240b988630a7e11d4285944109fe5aaa0e8c1d32c9a07420e9c1db03a61aa467f8aeb0b4634220e9c1d31a35076e10681da83a7076c01183bd19e62bac6238c9f0462074c68e42318c2e474c45d81892835076e20a81da841b1a7c68c86a51a3a346c0118c47193e083423a948d132a5aaa106c9db13be50bc4408805271e07b6a17887b112221e487786c11f6a5d9c836861708821b920edc3bd2f39074e0e98cf30d4a1d740118c47193e0ef422381db17ca0a241e841db8d4a008c623875d21f22dd4a439083082a2baa0e9c1611a3d0746aaf8aeb193e34240ae81d10d260ef42238f6083a3249c1de94171a21071e3618cff1a1227842d18ddf15d506e636a8ef48353343c579815d194d063e35091c6814302845ed412b8a360d2407c8a1a824f008c028c127159a04ac5608051031e2b1c2a281a915961cc43498ac32c621c9c89a86bf0c7214cc7198de9095d06a6392812b1582049c566818f158e1514b189424831f0144093875f02ea4f6c55d8acb159a2afc21b91d32ab65de20bac7312f0105ce3608ae1299e1b8a095c05102562b1c8ba97f0829f301c467412ba2fe155c7fc8acb0bbe04ac564869d0cae12341dd82eb225904ae0938acd20da22ec43d9613285e127c23a92aa824f) (ReplayFast.packedGroup 6 0xcec2c0821d05ea0b740d0848c817b1d3c87c93f72c020cacb4f82a105da02f4281813c817b0b5c1418dcf002a035c96c97090d6e1afc27f80bc800b0304002448d882e11f2240c3f71c7259ec20586aa88ff247490b447d81ae0f9406044678072169c233447b80460d3a239c00d08db169400a4469a91a0954762988d22aa052428481fb1c464d02233d46f0071118e89581c688bb008c0d8445b8aea28bc9ae44458eba1a9497f4443a3f6071a220c03100565a5a21ec3952376453a20cd3b710422244a8a43ff95c62b9c011814f066e237c1ff8ad100bf58dc9dd840b0d3e017a1ffc14f038e1794011805107fe2bc4a7c978528260a0c549836d06ee244c55343ff804601440a781c7066e1d741ff87450e662b9c56885e5072a2b8c820844729f2504cb2d83dd21720a0c1b686150562166c2fb82fd216e003426f899487ff1a9419b414f80462b8c19b814f00a20ffc576841915e2158ca9591eb15a2177cae594f905122a9a20cc337029e45fc57786c115c61c943af96b52082474caad93b887ff2b8c19b917f15de1d7c34e95f90e8a2bc4386873315a23e3c1248aa6829f0ffc576841915260a740a78aa688330cdc2ec812515d1053eafc83370ebe0c540a78ae90bb22a4c34f91c6829f18cc5dc8685029d0ffe011805108320a2419b83ff08ea04942c48ae915ce474409987270bd22bc452188bb07721d545718c2d1001106619b83cf02322bc21ffc02300a250b44408805066e4e3caa48ad0824b1d7c3a8916f0aea0494147434da4ae158cc58917f05e21f348f5433795ce0d3457485e9066d0d361ff8af108321b04ac78aee866f2bcc19b88a521de45ec216834d07fe2bc420c86c115de18e435f885915ce1c7446f856d0bae071c2218445087a1102222c73522ae1c64c2c83aa88871684006444180c6292a21ed4750b3228021a6caf3069a058457644178046105a20ccaf307fe2bc419b88a710f60d3457688a521de2b9ca528ae9115a1dd4371853f083218a46704419a6be19121a6c43d154e106446f834c887b10641ff8af10d0e2bbc3608af307fe106418a843d066e22948778ae7294a13fc574443d94e228d220cc00d15e6168457343ffabf22b9c57983ff0b3a071a1ffcaed066e22948778ae715e60ffc55383ad15d2529435f919887ff4da40934337a3022bca19ad39515b1046608c9549088d04661f481190ebe0cd43498f9d2082003487c833707e709cc7da433795ba2bbc55085d914f22c8a19ad18b1fd904661f4875f08161d441f990410232397c4428edf065e0cd4944905520d6488c80341198ebe102c820800d07e643e434988ff066e38b429f84750a0659cc82083ff162617642b68aa1152218ac08c43ffaef22c8a09ec13d0b110fce3af840b0ea200349fa82eb05e2589c16f82f71c06410480390af20d63b7c7b0902b1266080c10397d51fb10fa6556800d079e2adc3af817527b62ad455283e910f21feca1783ef88ea519c2c443e990e22b821e7c6a507922ab439395df27be0db435f93951552004c55243c98d4a5cb208cc3950e52467a006c3c9028e0034afc8038801b2bd40118119079e2c441e4814711d2239402883e91556451c586862b001a0fba1f4c119062a0fa457243efa72a2b521f4c0510792051c47488e5072e10c451591fb2ac23e943ff87fb060a0d1410280f521de4874586863f271504661e78b110792051c472802300a20a241438aab2d6e4e5457290410d7e2b541cb87292a4a0464a0880f50fea55b21e7c3c9079e049c8c088af104e2b94bf5920f2dae45221e7c02327b201421e4c12707922c441e78039230222bc41388a710221ff49b48aab15ca45040998af52b425ea4bd3822f26f22a5a1e7c633079e0a0c9a343cf8c860f24588969902550f2657a83c9086e008c02888e911ca0f3c01c929507d22c3430b862b117622f4a85967503d90fa632c8af5004601441e48437079e00e494a83e90e520e541ea88e515ca0fbc8a981192ada5b8c1ee43ef8d261cc429986390d7e3b4c82c43e9886e1ca45ff801308a62c3435f88210c721adc408988315c90f3e7d1869f155629a498a43c995aa008c47582e908160f1e7ce805e874f2354716801481cf0f1c07343a3a7ee4f9c10f860109fe12021c0c23f0ed50df639194c886bf1d7c1de403f841200fa1a6c491069902be21480ae815310a4054435d8c7a512a1a7c05719290d0e36c91cc82db14f40b64333ae522eea196d5f309d101fe3b0807e865318e4976415f8e5e057a192c07b1ea50ace2188b2e825700e4159812a863334e41bb8c088613292c1dc813326a90ba6b538f0485675d741598633268e0a8c174873b0e420052174d5f9028e229c45687fd0eea0fa46768bdf06ee5344ba986bf2936340a173d1fb282a0a0c3149346856728cc78242639afe341c5cd8d3904761daa095c0392bee26c44d6869b0d3e1a240a38cc519824604456877504c62d948c088ad0eea1b0487891172ea6528c2ed812a84c71b0414e8bd329a232a201ccd0105d234cc21880391b0a1c7439d8ff722921dcc5d88283060a0db418b8b951166300a01ccd3308620ebc13182e7272a32fc394830905661a943ae87bf0aba00e2159c263272a32fc1598d7880734cd401c87008613098c3ae96d885cf098c3ae8d3308620b9c5ca85db1482)))) (q (q (ReplayFast.packedGroup 6 0x23c04989ff038e255c7b4935b0e4a205419087ed228e4c745354225812602440e0c40b1f0102be04a80af011e02d40e08e91039a3a0c1128eeb01263aec214850f28ba574476c84db09a2165c77140af89f202d40578221011a26e424a8389037a13f490940af844a070405a808f0d6202bc3998731088e0c84b1290df09d212fc0e684e2815f070435880af266213a499c8df52f5d13a611280b50122023c27440af844a1ac405a84290122023cae880af09d33a5474c87531d1902be6f48f2f038202340de80af006d138e26a84e189b6023c3a98ee90b2e3a1226ac08f1dba3b5c73f85971476178c51b4225816a10a426a8225043e07f226ac1c1016a48042fe41c1af0e02d4214808d22ea5aa42ba84d522aa49f40e08037064e0db4286813302a613840e389c913ce0ffc4e8823f29f5138623e81b112ea40544c044df941e10c44f344db93ea10c44ea44d583fa385410f8ddc8993175c52b44c390323d7a249d635092512fe7588ef30cba3b92249c023092512e61908091011e024c7458e9106c21ac47448e990cba3a3c26b8e9689271d7c249939f112e3afa249c75f011e024c249897512f624c48fa89710972265c98e87eb24aa202c02889812f3255244b644b9811a024404793e30aba501c0f4889704aa095c8e48e930a2622d42668dca89271d7c92a8492895312a4bbb44ad926a12ae39495808927124c25684ab13aa168c4e844ad812202544a589391d4a11f440b813310ca45bc792894e8957024404780931d4a11f4807881502660a243f6806f09524c7434f8a0289531a9434f8a7a8927023c04988e311a6237475288150fda39a498e849191fa57e4482448da63a542470644818bb2296a23ed33f1d4911ce0118c5287d70fac2399369004606c44bb85d700d63152239c0230e3a1cec45290ef26d20fac0d885d708c625cc0358c4487d70fac9b49181114a43bc0118b5103622d3c231c605287510060708cb287eb142c28980b104f10fb6011936903610fae9b485db08b9006e00d97d887c7176c48743bf80a244ac1ff43a388c606c2199c09b013a034c06a93a0866304ac636432f857e373c006432b816a447ca204327a4360d0213cc09d1715048e70e81228437417483d84511f8d08662c4858127f60542027c589009e04f2098c131253d05a677e89ca82af4fccb1e8622826314e496986912231048e703818d1e7d03ce527938e81e3014434b83fe8183220ca9f8e66800f001cbb440bd82ba003205bc02318e9010e3a790f904be58049f380bd016e03acb3980c122464bcc79093f724161d3cb0090f9017a048c02d8157006259cc29a85091d226194101855d27420cac1938169260a4f6c168813111aa010c71584c5204d010e0788043200a131471040f19dae13146e940438086086407990671cb23d740c280f0843324cc2628e3a82d30fc435787312acd048e3a790f92c02048a075c0c122461d3cb0090f91e42097c9f380bd016e03ac10e821f304a140c2c0870f0e92102c1d38131a77a260a075c74f21f2097cb0093e7017a02dc12d810b024a14d2060c74f21f258049f380bd016e1d3c87c825f0b061c4c037858922de4fdc29a85030a121ad486986e907e102f67a184ae816f1d3c87c825f016e4ea42ae83a323d502de05e874f21f24fdc9f380b727420cbc28740b7816e1d3c87c93f725b202f49f3825f2c024f54c32977301a2086c060812308ea126487e8131091a05a40ea8e3902d25dac38e87130c521c34af0873b0b061004453813301d621ec3fe912b0c8a34820b4c6392d8d04c6355848d05961202091c13d01661442060c95f176502de3a790f92c0202dc4788332816f02f43a790f927ee4f9c32c86dd0d720c9c197832b01365dac319971d0c521c4c96c825f0a2201c428780c108ea086410f80b70a7e048c17e82b10d8200ea091d76720164dec85c40bdb0121d3c87c93f706624b64060848d0662030427f8123017a02743a790f927ee4f9c0b483bf026105a696c8169200209e2098c09d02620c0c17e83e30e321acc19d85070b010efe3a790f927ee4f9c09896012ee64b6412f82a11c7257b410d986482631d3c87c93f727ce097c386873704f21edcaef8131065640ca098c711077e0fac1f6813105f90efe38882fb06060fd4098d12302063ebc0984331824602f404e85770aea1c4c3a790f927ee4f9c12f92d9241609e4aef9033061e0cbc52584990a26042c2c49259224624f400a898308e6416a13cc32707162882091c0bd013a1d3c87c93f70c724b641df82790662048c387857924e219f456982db01ae0f9424c84be8247048caea841705fe4c2c3cc4279817a0efc3588639013a09e416281230aee15e452580b3209909e6aea841705f65a7c18041238ce209e40918582877f18e435b867706560c9c3878735082e0c0c060d12302060efc04540bd8e9e43e412f93f701821ac41978491017a124c17084a905964b6423e44a98e9e43e412f91990d55124e3a790f904be1ac41978491064e0be420b841100fe1aaa208c73508211246081858505c622d438784112e7e1aaa060c0bd01824fd417a833a8183030405e809d09220cec3a790f901fa1ab412f44918e9e43e49fb93e702d2358c17982dd07ee373c06b40c1817a02743a790f927ee4f9c12f8619021614142818f0324b2) (ReplayFast.packedGroup 6 0x3c9448f40af902e02ba0c0c12d0002176c2eb8920825b000414740b98046058a057c0010122024c48b935b1231002e0058a4d0e4e15d4509809101264cdc4f585df2b01002e00084811259000600089eb0002284c011899f001625a404880931d4a11f4807881102660a0c4109322801700045098091011e024c011899f13d63a94807881505060a243f68a81263a583c54640018926000420580af0002002c0488095011e3b3c7cc81ef03d6101c0d240af8002002c057840b012202540498f99208a499c218907c815f0004399800b015e02540478093038e02e4216812d08163b3c82281e706c23f241fc845104fa56cc82f412d812202542058f988173024404a8093025a3e1c7cf8f992662087420680b91ee904b604a8093025a499c2059044825b02540478ed920fa079c2068fd3017308fc1ff4001801602bc0488095011e024c223812d000224e44d284371f3e413c76c81ef0f7e279c1bb906906b225e2000c0af001604b42238091012a023c049935b0862205440c8f9f1db21fb446181eb03ce3c747e980012d9e1d640c08725263a0c848a389c480030244049935b1032230c00089bb2e9626d2000c09101264d6c409880b0862073c394839d017200043048a28825b02444e489ff135247dc40c88c32de627d2005c091025a177c00581b9139226a48fb920d2d9d06e6011800b025a177c0488093037225c4255896c837302bc09685df001606042238df1012206e40e389a5086e596c7ca823f082a23720dcc0af0122024cac0900f0e4a1ca41418289064226ec4df81b90d1651620c0c091012612b449c400b825a177c0578023034a002c0c041a5815e24fc4e489750122024c23e900f051204cc1418e171405002e057800b272a1252005c0af00160d840968df10bbe02440d28821272a06e44f3837708a6531c21688dd081a2e3c7c6827d2b6506e604880932b0210c439281b906410696048808f01261fa4408931d26b64e544f34145882a3e52005c12d1be20244049800b038227240488093088e26a421f8f82801704b46f880910126002c1128447134a10dc7c1400b8bbe0244049958108621c9439487271f06111c115844b06ce3e047bd83e700163caa096c0af011e024c110812d028a3af40f781a50f7e12520d2c093025a0514110808f1d7a079c7de81a5139208fc46e81bf088e269421b9052837f103482441a5828a024c0968091034a1c9cac081bf081641220dfc093037d06960d289f4837f111c4d4843f20a506960578145012604b4048958108621c94190921d037106060488093127e24e4ac08727129505160a281c70bc613fc4eb4145828a0c8409680af0302487424a418183020244049841f102220840d241b98122024c20f881110425684229823f2c9a13820d2c5e30c12115427f89fa830302bc26d85e50ea60e220a2c0af028a0e2404880930bca1c944ea8f6913e9051632c9625025a08840a281e7034a1d4c35f80931f761414828860f0301069609682210cb258940a281eb0446141c6fa8586828b023c0498eb90cba3aa43a992091d6d04b61109267015e1ac435981450372513424a81bf03ce264c0968fd509be41dc31b861521a904b60f787510d621acca2689930e7a1d0c0d2963303d2037418885071bea1c6409683f483d30d8479641bf815e1ac40a281b9289a0884933808f1dba3bcc77684df0dc23bc476395b306b2630c00f86931bea3b9c81f41b9828a1acc05786b106c20884047852b0a0a06fc3ae9147064206e425f86fb09ae23020dfc08f1de602bc1b081bf1de207a425c856883d3023c0e684d7097e0c820a2c6b3015e1ac41b0822103d2138c27484eb028a06fe0578495037e605c26481cd0d820c820e6c7311fe1051629586b30d620d846fa81cd0e6219e434881451c31073635992670d62511c0e687532c4a1352275c0af0d62023c3ae91470642476c0dcc6b106c256cc37a80350ab25acc0dc44e98d62513427181e9044202bc24a92670c16023c3a98eda89c71acc05786b104421414a268495132618342718415034b079c0f581a5288e0732271c1e703d6182c7848fc109c205fcad88f3489c3234c4718377120907a60f4822089730334a23903e83d3023c05783890d6212e40f486091d3d07a605783890972138c29586b30d620d8404781e92ba23b84b02944720120734b1284e089c71ac4047860b1ddd12e605783890d62079c282860d0c163f82110c2210d6208840578091011e024c35984b91d2a3eb42828fab289a264c7c886e1141e279cac08727149112e611080af06c2138c25c85050122023c74b44b98122023c25c85051d0e18340c044b9815e024404784b90eba451c3518897064223047448e990cba3a3a25cc52b0a0a41cc34884b889c7024404784e31d2606043068f7703e2520a0c0c0af092a1d740c044e384421acc05784eb09c612540c0c5dd0301138e271936d09d113ae3ae849509c613a62f28a4889c7183c271848d0bc6511c4fd44e3a88e178c4a7448d811e024c24644958122023c04984e8844302bc048808f012608847c584950a0a3e24271860b09d327fc0e3895714d64d6c98c931c89c727f4057875d0c0e0606048808f012627fc0e3895714c24d6c40a87ed263a39a453591730301125604880931f16088405785051f121afc30583898122)) (q (ReplayFast.packedGroup 6 0x7543af8d0d085e2e8484288c31e26177c311822f29ae0764407431fa35e3c4c2948437072a209c402877708a611549c4913101ea082c1f1430b999a008c63a830b1a8202dc45d88c30ffa209c9b5945517410c2e6a0843707a657ec6c740b7816e0c7c6ce8c1105123504185831f1b3a0c8c0118c7518220a243529395199a1d741e88d4086470c7c6ce8c1103aa008c9b48c74863f3044afc802318ea3504185828305122ecc6ce430b9b460ddc5158d0c85a70a0c8fd8d0c82d710340b542b98e4a1b04315887310ea270c7ac866080771b0431583d5230200ec88b9753286a43c44568f5910ea1dd43ea861d2946146407c836683c342e43068fd8813f28349c4403f84120d2401f87c70189023e473858880fb1d8431c86d125721574a0393e3068647fcae08de280832f7c0118d0700724da462040338506023c3f5889303ae00cc182831f06460dc41bc809f0506023c45e871d0e76229c3fe83b307721c1c1cc81e1008201f204fc283011e224c37186bf2936023c449871d0e76229c3fe91fb294633da03ec71d0e7622b443a809f07aa14fc37080a30f161e1c3ea82b90cc227bca4d8a07307611f47df40338506023c3f5889326d20f544fe92a70d7e1b94371837106f214fc019871d0e76229c3fe83b307720e6403e832303c20104051878b0faa0ae4185864f20960b4c808407d8506023c3f5889303ae27f435f86e506e201f2185c633232e19440958dfd05de0b5c2c64033ad4e0f54019846b08e2119424182ed05de5084095407d8506023c45e83d50e3a1cec45387fd23f60ecc1cc830b0fc6206cc1d807d1f7d023e89f88a9011d05be1a68dd0800300040b744ad80025b52255c0010c6112a60008fcc892b000489c4493800246a2248c0011cc5123600096ea890300043b6447d80025012203c00110d10fd60008ab087e300048d543e7800252021f1c00128790f5e00083d6871300048de436780023d3a1acc00123810d360008768818b0004062432180021e5218dc0010f2d0af600082bc860f0004455427d8002464a11dc001114508e61f885310a066082112d67903a90886261929a83df1d74a1f41ed97e6536c60b41e985124ecc9c441e783ce08e411b8d4683cf2be411d8b1e83c7320460e93691b6500f601e87792645072693490d883834194b2f909c837f3ad43d0831b1fe906e671a8e6f0cba39e20c0c363013637ac96641558e665352096c7291ee5036627f91750afa15d4b868f291bd902be00081ec811b023458140918b560ffa046c3ff011a2ce40118051086202bc4b58090811b57e40468b272fb600041ff8431004601441cb808d164e241c0e7896b15722ccc7d291fb2ac21ffc51585bb036a1fec182830701ea175c877921d23521d6c36581d4815f0234bee4095826600f2046c337004601440468091167257e459980939f4a0364ab040919572008c0288377241e28ac40f8283166643bc98a955d0d120752046c431004601442ba808d154642144618b1d0e4e5a6c3ac408d8862008c4b580508003000404688a70301023e9eb83b2811b023440880af0122024c011935b12e1023640887e9011e024c1d78ea5011a24e4734812d0c6605549a3408d875e20440dc8283011a2ecc096408d800221ec04681610f6e025423a8499090a292c59b942f064102564088ea513aa21840488095132a3c944eb41b9902200041d787fd07720ecc09987070e0a273c87a812c834b13e45a686b483031cec38e800082ab24e43f4808f012662aa096c9e3132102be05780010e761c844fa40af914e204401181b88017121c27f86808003000400588e3004604b449f89750126023c057813920ae0ba4501400b800202bc00585d913f5002e000800b1cca283cb268321132a11d48ba989113e2280c43189f4800304b40008155004624c20aac001025a02bc0aa85db12ad0556000812d001605544b181811cca234a0c0c001025a05544b180af0016024404782370272078c3de913f275e4e5449a4155800202bc096800b0122023c0aa88d3046e04e40f187bd227e4ebcaa4893482ab0004096800b21d624d420a97773162525c34f8947064210dc1f9895a8003002c047809300020704005800102aa06047328a6a8003055405781a50002176c47a400182aa008c00081bf07c606c20dfc0af046e05540058091011e04e40f187bd227e4ebc2ed8a6b272a26ea0d2c155015e023c049931d0fda20942ed951d11e905560058155034a06fc0e481e72a92236a0f3c00b011e055404981a5037e4c740ba83210fce43bc30b41c9811e024c0e0d31d0fe2226420a949707820c820dfc1bf038212a424841c1811e024c93541bf837e271473288da837f4e548758904834b0554057800b0122023c04982370272123482b81e30f7a44fc9d781a5272a57e44df41a5938a3e9c53d41558c06008c057812d001606949ca8155132e08dc24641a5804602bc005896d034a014411b848d132e1a944c0834d0b4625ea0d2c023082a525c73283210492265a0aac15521d601420a2c779241d04b60c0812d015e05142ec8a50828b002c3af80af025a00040488093034a27ec0df8425130a275c51b84310e4e2904ac088ef0bbe43acb648447039205120dfd1f5001506e64ba8ea5139106962ec80af834a219405741a5825a00044908091012a) (q (ReplayFast.packedGroup 6 0xf469a804b017a00f468140bd801a01042059497023a00341ea812b051202f40258c050862176c4b58b96823b47ec3fd90ef04c602f60258d7b007b0034bcf8040803304cc01e4015826628c2006c0151a6255ec00a8ca91a6233b49e9857522aa0aec0064015823a0104107815d002a2e4c01181b1290e59340064015841e01040ae802303620e5405e81cf143e047400a815f0ffa0ab49c480190071057e21b8809104222ec89893a702be114c78991af06aa03d42f68492855b083c0ae8023036202f411787fd10224e3c60084290632071a05ec15d041e10dc08e84551046202c01181b12b460104b2680bd00290576107815d001a08fcb2d85e50029083e0ae8cbd001a08fc65e80150ed632620aec11d2c9a0102092c23f2cb504760258d7b002a17940208cc11a6a10dca4488bb117a230c3fe880b104e008c634914f2b464584b2d813302b20034057c22f273901de2ca83d68097012c0928041004630bc9ca8349028e00e462882ad0571012e092804b00463102025c2e9087e0e7409280770e4a010401c804b002a008c7328bc3001a5adc0ae86bf07be55ac9c5404b8c5610fc03b8725028e1b04c50960d1b9204b445d8067056a5a74057845f023a012c24a412580ee0104107812506560ba401c8e65001a0054315843f072a1c94bbf941702ba20243bb91430ffa2044b4e88c30bde4e249d7929b0ae24e2c14383512e290cae1078125087e0e543928659028e628445d88bd10f61ff4405912b07be04cc195804100de162434f8475285e00e2195c3d5002a111c8b793c30bee60aa092c07717be083c03b80410656517c092947286570cc40a389cd08d60cac14e8038865710a41ca9409015e0a0c23a8f79065511aeb1a8040866301043528e652d6e003467686bf2a465cb4b9c420f80820cc40a38a1900ee0cc40a3846b00821c949ca8e652d6e003465492170d7e54949c58a41045e22ec5b28429041d11ae5128040866301dc1988bef00ee0cc45ef8431057204aa198c33121f211ac64c8b6501de32a2235d3db00810cc6020875f06620054a39950d0d821c9407795251726184ca18433180821d7c14e833100722c14a1391cb1c250cc636f80d8857318ac360938b23a653acbbc88bd117e03d415c861310fa1f6c30e88532d1d01de2358331028e01dc020812b2ede0a241c9839719321ccc205857288d7008c19881470d821c946208c5108cb0ddcafa434980823e9c34f91c72ad10cc603b804100464e546178331072e3262198c041272a008c18a82e90072432c617862b0e4a0cc41d9407780ee0ba401c862b00461c94628938f072a0cc640087fb10ae21cc2b591d71ded01de0208249028e1a943ae843707aa0c5419886bf0df6249435f8659088e009c84182d900ed0cc617480390c5607a401184370e4a46bca088ca511760c5c408966b1881074e386918881df557484288c281271b0420d40418126074c8c088af104e051c01180ef008231441568c4129562e645e1404181260ba401c81d326d203bc1a4804117de0cc48a48b69002d0d2601c93d90506460445388110ffa0d24676809522550d260a393d90506460445388af104e22b43ba87fd10f6076a154d7eb045e0c62077c09305d2074c5138023028e00e40778b5316fe2dbc01d9149002e2da45cb40ef8046176407791810bb222bc147945f210a34ba0e9c2e90072024c0b082e901260aa42328093230222948778023069255a400a81d316de2e4cba58b7e83a7176c0e98bb11a610d260499181115e008c236800d06922f0c5f78b43210a01021a4c76127520d22232c09305d20aa404980391ca2008c198842906e35b0c1b84385870a2d221b8c0b508520dc472186f7064d0dc6a3c87b716c10cc601180390126250c5e18c0500822fbc38e84aa863310c43dc42a9a302229c011803907d64edc23680512eb22d4c2ec80ef851e318a076c617063d024e07680931a0d035e9a3849705520a64a0597cc8127035c5cd83af012634e40a3843112d6302418c920f1456207c1418289066243bc01c98a106e1035e04981471a0e34e484288c32aba075482d8a41011a073c51985d91aee15d4b5695ff262e18ec51e80d68127341c0118c6d08ca30240498d771a72416c4b580ee88cb008c6368d07012635dc69c846508d600e41448fa5145647ec1b687fb0bae16ec5fd90ef1afe51243b084718d7e47fa235c46507aa008c321833088cb57e406b4093812603b2131d74b0029024e1318c092bf200e41448d07012634e2131cd39075a341c00a802304c62a3c6364443acca171c6f785f687c70aa424d43d181ea0fc21e3cdc3069e34aca968e1a837f3ad40df8ea11d810e662ed81b086e33fa40ea4367930602dc34690ba86470e548a1430b888606c2169c2d30d3e367205bc2d31b3a02dc522899c85a70b4c58c830b03aa460445387fd1a82008c63a80b71a1a47ec8958283026604e401e8ba085a70c2c0ea9181114e1ff40118c75016e0c8c1c5836705a6244a1b3c3231742569405b8a450ec20d262ae91990f9e189a191cda306462e842ec828f1b1d0c8e0118c751a820c2c0ea93d9050646044578827115a1dd445387fd10f6076c05b430b86460c2c8758d97016e176ca9e8ba086470c2c0118643148a102cb1b83c6861733346a0802318ea02dc1858d9702c2) (ReplayFast.packedGroup 6 0x192c641862908ea0edc01e8014825f03a44dc83052ae6353a022c0b50852191c325862908ea00f40228a30823322440748119025e51749c294410a7e1b8c35f80ef1e5e0c345188059028609e2097c891183e008c0b68c83183e0c1468b82892ac2353a08ccd1708ea046460f932902b104660e883051122046468b80e92aee1acc18781d90d8207540978023190600646a7412f81d255dc27e80b5085211d452e828300ba4494325887923ce04bc66d839d087e4a6c2118c83035a05040ff412f8e6a2cdcab3812f03fd07660e880e9061a0c3c44881192aee13f427c80b508ea345c45d8a5d0dca0db4489828300ba222c6418d931fba1c9c543970a83a311d40e882831a2e008c4458c8283a303a44dc8c1f112205b607794d11a9d05660118c82823311d429f85030dc65d9c35f930503a903be35f86c10449006600c842081d303bc0ec811901d262446da40e981de07640748db9175605b40f381df183e03bc0ec815919b607446c9872f023229740b681e72d2e3cbc320830f290a1afc35d941122a60db4141833906761414bf041dd8ad611d48cf415981d207640778db914ba2eac0b681e702322b5cb4b989100620ea41618db503be307c909980281df079c08c81d121d603a40ac8cd916ce05b420a949719ae03bc64e415983a204643af816d03ce056408ec4370ff61ff48778821023a3c4a0acd14f0266160c20a870f2f0502be0ac80ae82db008c08c81d103b2320c8758c3301d2079c20a97773162077400640e983b2074408c8e6502da083c2048a5d0ec2460c006855d27c6501c7d898252392373c17a80e882db07640e881191cca083c165868f0812297439a87610c760b3c33c816d23d65b248388622841f046473281e703a207646b28cda83cf04640e881d91a9e079c00684153161079e08c81d103b2353c20a9777292e083a08cc1e702322c840e881d9011a1d7c98b8bb3092e1c3c2bc858901ce1d2208cc1d103b2079c046875f15f2008c028829115b204645928297051251148a9836d08e10a5e0f38119164a07640e883cf0119046601181e700a22be40ec81d1011a2a6c0ef8f0d02310a460f381d903a2552404641d9a30222bc0e881e7052e0ae438e8291035e46044538297276e0ad49ec828305765a5c1668b4508120b0c0018be3276e20443fe912b26960764443930e859b1c7414881af2302229c14b93b7056a4f64141820d057725442b2836d1e02491215ccaf9153642140a742b5856a4604457882703a2345467887610aba189ca039825045e47b407442b5852e0a448c088a70ffa44ac09991fb072e4edc452871d0b0615aca0a862b03a20ab46a68bf31a96110ca0342ad915e209c45388112b42483cb6b9572852f07440118c55052e32049f1822f2fd6311214bc291035e008c4c381e700a25a5c1d482ad05060ae463f8735059a0ad414b42b9852200ec0d742b587520b34c0142ad852206bc011898703ce0144b4b83a918aa460445290ef114e21ec38e89c321ea31fc39a82cd052e0c3c62284310e050a5e01181e700a231540d79181115e209c5e294ab085a4922148c71d0046079c1488c5518fa0144afc90d119020a0c39d88a7115a1fa43ba989303ae2f12148c71d03ce0a4454d8ba721a20a0c2de429185226024afc871d03ce125c8c09889114e22943fe870905ce0ffc64e8d1517c600cc8684291a30222bc6a490851a25079e0e8802302f2079c786800c84c70ba466a41e784c6079c2d68d4f046e0a4409c94d71a2d0a4601181e70b5a320a0f3c1e704c7168c5ce41e784c607440f39549290e168c66342638b4634ea107cd4b03a21d7c352869f27b635346a48cad04e6628467841e78046168c63741dd99021a7c3498c7d18fe09cc30b41d1804651dc10781dd272a098c5c181d1174a2d9c54d8395086e53145ce41d183a2098c0f38b83290e53ccb2d4263841e39940ee420f9706083c6d78ba5004606c48c08bb1038d083e131947a83bb0a5c5c1820f0bb62dcc1488bab03ba111c5b38431173a19542fb915b2102105454d41dd841e176c1488bab16e610c432a85f703ba58dc840800d101a4a342a294188523083c131c5db0b3a2e72107c0231a8e06c45d281c7041e2cf46d7420f9b5a10c45208b1f01de59346d541dd88162eaa0e8c5db19a5057e1748d8c82bb07449b340b987aa02e40d7828f170d051e797842a81730f540d787230172008c39d88a5115e43bc18f8b5b0bb20f4c63e40b987aa02e401184372ef61c8c45b93250bbe08bc9f583d5035e1ce45da8147069d02e60d784370e461cec45b88a5115e43bc41380b928aa178c1e98ba681731c8c39d88af104e10dcbbd8bad279202e40a3c1dd251d04ae2ed80b9817236ea05ec71d21e245047fb87730d92011c18b8290809703d4105827c8083131c006403d861a56d419e400d8046003201cc727087e452a006c00d007a0102006c04b1a6a02f4020800d0ebe012c01c870f0e361ccc2c18cc1026610dc8a787fb0ffa43bc4108759023b5f2c22a4039801a010405e804b2276047468184310072051c6024039808204ac34f8038828f012c4b58d028257010405e82891456541c1bb8146823b012c5cb85d9051e35ca05ec041009631a401ec175001b0034011803d008202f44be805e817b008c01e804100965934634403d8096))))) (q (q (q (ReplayFast.packedGroup 6 0x64ba680e88073005401c80910e520e5400c80e90ebe024c0578142812700543ae81190072024421b8395003203a4a0994f907ba0db414182890562105460e82fb01261a4c60d4119802a024400c80e902325d343af814902864794b2d4143802a593481c4119807202443948395003203a4057c62b22aa0774a464091802a02449ca8015012258dc00a8019012243ac057800d1b5a166c6c840af8032024401c8015081a43ac074948d1c8a11d4b1b964d001a02bc049976710c6181c6c540af802a0b4c2cd8daa812300e400c80150122399466c4091802a0244b268cd68123024466980e9012617946634093a9ee384a048c015082a03a45048f391cca525c29f85df19b2509c66b403981d20064a468039092e050a01cc01901d2005401c875f24a900e621b839501d200640a48015007236349458da9125602bcb2d403981d25e5400cc0190122024c01c823f051257ac08c80bd1a2a00549ca8c9c823300e400c84190127024401c8093072a10dca62815e812705b41314039807205b41318039012200541ca843701261d7c5eb815e81270ba46d44039807200543af8019051207440499395002a451ca838cd70e1e18ac2c18581026611d4a7183b88127006400a875f03a204640ba809283a304749c74093803233640498cd68073006414480391b5a269c1bb8cd3145608c201cc01901220a241d7801501d2073c0e3830b072e1fec877880723ce4e5401c8cd2828705b466a40bd872a10dc3ff401980320ebc07480bd085252c400a805f0032050c6c5809119a60d6c1ca93a71012202c3fe8823229e062422a4143803203a405e8429012208fc0a181d1198e0e5421b8a530ffe04cc14180b50a1a244a0e8c23f0bca1dacb2d8c9c828700641d780e9017a10a4a58805f002902f600c83af002a254460b81ed24c2596c02f8bd48033075c00c8bd5086e0e5400a875f03a2024200cc0bd03ae306400a875f03b2306c00c8c1d02860fcc2188be283b309b400a41d7802a1d7c87c80e8817b005407480bd0ebe43e405e80910c8605b45ea839517aa10dc00a875f03a32f5c60540bd8122190c0b680bd17aa305c1ca8437298a302a048c091155e00540e891f507fe075c1448a2b06da0ddc592855d0d4a57ba0ebc2e91641074600a8b1f03a209ac59041d181222abc00a828907fe10c41cb8a2b0ffe0ddc3048b2529f20cd2048c0e9085202420b6c01503a23e9c0b68c1901d210a42d58d1283a300540e882e9272a36ca0e8c1bb1b5200540e896371b623634a49800c82db05b40dd81d11b621c9436084651a250746bcf8014837706ec8e380e883771a7c00a416d803200546d9869f277600520a1d6b500190466aa4801480334e5400ac019002a0464afc816c823300540b081bb0286006400a80e902322fcc9b483eb2f42315208cc019002a03a40dd8e5102861c7408c894d17c6306cbf584ab178a1014bd081ec8233006400a80e9037639448c088af104e229487788ad10ea229c40883d50e3a1b7c0e7936907d65e84bac8c4518fe0144bf5920f002e50ec3659435047a4bac105836f023106ee0dd801502db05b48c041bbabf200620b6c8a70ffa006436f8d490046344c63e91fb072e0ab20a1c0e9017a00640a0c42900460dc2097c7b71c8504662189573083e1c1c1d0839f03761eec8d9886b060e031436780690cc502f614e80e8812b20443fe8033a3f644ac1418094803300540118033017a078c01180bd1902353400a80e92302229c68a87fd072e0ecc1418018817b03a400a80bd025e4da40a08bf32302229c408811919e202548a04141802a02f4097936902820a1c0a1894d17c605668c088af104e229487788a710225e9c8a497eb2876483c00b821106a203d429487de828702f400a812f230222bc41388ad0eea229c3fe887b0232076c074412f8286008c62a8015025e03a20a1c02318aa00548c088af104e2f141bb920f188902f6019802318fa352400a8d13086202f48a44119850604640a0c01500664f648c088a70ffa47ec689411985060054019802318fa31544c3943518fe18e408c9181115a050414a82a10f265ac20a0c77518fa15545e2412f9732311208cc01502c23354b4c8c7c8067008c00a80e9053a04646a68c5517e6050414180332d3232b208cc0e930fa005408c9181114e1ff40118c810c660f8cb53812e82330504141801502321c74121801501d20a747fb8be2828361f4074411981d20a740118bc52302229c45687e90eea04640eb412f85060a641844119850661f201cc729087e5b3c01c91f70eae0e941ef4015802a36e408c95f91b69046668b80e90232336c6a7812f183e10bc0ac412f9a2e353c08c8cdb002a36e409790e1060a48740ea862b004607a4641412f902644fc9c781588233345c00a8db91a9e10c408c8761025e307c0118c83072e0a243ff8a2b23f608bc1b687fb27d647fc9da90ef0bbe33aa097cd17086204bc07441199a2e353c21880e90232307c097c96b02b104666d781591a2e353c21880151b720e5c14487ff23f618243fd90ef17f63c7a00ac0e9002a36d408c8633034a2974c4586330dbe5dac27e80d68233005424b8db4802b005468b40458aa25a8200ac11910221ff443d8015183e008c9db8c82802b00540ac8283072e04ba00ac0e9016a10a452e80450c8e) (ReplayFast.packedGroup 6 0x3dba019cd4500c62bdc4fb8033009234fa019cd450106229c40887fd0046314c9b48bf1006633ba024c1492a26434402480d6810746046a2406380c634fc39c808280c7460445387fd00c627dc0118c5331020a0c1dc84970266276424480d6810711cc6a2806326d22fc44fb812f02c1018e5c0802318a604e4027d14119dd001e011800700c645b438794f0800f018c8b6870f0916013ca4686a90e8a5b04031916d0e1e0114245804f01061aa43a2874f0aee021c223979722ea17dc009871326ce04cc7218007058a532c0e680e709b2029ca2e86ef05fa0a0c00c81b106be071c8f485bb0b7e42c2053c6bf058a1d143a780130a0a029c1418119045e175c0d8835f2abe0c2c3ff87fb053632ba08cc74f002607f40d685d703620d7c076c669038d039e022848b291a61ac9b38ef903e207ac116957e800f018c8b686a9008a122ca46986b22ea17dc2bb80132f2e497417582df0432001c05884d92f9d02c6223836711aa0ef465185e121ad020e031916d0e1e459a027c06322da1c3c8b38063082a018c8b6848b009e0114c35857722ea004c04186910162175c54e40b184be048a053d6ef05fa0cfc1c140838d524972031c0230162011404180a702c2018c8ba802e816302c4031848b0b024d9c09e8713093903962eb81b081634d9c0998083008a029c05881252abe52a48bc40b1a6ce0534041917500c651da053c0630286020e031826502b9018e022848b291a61ac03193672b865c9c099841703e2111c4fc83e51f8a3d4c0c1808d227a0efa031c48b291a45d402285f7031e0394223841707ca4202022c045091652340a540458046122c0298013008a018c2ab9181114e1ff46f380ec80c7122caf98ef90a1613e427e80a7010612dc031948d288202c42c0955102a21c4c3958eb28163122c0af806380c6122caf99137002601148c088a70ffa008c0a58f0d01621edc927813301d902c60a5802309163c3489b89f901ce0112031c48b1df227e402280b100c602cc89b80e78026175c01783ed19d1029e38b89a31c71020e24595f30d2a4ccc39a82cb0a165bbc08c8bfb0c723be438c95970af2039c1408083014e02cc15340e781ce4d9a08cc023091657cc34a87350596142cb7781190c7244dc00984fd008a460445387fd091e4cac14082830bae0c2a08cc48b0d2a4ccc16595f300463c349b383ab09de08641758c96808b122caf98023025a5234022816326ce155c75f85811c860eac476870f02320b0c2b0862102a260dc115967a82c7008c245812d291a014cb1b95f313f24d9c72181330f6e058c29f855902da0754ac19427078d05b63db801300461a5446c86bf0bae36f40d88d571842106c6df4163891604b40afd48d2be6390c2c0870f0ac24d9c02296371df207dc3a8815117f61d8a0a8cad7091612dc48583ba825b008c245814b1e1a014c096414b891657cc044840926ce48ec0a596970b022b5c04382c30f6e55d471b948f2e223be427c927303021ada0a1d17528f504b6b1b947a824b175c8ba8012810f122c043855b2f1e30aa08cc7130e1e008c2458119014e2d8cb2841198e26122c08c8023024a100c02a832d01c20b1c0d08de11161049638996b9034a054407182c3062222c40d04119918e26f2076c5d7074503a6701852d295902be17480ae817345547628255291a623428481fb1c461882057c161015e00342d08d3e815f119c05780b9039e008c074800d01da5d640928119024f16b402841198c0616b447c8118824b16b455940ed8e4604945e48c230e76229445790ef01d904963018437039e1c8ca61805714ee04668c08395086e229c45288af0ffa43bc4038827063e46bc789837d2a66115436586cd240a08541ba8492815f02bc00640e9801a03a405c80ae81d30034c5789c108cd02be2d08cca8123176400940198bae004a00ac5f503864302009c1bb00320034009801501d2024429f80af1412351c2a28e651a99024600980911a9a005473280af80262be469d80190127168c0064091802600640068d3b0122168c57c4091802635240488d4b2c9a0052048c019001a004c0b98d3a807309cc8364019802a1b0c00a80393162008c00a8039002631548bf8019081632b41ca80131a960054074976f2c6a2fca01cc039002634ec6a38cad01222be4bc88cf08123005407486a9062500666a480138046006400982e918f9004e0118013003230cc00a93951902024435f86c104ea31fa048c019002630cc00a80912f3e31fa048c019002630cc00a9395190202441bb8bc506da03a404982b10346219a049c019002630cc00a9395190202441b6840b01260fcc652800d05065842049c01908623112048c019002630cc00a93951902024463f86c10dca223c877955d1889024600a82cb0d26024435f9618812300549ca8c812e7a1d7c0d88693081600e400685450382429201cd6370029004e01180190026320401c8bc506ee1ca412e80190026320401c8bc5049231fc1bb8c450dd659e201cc013002a1ca400c80e90046320462280390d7e1b0463f87310d2659e498296ef060a0ac40e24039a35e04b446181ad104e3beca9b4013807205e40488729002a1a949ef95df0d7e0db400940918032008c04881628073006401c81268123180c00c802300a252dc09240399cca005200cc0150072)) (q (ReplayFast.packedGroup 6 0x26e4c4d827e80e312cc88d966480c705840318017071615941064063802e0e2c489807f0aba1d84031807080ff058400b838b0aca244c3db803d075e460445387fd051e004c2eb83a30266023a038c3410e9e3fca032c429016a0e34312404d861e579a01ec02302c2005c3db803d00ca2fec038807f075a013400e8698809b13fcc56857b268a173c6f692fd22b21c34026407f8046004c032807f0ec2039203fc02300ca005c8c088a521de48cc006809100fe168462140918b4200ca03fd43b2fd6177cace94b680e3460445290ef0132026c9d4897312ee5d4450e4065807a008c032809901362444ba8809080cb008c02b803d02c2005c3db9181114e21ec56b8065003a050c27f857b1c162cdc03f870d119d01968c08ad7114a43bc4568775006e02cc03280130bb204e45a8406589fe2c1c28787130a7e580ca234015803a13fc2bd801500e202b427b403d802e05843218739007a050423d403d802e05843db9181115a1dd4453887b0dbe005c87c80b508521ce41998763007a0a0c489938514aa0db437286e70d7e14fc2438de9279e2a1c10081fd00b6019201ec0b50852191c325862908ea00f4a2093850a2206945438f31054209e40de81fc8077173c0094027a2de004a00bc0230076005c1f580db039e009c8c09369114e22b445780570fd21dd441390e306ee5344a558e0d0d7e14741ab820901ee0f04907896f18960c84b3c89c70f120c1414580a32639035ebd3943b035a177c2dd806b9c2a004a01dc01707d6036c234800730ae003200bc023002e2f745e081612302229c43d87fd225604cc0358bf50bae4d2c01d801280d7036c23480072aa900ee5fc873500fd005e011802702c2460445388a5102243bc0358bbf00ae005ca1d803b0d7e2f2cc09863900261adc2dd95be80d7009c0b093d9050e0a348c088af104e229487788a710221ff443d806b0c0604b40e7871d01ae2fac49b803b17d2039c3b9845926ee10cc21d84390d7e1b1c07b812881cf1ce4013806b0c0604b40b09181114e1ff440888a521de4f6406b828717d624dc01d8be905961c74146887b07aa0dec1b9812722f61d5421d86bf0d8e586c15e83210d2a000c006840930ce0cdc1f880e728c5049e013806b0c0604b40b09181114e1ff440888a521de22bc41393d901ae2fac1b9837b050e24dc01d8be90e3a0a3443d81cf024e43c422a86bf0d8e082c094d61b0642124c34a80e7001a0ed4c33839b07e1049e013873900d6180c09681612302229c3fe8811114a43bc9ec80d717d60dcc1bd803b17d20b2c49b871d050e0a34456877510f60f5421d87530dc611f428d884b057a0c840018409066e039c1da839b069a619c2a440e7926e0a1c14683b1026a0d34316856f17c1035ebf582a9287608bc3a795da80ff15d4971935d2a265ccc23a8e3901ce1912035c07f1276071c2ed85d7167e01ac009407fa302229487788a70ffa008c23181b112a6035c1854027804e04b400385a70019009e003802707d6049c0e3893b00fd049e01180271066009c1f5918128a61ff436f839723f60ab45fa894100ff01ac00c402782c2460445290ef28a61ff40e786df0c061d849a997a1000e00342ae812f024e1c74094839723f644ac14682ad03ea2fec9f5802717f2177c3aa86bf0df21bfc16e807f05ea51ac71e8187049504a60948bc0824f001c00697a128a64edc2348126825310c4094412f800e003423485ad029d04b609680db804610ac0d79181114a43bc453887b025e0514144814d26a613fc06d88d108ea1914314814a82a3229c3fe891a829b2044009984f0bb20e5c5a08c3f2b750516011842b035e4604453887b028a191431488d126a6050c27f814bae26233cc1087350aea38620a2c02308ea10ac06d81438026050cbfe40db81b644dc38985fb266d050e8c088a521de004c2ec8139969e53745aa412f8046460445290ef114e20443fe887b0c8e192c314870708ea0ecc06d80130bb22d3c1598b50825b460445387fd07d62d1c5fa81c7115e209c40880232f5206c2094d207206a22da092c007015d035e1438158814f356c05380d71a4a402c1cb8da126f61c9ca07875906da22ec46187fd102242148fd9573176e0a0c18283171166309208cd2c5274d035e692900b1b421c9c06b8bb70046323c84288c302321d6206bcda11a4a1c9c6ad8023191e10c41cb81250eb222ec4618811104e107422a822f01ad04966ad84310046323c08cccbb28ae19a2073c6292d7d03660a297a681af34943fe912b026606b422d81f8814f008c6474087a8560032041ce6109ce0032031d7c90c4d012654c856d0091013e1f48ab280932a4454c8a9f15420e5439789b2806711cc0248d4305d234fc01980630026013c1448bf12f0e0f24c38406380661d744fb85d71a7a1574094404f85d234fc677897f111501260248d3d0dbe176c2eb8b8101b2004a024c00705d2013c019875f001a34fc9ed80330d26012405b404f80661d7c8c5804f02ea02da027c007001a0ba469f804991aa0fca019c02318a635140198d4300c6013a019cd45000e02bc0248d3f00662e0401d85d9016e33440094063809234fc6a28007015e018c3158bfb016d018e0998d450e3a008c6299181114e012469f80630762059a031cd4500464f6462940499a8a001c0318af713ee) (q (ReplayFast.packedGroup 6 0x6a603f803a834b0d3c35f86c102c2015c982400d899e00320d1c4a100190686251800c831f12940064187897600320b5c5410019058e260800c82bf151c0064151898a00320a7c4cb0019052e23b800c824f11e40064125897a0032061c4cd001902ee253800c8137166c00640918b6a461a009c5d50025015e27f801280a713ec00940438be6004a01cc043001900be399816a8033055497b400b805e0d3c00580390361002e00c802f069e053c00580148073375c00a402f802a00e407380530d7e00bc00b80b509fe4f44abb84750a7e1b8c448888f10f62044877864505660442029c015085200e40a784868073053c01c80151e5e390a01cc013005e005c01c816100a617a40974053a84e384c8e5801480731afc00c81b10026053c36c86db025e1c9c2f48755002a22ec45f8a8710c21dd4a9b81ad0dc63c9429f84f12aed00be14e801480570b2cb0d869508210056003800d00724ae4011815f002a5a5c14782670026176409380570122058c1748017005e00ac01c87b70136030c092402f8bb200bc393814b02f2054430196cf087e22ec45f88110eea59acb1f8305036a03bc9dc86e50a8e15041a284930fbe115c04d4015804600e40a8808d002a004c05d8186802b5dcc95c80530d3213fcc099591093200c4be880152059061e01185d9005e015c0158091072e10fca0b40bb811a008cbb980070072061c00985d90175061e31c8053093228f20afc03900fa0542061c28908361afcb3c830521b2072443b87ea8073054401c815f01864d4a01cc007001a05841748017030e0a3c00985d90071061e09385d9051e004a0afc151051e004c2ec815f030e4d4c093418780261764003800d02c20ba400b803982c600e2026d30502c100560268015006d05461478150830304ac2f2803282e7164c7b0416f8b1e16447b540ed89ca140400640c181820032072c02301c9029e07681b0802f005c05340ef802e03ba0b6c0172b31023600b808c8143005c0504167802e06a205dc0170175029600b80a482c7005c7c94161802e07520afc0170c21057600b956e82b3005ca3e4151802e51ea0a7c0171341053600b899a8297005c4944145802e25920a1c0171429050600b85b0827f005c6d34139802e343a097c01718f104b600b8cf88257005c6ab4129802e3582093c0171775049600b8b4a8223005c62f40e7802e313a06dc017196d035e00b8c2881a7005c61040b9802e2ff2059c01717d902be00b8ca6815b005c4f6409b802e2e32048c01716f9021e00b8c148103005c5e64057802e2d7a017c017174500ae5b5801780ae00bcb07802b00ae001c00b93e308cd00ae01581250136102400380570102121424c80872246065422085830e1e5aec3294087805600bc04d8057000e024404084992886380c0928409001a021c05682f90dea373a056c12501360b0c05740878056049404d8409000e024404084992886380c0434081805e04942048057000e02040568fb105961a3c17f40ad824a102400383db001902060158007012220fc0408e03015900be01780230122015c01583cc805f005c17482830056460445380b3026645bc01740b38ffa005c02b86df0056008c1dc812b16b5015e1749181114a43bc45388110056008c00b805700262e1c2ec97f901ae2dda02bc017230222bc4138091004602cc0a88c591792612402b40b3802e4604456877501222f9c67a8d2329a20f0435f98131a41028e2e880128123001c05182a30122028c1518295015f001c00680170b4228fcb4b40a3800e003400b9809315e028c56b9809024a001c00680170b4228fc3db966c815b2b5c003800d024a00ac01195f30b02162409e870f0af21024329819107b5028ec048007001a005c5bd98ae8137001c048c00d002e62ba031c50326ad00ae003802b0e1e0ba4006801722aa62ba015c0630932001c057802b0e261c5c2bc857f2d722bfc16180910172026c05685030a120b242a9855f0d6a1aec3a7976901460f14b4281f8815b001c2bf80b9015e0b0c38996b90af2126405680a30c4208045d481fa81471c4c12780a2815b1c4cb5c8579000e02bc3a798250c4e028e0b8825703424cc429b409ba6a64f8c04bc55d03e9024600382e9002e119a015c007015e3bfc0158429011e573c721408f88524d4c1998e428057001c0578eff00c6126417480232c3a390c1749181115a1dd400b809b0056025c502895d248a38c429f86f121c63a9c3748a7c80ff15d4009406385d2001c0068017291a62ba01fc76123fd002e05a90f90852002a01ec0f5007d007631c96b9019a0374186840e803724f40064017807a628c01e8161002e001c8c088a70ffa21ec3db801b16f60074099813f076a1c1c1c98449006e19cc52591c314e900765bd87b728e1006e01e83af00fe018c00386430e72007406380d101a6035495c96b925c619bc00d825b27c21aac3898013071e02441ff401d807a0ebc03f977302c2018c003800d230222b43ba88a710f60f54047801d022215e459b80a3051e004c14f93d930ce1764146828716e22db448a8b792f46129c0b795bc814700f40b0808f003a005c3db9181114e1ff489581332a6902468c088a70ffa00f489581330b0e11d403f88a521de21ec2ec934b0c8a2cd45c4408f80fe1a6400985d9000e248a03fc0170852) (ReplayFast.packedGroup 6 0x17a40ee40d380161d7cb2d80d30d8205d49ed8c3881a7002caa48c3a81734f9c10f92e4816b5e0c00540af80161d7c30f81af0c4502b6205800a814b1c9439380b681431aa4005409d8d3e002a04cd0fd020e447a04bc1b119be03cc6dd409580623f0c155408fa34a06a2046d6471c11021e00592f30e921c3c05140658bd20192040c081024a053c72c40819cae0544853407d9c8e05440a7907b2a7e41e2038c1e504bd01962f18b1480c7049410d40598d26002a02ac6a50015014e86481511ce501360e381b12f862e7a002c00b0ebe007421280252c5a188c0b4802b03b600142c4813d0b0204cc02c80550e1e44ec3a482f306760c14026840b01260e9a026c3ff01e217642188a94800b002c3af801d004a188cb16842502d200ac0ed84750a12125c0028e3f0afe071402886930093002c9ed8e7d1cf60122002c00b004a58b4281875f0c4610940b493e30056074406e9521000a44bc9d040058016160c2128a1702660094b1685090a061d7c311816927c600ac0e8822903b6001489d874905e64f6c19d8305007e11fc1e5403fa08203c2002c00b0a1208a406e870d0e621ccc11c82d1000a1d0401cc123208203fa002c2bf20820012015c07f29de004a012c03927ee4b6200ed1f50015005e04c809c80170ba40054015a23606a2005c015003a005c01581e3001600940118111025e039c39380ef00fa4d4c0b0862b012e4fac2ef940f0eb20db445e803f10fa3b52012c02b03ad002e015800b009a018a005c02500150136072802b800e00ac0268d9b00a6018c03284b300ba0d0cb82406582b21a0c00e90930b5210240ae84472159018e0ee811f0a7a1002029c04d0056014c08f86d30801014e003804d1b3601c4015801d0d06056484985a9029245542c48713219a018c17b90c9018639b2026c02b000e10a405a90f90ec60e14ae4824d0b5100ae029808f0102019404380d906da1c9c218801d002e00ac03e803f02c21afc31594690ead00ae029808f0102019404380d90e4e05142188397002e11a4046800701ae0dec1b98095050e00aca928757277208cc45d816b0fbe29b2015c6bf0d8201340b080570056505c0504095aac2075487b40658862005c1448a2b1f4a47ec1bb81ad10021fec43990ef00ca02cc03e813e811f11a4003808e8103020400389c1011f0234049813881032a3c029c0530066001c234809301190196069801680a7001c44d401d802a0204029801d00ca2a3c0038033025602ec2eb81e680cb007400a80530852020424f8007012a02d44e08a8f101202340a18033308e02ec06d80a502c10076032801d0272058400380ba80cb00540968053085202040ae8447015e023c0a480ad02da53e41418064815b00544e08052811f105c0b38324803b005400e828300a6001cb5790f90f6e023c3b140a59c861cd4018835d07522e141798326803b005c00a808100a602d405684290686007412680a5150e54dc50593cb167656c491a813307722004439864b08ea14442c08a0104f102960e385d703bd014e040849f002e029405c8139000e02ec0b080530e2601fc09493b71175014e00a80b90102005c0528289022a11a409a8139000e02ec0b080ad093e49f43248127117a04a40294135825a02bc0b391b680a71cd486e8719090a014c7644129825a04e414485e91c8253e435f9029015d049e05c8007027202ec31c8160822b005c00a8081014a0a2405c812d000e04e405d8161015a071c0b694f9015e175c03f8f108173020400b80a5051247ec3fe88210ff643bc4008873000e02e42188fa5309206b4059813f2116034e4e18160817302940038081002e0a248fd87fb21de20043ba887300d200cc05d81a1034605844458187024e191c31780b902521b8c36486e70d7e01341bc802b09e2015c0ae89b7029902e603e921d0da206041b0841081671c9c3ac85df0bd201aa052c0150102073c00b80a5017202cc043811501a611a4046800701b21c9c03481a1034604d43ac87570bbe17a42f7834b00d606b47d289dd0cd20a1c14680f503550366a0780d90bbe17a40d6806a826b22ec46187fd1022209c8fd912b253628e4ad08287008e04d41a2820507a10456034876b202a5d2c1108381046a03d445d87fd102247ec8958a39008e0454003813b03421e8cc02408183d6008c005808083d7008c00b831503d604bc073800701de02ec03e816083d704bc0d885d7000e02ec0f3c1df02c1078e01181110862039a0efc343023f01fc02b811f03bb015c0d4404d8d7e1b0402641dbad0607420c0c0db03025b3a0ecc843100506ae09a83f080bb446c074850a805f4eec16b802f00ba0ca402e90eb035612149d18e3883574eec16b840d21d61ccc38c924907fa15fc874822703561d3c9ee97aa83af008c00541859eae06140c18e4f22463f2a0d2d163195d057e0618e4a829b1c9c2f4915f1e49052e2ec807e81df0d3c003808102220ddc218814d08a653aca768821104a207c35f81a50d921b1c077815f10f620444e390ef060a0a2c14282b3083e26dc0a5864483ab0c14077409d813a004a0e8c6232a424b92050c2831fd202820e6cdf902a23d520e4ce771ce2383a0e2c5890c4e188c87e964915b5070e7689061063a3ffa0e0c503023d06f68c691e30ad106ee0998026835f186408588fb00d5)))) (q (q (ReplayFast.packedGroup 6 0x2c200fc01f006a033c01680310ce612bc066806c807f00e417b803d803e00b401880cf006a00e408380fb0a1e19cc005813901962a2425780cd007a160cba4803f00db05a4819403fa51a032c0368035019e12bc01c80fb001600c413b86b1025255d40bb8e7d010a260c78a8e7b153100f60998039020e000400f802d0062033c01a8673001612bc0828023019a4a3401e80a501b2036c8198085060a00fc0b18093043600ca01ec0cb0062024407d874f03fa021450b4039807a002c065803902aa05aa01cc0dd007a033c0608101004600d400d928d0962002c0658031005a05c4281855f00be00e201ec03d003e00d40168e3901b602b4161928d07f100f6065800b00aa05ac01881770046033422680cf006a037425880ab0152285c0138adb151241040328983010e00f2055c55f027102a605580cb001601540b5803102ee033c01a80dd096202a407e810f05e60cba07ec50301f902a605580a90a1d05ae03490308153032cadc81a9012202a421340fd8196033422680cf006a037425880810b0205b403f40dd819e00d4257816880a7014c043c0c302c639b2005c10b020600d406784af010605a40608055021203f4655808701d603740b582c30ac2002c17c416b82060424b9590df16ad021e0858035019e12bc01180cb02d6021c0a1825925ca285c01340878206049c8c680cb2562033c129825f00d2069c09380870bb2175c9288983173d05ae01a80cf095e040c085816901820154093816b1956095c0ba80a50e1a1ada0bac2ed05c24fec2c195950ea105ae8c680cb256205a408581030106042406790df04e20be40728069272e15fc03f92e5028605ac0b6c5d7077905ae33289832e4105a606c80592995059e29c802f896e49fcbf4400b805e002a027c04f00150596bf9800a82ab055400541318262002a0b0c4450015017e02f800a82bb0d7c0054159a1a6002a0a6d06f0015052e7ce800a828f62c40054145a34e002a037c06f0015050ebd2800a827f5adc005413d924a002a09dd3bb001504e6b16800a826f4fe40054135a1d6002a097d507001504b671f800a82573f6c0054129a5ba002a093d3db001504568a3800a822344b400540f38e9a002a077c745001503ae3a1800a81cf1d7c00540e58e82002a071c73f0015037639e800a81b71ccc00540d98e62002a069c75d001503463a5800a814b1d2400540758bc63652034c4150015006600581ef0016444c04486a9229a5e34b1280e1019e037c79d80192aee0e42030c09b036235546a88caf1aa6584c39486c1072a18ac2c59246807b2c6ca1380b68003002c052800b292e3ec4068909102a20494727909d21120bd483080d305c60bbc28380031ffe4264000803d1eb2036c83f836b06c6427c823865d2dc500f684881511c9e034484e82e305de3ffc09290890a0e426400080dd08c2000c134844105ea41841ea803d1f9605dc07a80031eae3c2c103836b0952427a01ec00304d201a40ca81991eae3c2c78c811306d6011c1a6909f0fa60182000c1511c9e034407183d5000206542278f0a8003038c1ea851f213a0544727812505ea4184001834701a201d47e580f500023d5c7858593272611341118f9a800303d428f8269068e01a403a81911baa3c6483f8047091a03641048001007a46d43e5969300c24f1409b829281c742740a88e4f05ea4184001834701a23d643eb87d50cda036c83f80e31f9603d47db82030895038e03a819503323d5c78c859302c9036e230834701b203d47e5819503323d5c2408f1881b346743ea851f1f6e12441048f57032a3f2a069c00b213a054472786a5213a0bd4c168ed120c201a406882ef1ffe070c1718003068e09a4b4896690de601840c7909f01a60d941b5904720fe32c421a87dc81a70f5400183470dba24048f1909b20fe3c2c10b8195117211447e540d18016023c057909102a20494727909d21124fd415282f51da2469c17182ef195641840018fff0c6a427a057cfb1011f525c005407580ea023c057818502f902be0578fcb00ea393c790818b1e3102be03a818d1c9d023e052800a80eb002c01180751f9605e40c181891eae3c6446396212c5a034402f40758016023c0bc80752c52562410e83f705c64eea03ac00b011e0f540bc98b10e8e5a7c9fa82e305ea3ffc768800300ea4182047c00b020605e404798b127e6581c7ab817f1e310296354909c811f002c0bc9629043a087c84d91a7292e2becabe404381be033c070852f011d00569788014805705d4005401780160e643af80170d4a57f200bc00b07321d7c0ba82e927b6005c0198c77016e31cc618843702965d8a00bc00b073205d405282e90ebe001c00b8c5d18b6316436080bb0c56197cb09887d0bbe224c8bb40178016001c1cc82e90ebe05d49ed80a5002e01e46488c8d017618ac0699469235d005e069800b0732001c3af93db0bb2005c03f802700a202bc0b482370056004c48695230c4e1d440758bbc802f002c20a97830e1e005c00584152f061c3c2c0872701b2177c02140d980161d7c30f80d78a0606a2021c00b2d2e1054bc1870f0b0211d42c1875f128a0ba43aa9135117622fc29f887b0eea189cbd2982529a21b940cc804301c60db416082f905060a543258bc881a7002c35f83990ebe1d4419981472d2e014411b80d30bbe) (q (ReplayFast.packedGroup 6 0x514c0b90311c4a0afc047965d1bfe003403e81cd000629bc109801106a60c6c120924a801f002c000808f2cba003400280e70c46177ca9d8157057e01f40e6800307b2509c56e400d801600040a2800f302e06f4006808f1f624ac400b8ccf0136337a00bc00b00020514c0b95b9086e00140a28fc5130642043068d98801f003404781450046039c052870f001e324467383950b0604748b5400f81ce0294387800b0002023cb2e8111001a001401e81450b02160c311952108ea04cc0078ce300f2333c46280bb17b2024c56f953b0a12021417782f50676104c10d400f81ce02943878583026600340a28023001e02eca9c8c76801f039c052870f0b02002c000808f2cba00147e3800f02f2063487e8e4a801f039c052870f028a008c007805122aa005c5ae400f81ce02943878583026654e4006c00b000a023c0a280231aba32d462e800f01ce0294019870f0176024c58086230b02160ca9d8475026601cc8a781d90019003e0a2808f1aba002c00098171aaa3ec401995b9017662ea005c00b0a7e001401e8145001e051c050801901a21c3c00f8021007201045e88f5a80832ca4bb18b2c8073002c29f801f007200142238fd48073002c007814725ce007c05090828043007c00780a101e61d3c0a3800b0a7e0064002808f007200849739082807301ecb0f8a2d1f890086007800b0a7e00640508147000a023c7ad853f00122caa00fc00f014203cc005801f02ba028429f80050011007e005853f001e0064b1e8147014200147e78f5b0c2a29ba007c00b0a7e001401e808f028a008c0078475027254fc00f81630186185484a8e4b05ea0b8c82e800300ce007410d92e72126082c01091e324ca425a010c6e1012e0f9a00ec0610065003e005808f0082058c84384b523c60072005c08f008a002c0208163210e12d407080df08960072005c13b011e011401082e30006002c17782f5000a003c00f816301ee019c0a583d520ba3ff41a38f590faa59a47668507211e145c18d820b040e424c7aa86830322009a010c02102c6003c0af400b82960114047802300be0354337800a804301040618e48803b058c843853b0a723fba002c01d000a00840508039024e052c3a7956504c200fca46808702c60002043c50927b900e600e80050042028404791e3007221bc03e403faaca05241304039800a478c00e80210142023c7d891230b06162438780b5014a09843a7886f27ba00e42848000803b00fc01080a1003a030c020808f1f62001428a80cf210e392c152912305ea0b8c0bc81951e2e160c82e80031c6e3d5408980f9068e478c1c4821320f500fe01080a1003a030c0478fb1000a0f548f181cb1eaa392c1719638803b0084050808f1f6200140a28001221a14ac02190930b72423a002c005004202840478145003a41cc886825504a212d40458151010e00fc2208503011a06a2043c0870169022e01080a1016a1c3c1288255028a4434c1e90931c96053c84384410a06423c0d485c32c8e3e5a01fc12502a2392200ec001004202840b1808f00160b8c0018005033206540bc8145003a4994bb4808b0072410c7aa8f471e2d007601080a102c6023c00582e300060bd40028199032a00740bc84471f6200e41a9803e81170284057403f80723d5484b8f1720ba0f64109851d007d007600280210142023c0a2813520e60004005958903320b8c276400b8082030c0b18e4924ee392a002c01d011e008405084b5007a0514011808b04be4fdc07381430296609435692e5001604240818027000a0b4464d82f88117007404580e702866094972946d004d022e011808b024e5b0402f408b803a023c01080a1096a0514045800b018e390a045d03d04a657347d7806b00a60a94b03858880a700d402985e911a902268c692e8803b00840508145004641cc07380a50e1e02242c1908d0039022601080a1028a41cc07390f9004a0072010c14502220224ab28021000e41ca010c111011255940478021018212d408182a501d90086047811101e60224ab2825304be04ec9f9814515f61d3c010978d2aee04ecb12802d05aa0b6c3f7408981a21c3c088808f028a022400380c122aa496a044c0d1010f1c3cc1e403bb02e56e42b4852b007501b6088813b011e0d9ca0685d7048d0086010806d01a21c34387813b011e05144f4836901150086036813b022200f404781450046021cc6198c70212625491e8253012200b425a84b70112008417f40918046562404a8176810f04ec01e8023010e3f0c33d8023007a01b4068870f2e5e0abc137808bb07a0c02043c06d01a21c3cc1e830280db0444ab2808f2b9a04ec0a29109004600f457d93f304a6034412f8f3b02064ba47d7808705f60b4413b870f01e61d3c3e8808b00da23b42c140878042373425b802c80db06fc79e9082807f03e4256403d813a074c068403982c641ea016c447005900d601a80c302c6396201ace5b02a242aa018c039020e041400580d300aa1c0200fc1631f8d002e00f8039020e002c09c80cf023d00b61b38ca311aa05bc86b401f819e00e4083800b0272032c5448035095e0334018803d003e0bdc0ce817102d204ec16f86dd0161007e01e80cf006a00e408380fb0a1e002c09c80cb151212bc01885830e1e00fc00f82770d624ffc0168171027602c2016c155032e) (ReplayFast.packedGroup 6 0xc0d68a650012260c09980290b12160c09695d309a6037c257401b827201ac01381ad02660022007c6830bbe0ebc393875911761ff40dd83a28007001c00140099faa029a001c0e701a6004400193f5001e0264004400f8022000c9fa8e028013000c008805b001a50a402180e7007a034c07682a5019a033ca6f8f07003e00b2001c003001a0044a14800f0086039c56b803100365c1400a929f23c6048c004806514de42e200dc0030062126406980e727462b5c00d8043007a532c01b95350c72559a018c0e701a601740414003801a006c0089429001e010c073803d01a606f407494cb0006020409190408007034c07393a315ae605cadc80e90086126428180372a6a06a40908002803700340089429001e010c07380d31f6203040de98172b722b5c00d85030a12048c0d480ff0bae29ba007c04301ce034c00e801107f6003c060402b886e04540088b1b0056016455689a7252a0a0c98a8b16805700ac58a85db21f22a62012c0230096009436086bf18ba04ac02580250d82317406983d50cb21afc008816500aa014437c86fb00d20e1c01c803121ae1d4c346937d1baa048a025c0250046004402880070d82012c0498c76809700940118007086e0f5432c86bf01a6059402a86fb04f600c434690d713ca088c9ef81b10bc601aa012c025009615aca538475285e22044029169229d012e31583950e4a5a2c8cf87fb07dd00961ea86c10cb21afc02582e91ab2034c02a86fb0df200441c3803900622bf4012865d00ce04f403481b9219a1d4c3468dd5089e03247b540698a5a2304258846f0d690096174804b0d7e1b046ac805500222bf406986fb006200e41c380250df2281436586cd0e4a3fac71a80690ea640ec5398a8304523ee411d8f4a80d30f5421e902b02663754227838e80cf004457e8d59072a0f540ad8d5100663284a62404b85d210dc02583950d821afc0339131101601a44118d2308a6034c02a965480cf10dc1ca86cb0d9a1c9432d80671026204489f880b1042568c22a920500d9019e39286cd0d96012c033865b00e2004403a83ff2cd601cc18b941280eb1c9436686cb0096019c32d8071086e0e5436086bf00c63c4c0398d231a16034c02a9655023101ce2ef8437072a47dc50681ad10422274ad4856b014501c61ca83b3017a46dca7c94450ff6082c1ba91e710ae046c2ca8359047e101c2e091f71a1501b621b839510262064408913f10fe230c410914f022e3c4c22a807708a501a6404880b0ffa2044411809e80971b0435f804b05d2356409f8bf680971afc3608069072a1b2c36086cd0e4a1afc03682e9086e004409f8ab312b2012a036c437002201b4c048ab712c2012a036c011086e29dc598804b80964e9a034c069182660246cf406985d204fc607404b8eee202c46188230eb21154025845280c70e5445d88bd11861ff44058827076a232cad140618142011401a4001a17a000202fc1930001016e16f800080af06740004053833e0002022c2f70001010e075800080830394000403d81c6000201dc2f3000100e6178800080630b64000402585ca0002010c2ed0001004e02d8023002600040cd81e524f5004e2bf802100ae004a010c001003a448c01080c101d6066c3a881f304be02e40a140218002448c011857f0336042c28192cb11f6004c00180eb0ea207cc012842a800707240a88002803b016400e401f81b24a9200ec001015a036407780e70022097c00f81530039007e06c80ef01ce0044044956504a600642c485832a26056400384af27ea1424029401d81ce55941298019045e04cc2eb81b10746071c1de80a70ff6535c2dd90ef03490066013807100d500460348000801f039c12f93f5224619d2006c0ad0001002e15b834b11ed00163158005050e0a3407a800b051210dc1ca8729001a019c1f088f710121b0444e837f0ff218242db8854801b03d4002820b072a09f406286170f8e182445d88bd048a1ff440598788017082c1ca87290a52179c8d788bb117a1ff444e880b229e568c0bd83f50f8a5d12002c62b086e0e5439494f91e260f748a1939b2cb60a1c144828d1176019c15b820701ea1ff48a7920507ea1f143fb831b048a0dfc2a194268007431486685c31f51000600380030296051400580012746008c02f981701b65a5c01882c3075215a41fc80e10895000e001808f00660014006809b1aa500360a28005000600cc047803d004602ec00e4005800a039c052870f0e1a005c0058001011e0514a7783c28007111c00580010022041c04781450006442c29780b50e1e1c34ac385808007002c0008011020e023cb2e8005001e086c031800d007a051401180170ad2006400182e32a99000e00085312cba000c02140198b26026c2c780bb036260641238322800702dc001865d21464f1403a4011801600040028145002254ec0b5981701ce5b22008c00f001a50a4008401781ce188a008c00500160004047965d04360544031803d057e00442c98f4d1be5004605b9767162d003e0058001021a051400782f505b6044409b965f1c2214ac00881450222002c00080d10e1e00ecc0b808f2cba11040bb806c802343f4484400f801600040868005028a003c06881110e1e605c708803b2062389415f80652141003e1b6800b0002051416e800f2ffe1454002800b0002))) (q (ReplayFast.packedGroup 4 0x544857400b888e01bc0138588800b008c01981c7199206c4c1a8d950e52009405f938b2a4a43dc00588c3210a0012015c023001204e466481b1001e0ba408a8d95016e18ac0f481611819003e004803319921ca400380230362071c0018d99001e00ac02680630eae1afc0a690f91b2a4a54606400f9b32332401980b72aba00440318b148013001c0048447001e00c201bc52f038100c600180ef0e1e03642c18fb1006d003e2238041001e16042c487172a9e00ba007c041001e111c2688011285204bcbc58982801f111c0078017005200c401e8021004f005c2c18e23004e137401184750052000c0088059013a0714028850903f20122010c4dd0046111c099805f00020f2c008809d007600840788051060a1424751833b009d00f60378037a15e017c0b94031888e003c00b8029000616242c0870f01de0284017c001010100a600184d12fd204c2007c01d0c32072c4c1852d005d00262238009001e007e00e80030c3e059c030801d0006187c0b3806f01da001c009400f8012111c00e81cb001e001c7d88983006a537c00dc0530549003e00e85810b1201fc01f8683005e260a004c13908ba04e40e38447075e003c00d8009003e06cc0da81b70bd202cc7eb90b511761ff418583a3008e06249409742803f17a47d040098272) (q (ReplayFast.packedGroup 3 0x2406080570072016cb0380cd019e537c38086dd00590026001800501de1c3c2c080010c06111c01b800b03c100160048001000a175c0008603088e01fc00a8045006a00dc06b40098082000430184470b021c5c03f80450d060024005c09b11a900267ea954f010100060038001000b00449de4001888e00240038001003a02dc00582e90009002e00e81cb1f62007c08586190016162400d86650282216c3d3800f02a242b47ae92fb1e35003e72e8dfb25f63792005c01d1f62004c0174001800e111c0158021001e005c00580290001008617481150056001c0048447016e5974002800b000300bc00080211cbe) (ReplayFast.packedGroup 1 0x1a000430180030022559412985d70031000e00380010c06000c00280ef0e1e03642c18fb100be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36331 : (runProg 6 (evenMask 217) (s36331,get4 s36331 0) p36331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h63 h64 h84 h93 h96 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,(R Z7528 u28 28),(R u1 Z4 1)⟩,⟨(R Z704 u110 110),(R Z4446 u96 96),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨(R (R Z2453 u107 107) u127 127),Z6758,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3783,(R Z7738 u28 28),(R u84 Z181 84)⟩,⟨Z859,Z4687,Z859,Z859⟩,⟨(R u106 Z1740 106),Z5394,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,Z6910,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z364 71),Z4031,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1021 84),(R Z4835 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u117 Z1914 117),(R Z5526 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2930 u118 118),Z7059,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨Z551,(R Z4279 u107 107),Z551,Z551⟩,⟨(R Z1207 u20 20),(R (R Z4982 u96 96) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5693,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4486,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5296,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6797,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z268,Z3841,(R (R Z7766 u28 28) u52 52),Z268⟩,⟨(R u84 Z902 84),Z4746,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,(R Z5425 u93 93),Z1767,Z1767⟩,⟨(R u84 Z2708 84),(R Z6949 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4877,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5572 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7145,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z593,Z4308,Z593,Z593⟩,⟨(R u57 Z1254 57),(R Z5024 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2250 44),(R Z5805 u107 107),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7641 u52 52),(R u1 Z40 1)⟩,⟨Z778,(R Z4602 u107 107),Z778,Z778⟩,⟨(R u63 Z1571 63),(R Z5328 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6834,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3885,(R Z7810 u52 52),(R u7 Z309 7)⟩,⟨(R u84 Z944 84),Z4787,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 Z1823 44),Z5449,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u63 Z2830 63),(R Z6982 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z472,(R Z4204 u96 96),Z472,Z472⟩,⟨(R Z1128 u118 118),(R Z4924 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2036,(R (R Z5620 u96 96) u107 107),Z2036,Z2036⟩,⟨Z3106,Z7208,Z3106,Z3106⟩⟩,⟨⟨Z632,Z4350,Z632,Z632⟩,⟨Z1322,(R Z5195 u96 96),Z1322,Z1322⟩,⟨Z2308,Z5855,Z2308,Z2308⟩,⟨Z3469,Z7439,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7692 u28 28),Z88⟩,⟨(R Z808 u96 96),Z4651,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1672 1),(R Z5354 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z6856,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3998 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1005 84),Z4811,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1860,Z5492,Z1860,Z1860⟩,⟨Z2888,Z7008,Z2888,Z2888⟩⟩,⟨⟨Z514,Z4241,Z514,Z514⟩,⟨(R u71 Z1167 71),(R Z4952 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2072 102),(R Z5650 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3304 126),(R Z7263 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4396 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1365 u28 28),(R (R Z5226 u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2402,Z6737,Z2402,Z2402⟩,⟨Z3521,Z7482,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7547,(R u1 Z9 1)⟩,⟨(R u7 Z713 7),(R Z4450 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1428 84),Z5256,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2458 46),(R Z6769 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u84 Z187 84),Z3789,(R Z7743 u28 28),(R u84 Z187 84)⟩,⟨Z882,Z4703,Z882,Z882⟩,⟨(R u106 Z1746 106),Z5400,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u84 Z2696 84),Z6919,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1046 u53 53),Z4842,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u102 Z1963 102),(R (R Z5552 u93 93) u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4285,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1220 84),(R Z4986 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5705,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3373,Z7338,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7602,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z4494,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1546 126),Z5310,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z6808 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z287,Z3860,(R Z7774 u52 52),Z287⟩,⟨(R u84 Z906 84),(R Z4771 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1787,(R Z5431 u96 96),Z1787,Z1787⟩,⟨(R u84 Z2712 84),Z6959,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z427 65),Z4113,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1105,Z4883,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5579 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7173,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4319 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1276 121),Z5033,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2260 44),Z5817,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3424,(R Z7381 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7649 u28 28),(R u1 Z44 1)⟩,⟨Z783,(R Z4611 u107 107),Z783,Z783⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5334 u93 93),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6840 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3939 u107 107),Z7824,(R u71 Z319 71)⟩,⟨(R u84 Z950 84),Z4793,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1831,(R Z5474 u107 107),Z1831,Z1831⟩,⟨(R u63 Z2834 63),(R Z6990 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4218 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u7 Z1137 7),Z4934,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),(R Z5626 u96 96),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7224,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4371 u93 93) u96 96),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1331,Z5202,Z1331,Z1331⟩,⟨Z2334,Z6714,Z2334,Z2334⟩,⟨Z3475,(R Z7447 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,Z7699,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),Z4662,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5358,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6863,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z336 7),Z4003,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1009 84),(R Z4818 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1867,Z5501,Z1867,Z1867⟩,⟨Z2910,Z7021,Z2910,Z2910⟩⟩,⟨⟨Z519,Z4247,Z519,Z519⟩,⟨(R u71 Z1174 71),Z4963,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,(R Z5675 u107 107),Z2081,Z2081⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨Z681,(R Z4412 u93 93),Z681,Z681⟩,⟨Z1375,(R Z5230 u93 93),Z1375,Z1375⟩,⟨(R u63 Z2413 63),Z6741,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R Z7576 u52 52),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R Z4462 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1435 84),(R Z5280 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 (R u44 Z2467 44) 46),(R Z6783 u28 28),(R u46 (R u44 Z2467 44) 46),(R u46 (R u44 Z2467 44) 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R Z7749 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),Z4736,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1752 106),Z5409,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2700,Z6926,Z2700,Z2700⟩⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,⟨(R u117 Z1062 117),Z4847,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5559 u93 93),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7100,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,Z4291,Z574,Z574⟩,⟨(R Z1232 u96 96),Z4994,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2196 44),(R Z5793 u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3380,Z7350,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7612,(R u65 Z31 65)⟩,⟨Z761,Z4506,Z761,Z761⟩,⟨(R u63 Z1557 63),(R Z5318 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),Z6813,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,Z7784,(R u102 Z291 102)⟩,⟨Z917,Z4777,Z917,Z917⟩,⟨Z1814,(R Z5437 u96 96),Z1814,Z1814⟩,⟨(R u117 Z2761 117),Z6968,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z436,Z4191,Z436,Z436⟩,⟨Z1113,Z4891,Z1113,Z1113⟩,⟨(R u71 Z2013 71),(R Z5591 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7181,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z605,Z4323,Z605,Z605⟩,⟨Z1296,Z5039,Z1296,Z1296⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5823,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3430,(R Z7409 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,Z7655,(R u65 Z64 65)⟩,⟨Z791,Z4623,Z791,Z791⟩,⟨Z1614,(R Z5340 u96 96),Z1614,Z1614⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6845 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3982,(R Z7832 u52 52),(R u71 Z324 71)⟩,⟨Z969,(R Z4799 u93 93),Z969,Z969⟩,⟨Z1845,(R Z5479 u107 107),Z1845,Z1845⟩,⟨(R u117 Z2852 117),(R Z6996 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u106 Z484 106),Z4224,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u7 Z1145 7),(R Z4939 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2057 102),(R Z5632 u96 96),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7246 u52 52),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z653,(R Z4375 u93 93),Z653,Z653⟩,⟨(R Z1339 u122 122),(R Z5209 u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6721 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,Z7454,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5383 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6872 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z4020,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1013 84),(R Z4823 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R (R Z5513 u93 93) u96 96),Z1871,Z1871⟩,⟨Z2914,(R Z7034 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R Z541 u107 107),(R Z4259 u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1186,(R (R Z4970 u93 93) u107 107),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z5681,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7298,Z3328,Z3328⟩⟩,⟨⟨Z689,(R Z4423 u96 96),Z689,Z689⟩,⟨Z1384,(R (R Z5238 u96 96) u107 107),Z1384,Z1384⟩,⟨Z2423,Z6748,Z2423,Z2423⟩,⟨Z3534,Z7505,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7589 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4478 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,Z5286,Z1461,Z1461⟩,⟨Z2489,Z6788,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3832,(R Z7754 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z894 84),(R Z4742 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5419 u93 93),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2704,Z6931,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z398 1),(R Z4071 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,(R Z4871 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z5566 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7132 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z583,Z4304,Z583,Z583⟩,⟨(R u57 Z1244 57),Z4999,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,(R Z5799 u107 107),Z2215,Z2215⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7617,(R u1 Z36 1)⟩,⟨Z771,(R Z4594 u107 107),Z771,Z771⟩,⟨(R u63 Z1562 63),Z5322,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6829 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R Z7794 u52 52),(R u7 Z302 7)⟩,⟨(R Z938 u20 20),Z4782,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R Z5445 u107 107),Z1818,Z1818⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6975,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z452,(R Z4199 u93 93),Z452,Z452⟩,⟨(R Z1124 u118 118),Z4901,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5596 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨Z620,Z4342,Z620,Z620⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5049,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),Z5835,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,(R Z7421 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7672,(R u65 Z69 65)⟩,⟨Z802,Z4642,Z802,Z802⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5346 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6849,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1001 84),Z4805,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1851,Z5485,Z1851,Z1851⟩,⟨(R u117 Z2863 117),Z7003,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z493,Z4229,Z493,Z493⟩,⟨(R u71 Z1158 71),Z4945,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2068 102),(R Z5640 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7254 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4392 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1358,Z5219,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6731,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z7459 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3775,(R Z7733 u28 28),(R Z164 u20 20)⟩,⟨(R u65 Z851 65),Z4682,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1728,(R Z5388 u107 107),Z1728,Z1728⟩,⟨Z2661,(R Z6883 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z344 7),Z4025,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1017 84),(R Z4830 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5519 u93 93) u96 96),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R Z2925 u118 118),(R Z7043 u28 28),(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z546,Z4266,Z546,Z546⟩,⟨Z1198,(R Z4974 u93 93),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5687,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,Z7313,Z3341,Z3341⟩⟩,⟨⟨(R Z700 u110 110),(R Z4438 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1389,(R Z5242 u96 96),Z1389,Z1389⟩,⟨(R Z2449 u107 107),(R Z6754 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R (R Z7529 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z705,(R Z4447 u96 96),Z705,Z705⟩,⟨(R u84 Z1422 84),Z5252,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2454,Z6759,Z2454,Z2454⟩⟩,⟨⟨(R u84 Z183 84),Z3784,(R (R Z7739 u28 28) u52 52),(R u84 Z183 84)⟩,⟨Z864,Z4698,Z864,Z864⟩,⟨Z1741,Z5395,Z1741,Z1741⟩,⟨Z2693,Z6911,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1022 84),(R Z4836 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1951 102),(R Z5527 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4282,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1209 84),(R Z4983 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5695,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3357,Z7334,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,(R (R Z7595 u28 28) u52 52),(R u65 Z24 65)⟩,⟨(R u71 Z745 71),Z4487,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1473 u61 61),Z5300,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6798,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z7767 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z903 84),Z4749,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1770,(R Z5426 u93 93),Z1770,Z1770⟩,⟨Z2709,Z6950,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4878,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5574 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7153,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4314 u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1265 121),(R Z5027 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2251 44),(R Z5808 u107 107),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3415,Z7370,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R Z7645 u28 28),(R u1 Z41 1)⟩,⟨Z779,(R Z4603 u107 107),Z779,Z779⟩,⟨Z1574,(R (R Z5331 u93 93) u107 107),Z1574,Z1574⟩,⟨Z2560,Z6836,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3886,Z7820,(R u7 Z314 7)⟩,⟨(R u84 Z945 84),(R Z4790 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,Z5451,Z1825,Z1825⟩,⟨Z2831,Z6983,Z2831,Z2831⟩⟩,⟨⟨(R u106 Z473 106),Z4205,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1129,Z4925,Z1129,Z1129⟩,⟨Z2038,(R (R Z5622 u96 96) u107 107),Z2038,Z2038⟩,⟨Z3115,(R Z7213 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z638,Z4351,Z638,Z638⟩,⟨Z1325,Z5196,Z1325,Z1325⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3470,(R Z7442 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R Z7694 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z809 u96 96),Z4654,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1689 65),Z5355,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),Z6858,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3999 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1006 84),(R (R Z4813 u93 93) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1863,Z5496,Z1863,Z1863⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7016,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,Z4243,Z515,Z515⟩,⟨(R u71 Z1169 71),(R Z4953 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2073,(R Z5672 u107 107),Z2073,Z2073⟩,⟨(R (R Z3315 u96 96) u127 127),Z7265,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4399 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1369,(R Z5227 u93 93),Z1369,Z1369⟩,⟨(R u63 Z2404 63),(R Z6738 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z7486 u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z7550 u52 52),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R Z4451 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1429 84),(R Z5277 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2459 44),Z6771,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z189,Z3823,(R Z7745 u28 28),Z189⟩,⟨Z883,Z4722,Z883,Z883⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5401,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2697,Z6920,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1049 u53 53),Z4843,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5553 u93 93) u107 107),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7080 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u44 Z561 44),Z4286,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1221 84),(R Z4988 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2190 44),(R Z5789 u107 107),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7603 u52 52),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z4495,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5313 u93 93),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u57 Z2509 57),Z6809,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z288 102),Z3861,Z7777,(R u102 Z288 102)⟩,⟨Z907,Z4772,Z907,Z907⟩,⟨Z1788,(R (R Z5434 u96 96) u107 107),Z1788,Z1788⟩,⟨Z2713,(R Z6961 u28 28),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1107,Z4884,Z1107,Z1107⟩,⟨(R u71 Z2007 71),(R Z5584 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4320 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2261 44),Z5818,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3425,Z7389,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R (R Z7650 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z784,(R Z4614 u107 107),Z784,Z784⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5335 u93 93),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3947,(R Z7825 u52 52),(R u71 Z320 71)⟩,⟨(R u84 Z952 84),Z4794,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1833 44),(R Z5475 u107 107),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u63 Z2842 63),(R Z6992 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4219 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R Z5627 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7225 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4372 u93 93) u96 96),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1336 u122 122),Z5203,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,Z6715,Z2336,Z2336⟩,⟨Z3488,(R Z7448 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3747,(R Z7703 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),Z4663,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5360,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6864,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z337 7),Z4004,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1010 84),(R Z4819 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1868 u108 108),Z5506,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2911,Z7024,Z2911,Z2911⟩⟩,⟨⟨Z522,Z4254,Z522,Z522⟩,⟨(R u71 Z1175 71),Z4964,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5677 u107 107),Z2083,Z2083⟩,⟨Z3321,(R Z7276 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4415 u93 93),Z683,Z683⟩,⟨Z1376,(R Z5232 u93 93),Z1376,Z1376⟩,⟨(R u63 Z2415 63),Z6743,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3530,(R Z7499 u52 52),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R Z7578 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4463 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1436,(R Z5282 u107 107),Z1436,Z1436⟩,⟨(R u46 Z2469 46),Z6784,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R Z7751 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z888 u20 20),(R Z4737 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z1753 106),Z5410,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2701 84),Z6927,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z389 1),Z4062,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u93 93),(R Z4868 u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5560 u93 93),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,Z4294,Z575,Z575⟩,⟨Z1235,Z4995,Z1235,Z1235⟩,⟨(R u44 Z2198 44),(R Z5794 u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3382,(R Z7351 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7613,(R u65 Z32 65)⟩,⟨Z764,Z4508,Z764,Z764⟩,⟨Z1558,Z5319,Z1558,Z1558⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6815,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3868,(R Z7785 u52 52),(R u102 Z292 102)⟩,⟨Z928,Z4778,Z928,Z928⟩,⟨(R Z1815 u107 107),(R Z5438 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2764 117),(R Z6969 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,Z4194,Z440,Z440⟩,⟨Z1114,Z4892,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z5592 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z7185,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R Z4334 u107 107),Z609,Z609⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5040,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5825,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3441,(R Z7413 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,Z7657,(R u65 Z65 65)⟩,⟨Z795,Z4624,Z795,Z795⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5343 u96 96) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6846 u28 28) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3983,(R Z7846 u52 52),(R u71 Z325 71)⟩,⟨(R u84 Z998 84),(R Z4800 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1847,Z5481,Z1847,Z1847⟩,⟨(R u117 Z2854 117),(R Z6998 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u106 Z485 106),Z4225,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u7 Z1146 7),Z4940,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2058 102),(R Z5633 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3231 63),(R Z7248 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,(R (R Z4386 u93 93) u107 107),Z654,Z654⟩,⟨(R Z1340 u122 122),Z5210,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6722,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7715,Z141⟩,⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5384 u107 107),Z1706,Z1706⟩,⟨Z2656,Z6875,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1014 84),(R Z4824 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5514 u93 93) u96 96),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2921,Z7035,Z2921,Z2921⟩⟩,⟨⟨(R Z543 u107 107),(R Z4260 u93 93),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1191,(R Z4971 u93 93),Z1191,Z1191⟩,⟨(R Z2105 u42 42),Z5682,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3333,Z7300,Z3333,Z3333⟩⟩,⟨⟨Z690,(R (R Z4434 u96 96) u107 107),Z690,Z690⟩,⟨Z1386,(R Z5239 u96 96),Z1386,Z1386⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,⟨Z3545,(R Z7510 u52 52),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R Z7590 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4479 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5287,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2490,Z6790,Z2490,Z2490⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R Z7760 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z895,Z4743,Z895,Z895⟩,⟨(R u102 Z1757 102),(R (R Z5422 u93 93) u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2705 84),Z6937,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4074,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1082,(R Z4873 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5567 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z584,Z4305,Z584,Z584⟩,⟨(R u57 Z1245 57),Z5000,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2247 44),(R Z5800 u107 107),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,(R Z7357 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7630 u52 52),(R u1 Z37 1)⟩,⟨Z774,(R Z4595 u107 107),Z774,Z774⟩,⟨(R u63 Z1563 63),Z5324,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z6830,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R Z7796 u52 52),(R u7 Z304 7)⟩,⟨(R Z940 u20 20),Z4784,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z5446,Z1819,Z1819⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6976,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4200 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1125 u118 118),Z4921,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),(R (R Z5617 u96 96) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7197,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4343,Z621,Z621⟩,⟨Z1315,Z5054,Z1315,Z1315⟩,⟨(R u46 Z2299 46),Z5840,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,Z7425,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7688 u28 28),(R u65 Z70 65)⟩,⟨(R Z805 u96 96),Z4643,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u1 Z1663 1),(R Z5347 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z6851,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z329 71),Z3991,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1002 84),Z4806,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1854,Z5486,Z1854,Z1854⟩,⟨(R u117 Z2864 117),Z7004,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2069 102),(R Z5641 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7255 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4393 u93 93),Z663,Z663⟩,⟨Z1361,Z5220,Z1361,Z1361⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6733,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3506,Z7461,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3776,(R Z7734 u28 28),(R Z165 u20 20)⟩,⟨(R u65 Z853 65),Z4683,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5390,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2662,Z6892,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z361 71),Z4026,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1018 84),(R Z4831 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1902 102),(R (R Z5523 u93 93) u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2926 u118 118),Z7044,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z547,Z4267,Z547,Z547⟩,⟨Z1202,(R Z4976 u93 93),Z1202,Z1202⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨(R Z701 u110 110),(R Z4439 u96 96),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1390,(R Z5244 u96 96),Z1390,Z1390⟩,⟨(R (R Z2450 u107 107) u127 127),Z6755,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3563,(R Z7520 u52 52),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,Z7532,(R u1 Z6 1)⟩,⟨(R u7 Z707 7),(R Z4448 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1423,Z5253,Z1423,Z1423⟩,⟨(R u46 (R u44 Z2455 44) 46),Z6761,(R u46 (R u44 Z2455 44) 46),(R u46 (R u44 Z2455 44) 46)⟩⟩,⟨⟨(R u84 Z184 84),Z3786,(R Z7740 u28 28),(R u84 Z184 84)⟩,⟨Z871,Z4699,Z871,Z871⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5397,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2694,Z6916,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,(R Z4840 u107 107),Z1023,Z1023⟩,⟨(R u102 Z1954 102),(R Z5529 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2941 57),Z7073,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4283,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1212,(R Z4984 u96 96),Z1212,Z1212⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5696,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3359,Z7336,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7596 u28 28),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z4490,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),Z5301,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2504 u110 110),Z6799,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R Z270 u38 38),Z3858,(R (R Z7768 u28 28) u52 52),(R Z270 u38 38)⟩,⟨(R u84 Z904 84),Z4769,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,(R Z5428 u93 93),Z1771,Z1771⟩,⟨(R u84 Z2710 84),Z6952,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u65 Z422 65),Z4096,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4880,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5575 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7155,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4315 u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1270 121),Z5029,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2252 44),(R Z5809 u107 107),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3417,Z7377,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7646 u28 28),(R u1 Z42 1)⟩,⟨Z780,(R Z4604 u107 107),Z780,Z780⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5332 u93 93),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6837 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3923 u96 96),(R Z7821 u52 52),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),Z4791,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1827 44),Z5452,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2832,Z6985,Z2832,Z2832⟩⟩,⟨⟨(R u106 Z476 106),Z4206,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1132 7),Z4929,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,(R (R Z5623 u96 96) u107 107),Z2047,Z2047⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7217 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R Z646 u93 93),Z4359,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1326,Z5200,Z1326,Z1326⟩,⟨(R Z2321 u61 61),Z5866,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,(R Z7444 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z810 u96 96),Z4655,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1692 65),Z5356,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6860,Z2640,Z2640⟩⟩,⟨⟨Z334,Z4001,Z334,Z334⟩,⟨(R u84 Z1007 84),(R Z4814 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1865 u108 108),Z5497,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7019,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z517,Z4245,Z517,Z517⟩,⟨(R u71 Z1171 71),Z4954,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2075,(R Z5673 u107 107),Z2075,Z2075⟩,⟨Z3317,Z7272,Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4403 u93 93),Z679,Z679⟩,⟨Z1372,(R Z5228 u93 93),Z1372,Z1372⟩,⟨(R u63 Z2407 63),Z6739,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,(R Z7488 u52 52),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R Z4458 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1430,(R Z5278 u107 107),Z1430,Z1430⟩,⟨(R u44 Z2461 44),Z6772,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z194,Z3824,(R Z7747 u28 28),Z194⟩,⟨Z884,Z4723,Z884,Z884⟩,⟨(R u102 Z1750 102),Z5405,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2698,Z6923,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u117 Z1053 117),Z4844,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5554 u93 93) u107 107),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2955 121),Z7086,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4287,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1224,(R Z4989 u96 96),Z1224,Z1224⟩,⟨(R u44 Z2191 44),(R Z5790 u107 107),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3376,(R Z7343 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7605,(R u65 Z29 65)⟩,⟨Z754,Z4502,Z754,Z754⟩,⟨Z1553,(R Z5314 u96 96),Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z6810,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 Z289 102),Z3862,Z7779,(R u102 Z289 102)⟩,⟨Z909,(R Z4775 u107 107),Z909,Z909⟩,⟨Z1790,(R Z5435 u96 96),Z1790,Z1790⟩,⟨(R u117 Z2757 117),Z6964,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,Z4886,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R (R Z5589 u96 96) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R Z7178 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4321,Z599,Z599⟩,⟨(R Z1282 u93 93),Z5036,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u44 Z2262 44),Z5820,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3427,Z7396,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7653,(R u65 Z62 65)⟩,⟨Z785,(R Z4615 u107 107),Z785,Z785⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5337 u93 93),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2596,(R Z6842 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z3974,(R Z7830 u52 52),(R u71 Z321 71)⟩,⟨Z958,Z4796,Z958,Z958⟩,⟨(R u44 Z1836 44),(R Z5476 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u63 Z2843 63),(R Z6994 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u106 Z482 106),Z4221,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u7 Z1141 7),Z4937,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),(R Z5629 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7238 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4373 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1337 u122 122),Z5206,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2339,Z6717,Z2339,Z2339⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),Z4665,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5361,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2647,Z6866,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z338 7),(R Z4014 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1011 84),(R Z4820 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1869 u108 108),(R (R Z5509 u93 93) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2912,Z7028,Z2912,Z2912⟩⟩,⟨⟨Z525,Z4255,Z525,Z525⟩,⟨Z1182,(R (R Z4966 u93 93) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5678 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z7277,Z3325,Z3325⟩⟩,⟨⟨Z684,(R Z4416 u93 93),Z684,Z684⟩,⟨Z1377,(R Z5233 u93 93),Z1377,Z1377⟩,⟨(R u63 Z2418 63),Z6745,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3531,(R Z7502 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,Z7581,(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4464 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1440 84),(R Z5283 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2472 44),Z6785,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R (R Z7752 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z891 84),(R Z4738 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5415,Z1754,Z1754⟩,⟨(R u84 Z2702 84),Z6929,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4065 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,(R Z4869 u107 107),Z1076,Z1076⟩,⟨Z1977,(R Z5563 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7128 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4295,Z577,Z577⟩,⟨(R u57 Z1239 57),Z4996,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,(R Z5796 u107 107),Z2202,Z2202⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7615,(R u65 Z33 65)⟩,⟨Z768,(R Z4590 u107 107),Z768,Z768⟩,⟨Z1559,Z5320,Z1559,Z1559⟩,⟨(R u121 Z2541 121),(R Z6816 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,Z7788,(R u102 Z293 102)⟩,⟨Z932,Z4779,Z932,Z932⟩,⟨(R Z1816 u107 107),(R Z5440 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6972 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z443,Z4195,Z443,Z443⟩,⟨Z1116,Z4895,Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5593 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7192 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,(R Z4335 u107 107),Z615,Z615⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5044,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3443,Z7416,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R Z7658 u52 52),(R u65 Z66 65)⟩,⟨Z797,Z4631,Z797,Z797⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5344 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6847 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z3984,Z7847,(R u71 Z326 71)⟩,⟨(R u84 Z999 84),Z4801,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,Z5482,Z1848,Z1848⟩,⟨(R u117 Z2855 117),(R (R Z6999 u28 28) u52 52),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u106 Z486 106),Z4226,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u7 Z1148 7),(R Z4943 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2059 102),(R Z5635 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7250 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4387 u93 93) u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),Z6723,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7456,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z7716 u52 52),(R Z162 u20 20)⟩,⟨(R u65 Z847 65),Z4675,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5385 u107 107),Z1712,Z1712⟩,⟨Z2657,(R Z6876 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1015 84),(R Z4826 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1897 u53 53),(R (R Z5515 u93 93) u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2923,(R Z7036 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R Z544 u107 107),(R Z4263 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1196,(R Z4972 u93 93),Z1196,Z1196⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5684,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3335,Z7301,Z3335,Z3335⟩⟩,⟨⟨Z692,(R (R Z4435 u96 96) u107 107),Z692,Z692⟩,⟨Z1387,(R Z5240 u96 96),Z1387,Z1387⟩,⟨Z2431,Z6750,Z2431,Z2431⟩,⟨Z3546,(R Z7512 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7591 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z4482,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5289,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2500,(R Z6791 u52 52),Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z897,Z4744,Z897,Z897⟩,⟨(R u106 Z1758 106),(R Z5423 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2706,Z6939,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z405 1),(R Z4086 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1088,(R Z4874 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5569 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7139,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z586,Z4306,Z586,Z586⟩,⟨(R u57 Z1248 57),(R Z5021 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2248 44),(R Z5802 u107 107),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,(R Z7359 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7633 u28 28),(R u1 Z38 1)⟩,⟨Z775,(R Z4598 u107 107),Z775,Z775⟩,⟨Z1564,Z5325,Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6831,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7798,(R u7 Z306 7)⟩,⟨(R Z942 u20 20),(R Z4785 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 Z1820 44),Z5447,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6979,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4202 u96 96),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1126 u118 118),Z4922,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z5618 u96 96) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3102,Z7199,Z3102,Z3102⟩⟩,⟨⟨Z626,Z4346,Z626,Z626⟩,⟨Z1317,Z5193,Z1317,Z1317⟩,⟨(R u46 Z2302 46),Z5841,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3454,Z7431,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z7690 u28 28),(R u65 Z71 65)⟩,⟨Z806,Z4644,Z806,Z806⟩,⟨(R u1 Z1666 1),(R Z5349 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),(R Z3995 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1003 84),Z4808,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨(R Z2876 u127 127),Z7006,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z503,Z4232,Z503,Z503⟩,⟨(R u71 Z1163 71),Z4949,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2070 102),(R Z5644 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3301 126),Z7258,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4394 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1363 u28 28),(R (R Z5222 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6734,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3517,(R Z7472 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3778,(R Z7735 u28 28),(R Z166 u20 20)⟩,⟨(R u65 Z854 65),Z4684,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5391,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2663,Z6894,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z362 71),Z4027,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1019 84),(R Z4832 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5524 u93 93),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z2927 u118 118),Z7046,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z548,Z4268,Z548,Z548⟩,⟨(R Z1203 u20 20),(R Z4977 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z5690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z702 u110 110),(R Z4442 u96 96),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1391,(R Z5245 u96 96),Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z6756,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,(R Z7524 u28 28),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7537 u52 52),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),(R Z4449 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1424,Z5255,Z1424,Z1424⟩,⟨(R u46 Z2456 46),(R Z6762 u52 52),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u84 Z186 84),Z3787,(R Z7741 u28 28),(R u84 Z186 84)⟩,⟨Z873,Z4702,Z873,Z873⟩,⟨(R u102 Z1744 102),Z5398,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2695,Z6917,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1025,Z4841,Z1025,Z1025⟩,⟨(R u102 Z1957 102),(R Z5530 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2946 57),Z7075,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,Z4284,Z557,Z557⟩,⟨(R u84 Z1215 84),(R Z4985 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5699,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7598,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4492,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),Z5305,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6804 u52 52),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u102 Z286 102),Z3859,Z7769,(R u102 Z286 102)⟩,⟨(R u84 Z905 84),(R Z4770 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R Z5429 u93 93),Z1773,Z1773⟩,⟨(R u84 Z2711 84),(R Z6957 u52 52),(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u65 Z424 65),Z4103,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1104,Z4881,Z1104,Z1104⟩,⟨(R u7 Z1996 7),(R Z5578 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7156 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4318 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1271 121),Z5030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2259 44),(R Z5814 u107 107),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R Z7647 u28 28),(R u1 Z43 1)⟩,⟨Z782,(R Z4610 u107 107),Z782,Z782⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5333 u93 93),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6839 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3927,Z7822,(R u71 Z318 71)⟩,⟨(R u84 Z948 84),Z4792,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1829 44),(R Z5473 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u63 Z2833 63),Z6989,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z478,Z4207,Z478,Z478⟩,⟨(R u7 Z1135 7),Z4930,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,(R Z5625 u96 96),Z2049,Z2049⟩,⟨(R Z3119 u122 122),Z7220,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨Z1328,Z5201,Z1328,Z1328⟩,⟨Z2332,Z6713,Z2332,Z2332⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,Z7698,(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,Z4661,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5357,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,(R Z6861 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z335 7),Z4002,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),(R (R Z4817 u93 93) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1866 u108 108),Z5500,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7020 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4246,Z518,Z518⟩,⟨(R u71 Z1172 71),Z4958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2076,(R Z5674 u107 107),Z2076,Z2076⟩,⟨Z3318,Z7273,Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4411 u93 93),Z680,Z680⟩,⟨Z1373,(R Z5229 u93 93),Z1373,Z1373⟩,⟨(R u63 Z2409 63),Z6740,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7571,(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z4459 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1434 84),(R Z5279 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2463,(R Z6777 u52 52),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R Z7748 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),Z4735,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1751 102),Z5406,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u84 Z2699 84),Z6925,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,⟨(R u117 Z1056 117),Z4846,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z5557 u93 93) u107 107),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,Z4288,Z573,Z573⟩,⟨(R u84 Z1227 84),(R Z4993 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u44 Z2194 44),(R Z5791 u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3378,Z7346,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7607,(R u65 Z30 65)⟩,⟨Z758,Z4504,Z758,Z758⟩,⟨Z1554,Z5315,Z1554,Z1554⟩,⟨(R u57 Z2516 57),Z6811,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3864,(R Z7780 u52 52),Z290⟩,⟨Z915,Z4776,Z915,Z915⟩,⟨(R Z1813 u107 107),(R Z5436 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2758 117),Z6965,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4190,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1110,Z4887,Z1110,Z1110⟩,⟨(R u71 Z2012 71),(R Z5590 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z602,Z4322,Z602,Z602⟩,⟨Z1288,Z5037,Z1288,Z1288⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5821,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3428,Z7404,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7654,(R u65 Z63 65)⟩,⟨Z788,Z4622,Z788,Z788⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5338 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2602,(R Z6843 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z322 71),Z3976,Z7831,(R u71 Z322 71)⟩,⟨Z961,Z4797,Z961,Z961⟩,⟨(R Z1841 u52 52),(R Z5478 u107 107),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2848 u53 53),(R Z6995 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z483,Z4223,Z483,Z483⟩,⟨(R u7 Z1143 7),(R Z4938 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5630 u96 96),Z2055,Z2055⟩,⟨(R u126 Z3203 126),Z7241,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z652,(R Z4374 u93 93),Z652,Z652⟩,⟨(R Z1338 u122 122),(R Z5208 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6719,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3495,(R (R Z7451 u28 28) u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,Z7712,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5382 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z6867 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),Z4019,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1012 84),(R Z4821 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1870 u108 108),(R (R (R Z5512 u93 93) u96 96) u107 107),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2913,Z7030,Z2913,Z2913⟩⟩,⟨⟨Z540,(R Z4257 u93 93),Z540,Z540⟩,⟨Z1184,(R Z4967 u93 93),Z1184,Z1184⟩,⟨(R u57 Z2097 57),Z5680,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,(R Z7292 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z686,(R Z4422 u96 96),Z686,Z686⟩,⟨Z1379,(R Z5235 u96 96),Z1379,Z1379⟩,⟨(R u63 Z2420 63),(R Z6746 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3533,Z7503,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7588 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4477 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1443 u96 96),Z5285,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2488,Z6786,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z892 84),Z4739,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5418 u93 93) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2703,(R Z6930 u52 52),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z396 1),(R Z4067 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,(R Z4870 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,Z4303,Z580,Z580⟩,⟨(R u57 Z1242 57),Z4997,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5797 u107 107),Z2207,Z2207⟩,⟨Z3385,(R Z7355 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7616 u52 52),(R u65 Z34 65)⟩,⟨Z770,(R Z4591 u107 107),Z770,Z770⟩,⟨(R u63 Z1560 63),Z5321,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2542 121),Z6822,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3880,(R Z7789 u52 52),Z294⟩,⟨Z935,Z4781,Z935,Z935⟩,⟨(R Z1817 u107 107),(R Z5441 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6973,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z446,(R Z4197 u93 93),Z446,Z446⟩,⟨Z1119,Z4896,Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5595 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7193,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R (R Z1312 u28 28) u58 58),Z5045,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2296 46),Z5830,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3445,Z7418,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R Z7671 u52 52),(R u65 Z68 65)⟩,⟨Z799,Z4639,Z799,Z799⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5345 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6848,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z3988,(R Z7852 u52 52),(R u71 Z327 71)⟩,⟨(R u84 Z1000 84),(R Z4804 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨Z2858,Z7002,Z2858,Z2858⟩⟩,⟨⟨Z487,Z4227,Z487,Z487⟩,⟨(R u7 Z1149 7),Z4944,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2067 102),(R Z5636 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7252 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4391 u93 93),Z657,Z657⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6724,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z163,Z3763,(R Z7730 u52 52),Z163⟩,⟨(R u65 Z849 65),Z4681,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R Z5387 u107 107),Z1715,Z1715⟩,⟨Z2660,(R Z6881 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1016 84),(R (R Z4829 u96 96) u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z1899 102),(R (R Z5516 u93 93) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2924,Z7038,Z2924,Z2924⟩⟩,⟨⟨(R Z545 u107 107),(R Z4264 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1197,(R Z4973 u93 93),Z1197,Z1197⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5685,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,Z7302,Z3339,Z3339⟩⟩,⟨⟨Z695,(R (R Z4436 u96 96) u107 107),Z695,Z695⟩,⟨Z1388,(R Z5241 u96 96),Z1388,Z1388⟩,⟨(R (R Z2448 u107 107) u127 127),Z6753,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3547,Z7513,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7592 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z4485,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5290,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6794,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z247,Z3837,(R Z7762 u28 28),Z247⟩,⟨(R u84 Z901 84),Z4745,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5424 u93 93),Z1765,Z1765⟩,⟨(R u84 Z2707 84),Z6945,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4087 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4876,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7143 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z589,Z4307,Z589,Z589⟩,⟨(R u57 Z1253 57),(R Z5022 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2249 44),(R Z5804 u107 107),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7634,(R u1 Z39 1)⟩,⟨Z777,(R Z4600 u107 107),Z777,Z777⟩,⟨(R u63 Z1566 63),(R (R Z5327 u93 93) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6832,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3884,(R Z7801 u52 52),(R u7 Z308 7)⟩,⟨Z943,(R Z4786 u96 96),Z943,Z943⟩,⟨Z1822,Z5448,Z1822,Z1822⟩,⟨Z2825,(R Z6980 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u106 Z470 106),(R Z4203 u96 96),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1127 u118 118),(R Z4923 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,(R (R Z5619 u96 96) u107 107),Z2030,Z2030⟩,⟨Z3104,(R Z7200 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z629,Z4347,Z629,Z629⟩,⟨Z1320,(R Z5194 u93 93),Z1320,Z1320⟩,⟨(R u46 Z2304 46),Z5850,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3456,Z7437,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3732,(R Z7691 u28 28),Z87⟩,⟨(R Z807 u96 96),Z4650,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1668 1),(R Z5350 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),(R Z6854 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3996 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1004 84),Z4810,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1857,Z5491,Z1857,Z1857⟩,⟨Z2878,(R Z7007 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4235,Z512,Z512⟩,⟨(R u71 Z1165 71),Z4950,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2071 102),(R Z5645 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3302 126),Z7262,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4395 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1364 u28 28),(R Z5223 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3519,(R Z7481 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3780,(R Z7736 u28 28),(R u84 Z179 84)⟩,⟨(R u65 Z856 65),Z4686,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u42 42),Z5392,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,Z6908,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z363 71),Z4030,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1020 84),(R Z4833 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5525 u93 93),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z2928 u118 118),(R Z7051 u52 52),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4278 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1205 u20 20),(R Z4979 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u106 Z2171 106),Z5691,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3353,Z7325,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u110 110),(R Z4443 u96 96),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1392,(R Z5249 u107 107),Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),Z6757,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3566,(R Z7526 u28 28),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36331 ok36331)
