import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32403 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128655343566859) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 1144026467081896012) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 1035951067114553440) (lf 6510223377) (lf 6510223377)) (node (lf 16577781975) (lf 999917875538673700) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187975) (lf 1144040757645852683) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1053954475071193164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867454570708) (lf 972881982243979272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162391) (lf 127556101013566) (lf 3162391) (lf 3162391))) (node (node (lf 47830433718291) (lf 9371927857734559154200) (lf 47830433718291) (lf 47830433718291)) (node (lf 12752216218) (lf 954863184077553718) (lf 12752216218) (lf 12752216218)) (node (lf 15101321377) (lf 828750302432985110) (lf 15101321377) (lf 15101321377)) (lf 3359067)) (node (node (lf 2214846491) (lf 1008923974744932438) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 981896876469731404) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 1044946174559731738) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98966248153112))) (node (node (node (lf 1597603) (lf 1035944469373550603) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 1026940573351444570) (lf 11879637157) (lf 11879637157)) (node (lf 14295916739) (lf 9372063008604333998182) (lf 14295916739) (lf 14295916739)) (node (lf 1121531562716496056) (lf 7453340380972290916390) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214731789) (lf 1053928084913078296) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1035945574119817302) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 127557845450760) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 130856380727406) (lf 3277089) (lf 3277089))) (node (node (lf 7896026202252887867526) (lf 119858311430234) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1144019321196298414) (lf 8486529194683838267446) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772475619) (lf 855785094336987158) (lf 15772475619) (lf 15772475619)) (lf 3424613)) (node (node (lf 14966579355) (lf 1144039660147687524) (lf 14966579355) (lf 14966579355)) (node (lf 129207314768067) (lf 8412697198885266473044) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574799) (lf 7674638256163890004000) (lf 69826572574799) (lf 69826572574799)) (lf 128653330300939))) (node (node (node (lf 1677860873) (lf 1144031962157006934) (lf 1677860873) (lf 1677860873)) (node (lf 12416589961) (lf 1144042959756312682) (lf 12416589961) (lf 12416589961)) (node (lf 1761367) (lf 828750301493461000) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 127555698245674) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 918833290231250968) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 1117015864970772576) (lf 3691405347) (lf 3691405347)) (node (lf 69825364451359) (lf 7674566187574735667212) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 127557845893182) (lf 3244337) (lf 3244337))) (node (node (lf 10805780617) (lf 126455918067814) (lf 10805780617) (lf 10805780617)) (node (lf 1728707) (lf 1035944475010842708) (lf 1728707) (lf 1728707)) (node (lf 56631493189671) (lf 972888580253368342) (lf 56631493189671) (lf 56631493189671)) (lf 3457393)) (node (node (lf 725166411895472272) (lf 119858848432218) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027432077) (lf 8412697199984778100822) (lf 14027432077) (lf 14027432077)) (node (lf 202317723713616) (lf 7674755349754201849888) (lf 202317723713616) (lf 202317723713616)) (lf 119858847760395))) (node (node (node (lf 9887797105876965343236) (lf 123152819290123) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129204361732267) (lf 116560716267604) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571270) (lf 7453250292487068925960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 8781505959779352690736) (lf 3211529) (lf 3211529))) (node (node (lf 12147957907) (lf 1144016570135068696) (lf 12147957907) (lf 12147957907)) (node (lf 1107989974287310998) (lf 1144050656874578040) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9371954918371161194702) (lf 1071957875780075532) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3457353) (lf 1071975472126869578) (lf 3457353) (lf 3457353))) (node (node (lf 120407060603027) (lf 125356809093220) (lf 120407060603027) (lf 120407060603027)) (node (lf 5302181955) (lf 125356808732772) (lf 5302181955) (lf 5302181955)) (node (lf 131407143297191) (lf 7674611231267590848538) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 1351717) (lf 100067101769782) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495)) (lf 136351522578552)))) (node (node (node (node (lf 286739) (lf 139650460008459) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 1026937274816561236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123159329751244) (lf 9150639026026098540640) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 7453250308979743342630) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 136348502524016) (lf 1302667) (lf 1302667)) (node (lf 95119165653132) (lf 963886880570130516) (lf 95119165653132) (lf 95119165653132)) (node (lf 1117015867454570648) (lf 7453376393276635529224) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293463) (lf 118760544862278) (lf 3293463) (lf 3293463))) (node (node (lf 84023517438318590189256710) (lf 1026904285441196056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 7453223278585886048278) (lf 15101206689) (lf 15101206689)) (lf 3490139)) (node (node (lf 2080595991) (lf 1008926173768187994) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8634103159368411021388) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 127557845598234) (lf 131407411765419) (lf 131407411765419)) (lf 963853892201398296))) (node (node (node (lf 2483134469) (lf 1117009264881107028) (lf 2483134469) (lf 2483134469)) (node (lf 12416589991) (lf 1144034163663290458) (lf 12416589991) (lf 12416589991)) (node (lf 14430134419) (lf 828739306377019400) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640382) (lf 972886382303821862) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288473609) (lf 98967590469656) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1144031965176905814) (lf 12819226795) (lf 12819226795)) (node (lf 122060489179290) (lf 828744804203675660) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 7453376422963449479230) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768329) (lf 128654404452458) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371806279240076607646) (lf 8634112154473037873206) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442787) (lf 118759605059606) (lf 15772442787) (lf 15772442787)) (lf 3408231)) (node (node (lf 8191210140627843104918) (lf 1144040759659315302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634058123378647646346) (lf 8486529211176512684116) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485287) (lf 936849888300892192) (lf 140203773485287) (lf 140203773485287)) (lf 116559775956999))) (node (node (node (lf 1138699) (lf 1035947767908483083) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 102266796671030) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12618104422856248672278) (lf 8191075019440519381000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040033) (lf 7674755355251759988778) (lf 2040033) (lf 2040033))) (node (node (lf 1204243) (lf 1008905282778824728) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 125356406079588) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 972868788372684812) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244351) (lf 7674755370644922777670) (lf 3244351) (lf 3244351))) (node (node (lf 14563877001) (lf 139650057601150) (lf 14563877001) (lf 14563877001)) (node (lf 15235342531) (lf 1144030866067931220) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 972891878788300822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391859)) (node (node (lf 1008894837687255184) (lf 128654941454442) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436465223) (lf 9371927891819419615318) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 8781559994178788212768) (lf 974947) (lf 974947)) (lf 125356405981195))) (node (node (node (lf 112710479126669) (lf 1035953267949748324) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 125356809289828) (lf 102816082649251) (lf 102816082649251)) (node (lf 9076798002144061472918) (lf 8191147077034557440008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 972888581998198832) (lf 3326217) (lf 3326217))) (node (node (lf 14295670931) (lf 8412670144302153367576) (lf 14295670931) (lf 14295670931)) (node (lf 101717107974297) (lf 1008908583326974006) (lf 101717107974297) (lf 101717107974297)) (node (lf 9371954918370892693662) (lf 972886380558991372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3440973) (lf 1044957173300052048) (lf 3440973) (lf 3440973))) (node (node (lf 120409073868947) (lf 139650460254334) (lf 120409073868947) (lf 120409073868947)) (node (lf 47834057990211) (lf 1144040761672581222) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 909828290133966874) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473791)) (node (node (lf 1315106069256880132) (lf 117660227829846) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714439) (lf 9371972930014716657754) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 118759605174308) (lf 8523800663) (lf 8523800663)) (lf 1008906381149601846)))) (node (node (node (node (lf 1204359) (lf 1035940071326973963) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1117009267364134996) (lf 11745419427) (lf 11745419427)) (node (lf 123159329751184) (lf 1035953266137808996) (lf 123159329751184) (lf 123159329751184)) (node (lf 3080313) (lf 855785095410728998) (lf 3080313) (lf 3080313))) (node (node (lf 1433735) (lf 94568470216728) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1035944474608189524) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 972888579313844232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 118760813297738) (lf 3162395) (lf 3162395))) (node (node (lf 100615582834835) (lf 1116976278525575192) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911309487) (lf 9371909859828724056118) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7453232285785140805654) (lf 7181475939) (lf 7181475939)) (lf 3375457)) (node (node (lf 6375596055) (lf 1053965468576858208) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 1117004865827897420) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857655943338) (lf 828753601639006240) (lf 130857655943338) (lf 130857655943338)) (lf 83571944325144))) (node (node (node (lf 319495) (lf 1008923970718318603) (lf 319495) (lf 319495)) (node (lf 15637880999) (lf 1117015864433901664) (lf 15637880999) (lf 15637880999)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 17114783967) (lf 972891879862042662) (lf 17114783967) (lf 17114783967))) (node (node (lf 5436219409) (lf 981879286968041496) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1053962171652587610) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 1044943977952362558) (lf 3309863) (lf 3309863))) (node (node (lf 10805780631) (lf 100067639001142) (lf 10805780631) (lf 10805780631)) (node (lf 401441) (lf 9371999931821271629878) (lf 401441) (lf 401441)) (node (lf 195719848542244) (lf 7674701301061115166742) (lf 195719848542244) (lf 195719848542244)) (lf 3391851)) (node (node (lf 6509830169) (lf 136349911810160) (lf 6509830169) (lf 6509830169)) (node (lf 182524299550794) (lf 1035944470044786772) (lf 182524299550794) (lf 182524299550794)) (node (lf 140203773485231) (lf 1071957877122252832) (lf 140203773485231) (lf 140203773485231)) (lf 128654404042763))) (node (node (node (lf 614411) (lf 1117012563415990362) (lf 614411) (lf 614411)) (node (lf 1044936280432230536) (lf 981884786405228598) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 122610110881991) (lf 8191093033839028895752) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 8781559999676346351658) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 98966247964696) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578662) (lf 126455917707366) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162911) (lf 972870987395973132) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522881) (lf 999917877820375110) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 1026920781068402742) (lf 1269787) (lf 1269787)) (node (lf 15369609411) (lf 117660227338326) (lf 15369609411) (lf 15369609411)) (node (lf 131407277777095) (lf 1071984264730230806) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 2886000675) (lf 102266796605494) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1026938370301657174) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8781587015776552484896) (lf 679987) (lf 679987)) (lf 128654941151338))) (node (node (node (lf 918820095555379338) (lf 1144039658134208523) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 6862972516324592599178) (lf 136351925567608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441764505) (lf 909828288926007304) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260685) (lf 999917876343980080) (lf 3260685) (lf 3260685))) (node (node (lf 14295670941) (lf 8043744270026546003992) (lf 14295670941) (lf 14295670941)) (node (lf 136901614297241) (lf 1116994974384062518) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556818512) (lf 1044946173620207628) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391829) (lf 130857454731374) (lf 3391829) (lf 3391829))) (node (node (lf 8043618171440365453450) (lf 963886878959517780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 136351925076080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 7453340374375221149722) (lf 136904835916005) (lf 136904835916005)) (lf 116557292929035)) (node (node (lf 15369281699) (lf 128655344107626) (lf 15369281699) (lf 15369281699)) (node (lf 53331750412365) (lf 9371999951612480929882) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 7674701308757696561188) (lf 7986667575) (lf 7986667575)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335435) (lf 1144026463994478603) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1026938374328189014) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 1144039658134306916) (lf 6107603027) (lf 6107603027)) (node (lf 16712016089) (lf 118759605190694) (lf 16712016089) (lf 16712016089))) (node (node (lf 1695919) (lf 963856092365504536) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1144030865665278036) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 972891877848776712) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 118761215950928) (lf 3293467) (lf 3293467))) (node (node (lf 118209782145171) (lf 12483657884) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551866527) (lf 9371927874227233570870) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 7453250300183650320406) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 12819112095) (lf 1035953269090599012) (lf 12819112095) (lf 12819112095)) (node (lf 129207314784459) (lf 8486466160781729382484) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 972868789714862112) (lf 62129856929895) (lf 62129856929895)) (lf 12080873483))) (node (node (node (lf 1368199) (lf 1053959967663112203) (lf 1368199) (lf 1368199)) (node (lf 15637815461) (lf 1144039661221429348) (lf 15637815461) (lf 15637815461)) (node (lf 2785365) (lf 828747002958528520) (lf 2785365) (lf 2785365)) (node (lf 17114587327) (lf 7453277332776530870314) (lf 17114587327) (lf 17114587327))) (node (node (lf 14026940557) (lf 1116987275789402136) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660497424) (lf 1026943872423198816) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 69825498701911) (lf 1044919785340747788) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 8191264200311683235902) (lf 3260715) (lf 3260715))) (node (node (lf 88520954929289) (lf 117659825045590) (lf 88520954929289) (lf 88520954929289)) (node (lf 5570617411) (lf 963882482926272588) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 972886381230080022) (lf 15369789605) (lf 15369789605)) (lf 3285391)) (node (node (lf 88521223381137) (lf 12483723436) (lf 88521223381137) (lf 88521223381137)) (node (lf 182524299550732) (lf 9150639019429028773972) (lf 182524299550732) (lf 182524299550732)) (node (lf 1144045712696787118) (lf 7453376406470775062560) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 112162266251275))) (node (node (node (lf 1663115) (lf 1035951068658057312) (lf 1663115) (lf 1663115)) (node (lf 10994736874783047434250) (lf 1053942380443287606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441649815) (lf 7674593206973476683784) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 118759605272624) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 8264961083723387158552) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 1117021362528911466) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612367) (lf 891813890684928012) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227975) (lf 972891882277961802) (lf 3227975) (lf 3227975))) (node (node (lf 10404368998033136959498) (lf 1116992773615976502) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15302492354) (lf 1035951072080609376) (lf 15302492354) (lf 15302492354)) (node (lf 131407143526567) (lf 828753601236353050) (lf 131407143526567) (lf 131407143526567)) (lf 3539321)) (node (node (lf 11476983971) (lf 981884785868357686) (lf 11476983971) (lf 11476983971)) (node (lf 14027448523) (lf 9371999949413457674326) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795)) (lf 12080513035))) (node (node (node (lf 385041) (lf 126451354222603) (lf 385041) (lf 385041)) (node (lf 8633913991695749628042) (lf 981896881033134156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930389) (lf 127555697967112) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 116560313417874) (lf 9150548914451132366872) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711622809) (lf 7896161326730020814902) (lf 16711622809) (lf 16711622809)) (node (lf 15101321433) (lf 127557845483532) (lf 15101321433) (lf 15101321433)) (lf 3539285)) (node (node (lf 10537361549) (lf 1053958871507091540) (lf 10537361549) (lf 10537361549)) (node (lf 1035941177349128326) (lf 8634031101774372962380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 7453376403172240179226) (lf 136355080093924) (lf 136355080093924)) (lf 128651921014795)) (node (node (lf 15369347237) (lf 981896880496263244) (lf 15369347237) (lf 15369347237)) (node (lf 6510223437) (lf 8634103170363527299168) (lf 6510223437) (lf 6510223437)) (node (lf 16712130743) (lf 7674755351953225105444) (lf 16712130743) (lf 16712130743)) (lf 119859250815066))))) (node (node (node (node (node (lf 286725) (lf 12483166219) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 963886880033259604) (lf 56628540137507) (lf 56628540137507)) (node (lf 7583965201) (lf 9150621011627589025888) (lf 7583965201) (lf 7583965201)) (node (lf 16577781943) (lf 127557845680164) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302673) (lf 128651921064042) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 112162266546252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008925627905638552) (lf 8191210127429340741640) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3211543) (lf 1071961177267748926) (lf 3211543) (lf 3211543))) (node (node (lf 30238650343447) (lf 1008889886931681304) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466155389082) (lf 9371900852629469298742) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272273) (lf 7453205264187376533526) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 2214846487) (lf 1026938373254447190) (lf 2214846487) (lf 2214846487)) (node (lf 22012362822) (lf 8412724216084984234060) (lf 22012362822) (lf 22012362822)) (node (lf 1630363545428901930) (lf 972891879056736282) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819738704125280280))) (node (node (node (lf 873787397950750854) (lf 1053958870097805396) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416508069) (lf 1053962171115716698) (lf 12416508069) (lf 12416508069)) (node (lf 14295916691) (lf 1117021358502314090) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1044939578295173158) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 85772108431384) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1053959972629332054) (lf 12819243183) (lf 12819243183)) (node (lf 120410684874907) (lf 1071975467697684488) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 127558248497246) (lf 3178789) (lf 3178789))) (node (node (lf 7896026205551489900678) (lf 123156846313568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1144019321196298398) (lf 8634103147273783115830) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504007363) (lf 891813891356016662) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 12819095703) (lf 1053968767111741542) (lf 12819095703) (lf 12819095703)) (node (lf 8043708269824413548682) (lf 8634058127770183745620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 855785095008075808) (lf 69826572574767) (lf 69826572574767)) (lf 10470088816))) (node (node (node (lf 9739988966106397196292) (lf 1144031961552699403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637881009) (lf 136350985551984) (lf 15637881009) (lf 15637881009)) (node (lf 52232641372183) (lf 7453205256490795139080) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148553160883421374) (lf 7453340383171314171946) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14027071633) (lf 954862087250280472) (lf 14027071633) (lf 14027071633)) (node (lf 1378131176212152338) (lf 1144037462735044704) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 69825364418591) (lf 972865489837752332) (lf 69825364418591) (lf 69825364418591)) (node (lf 3309875) (lf 1071975471321563198) (lf 3309875) (lf 3309875))) (node (node (lf 12416458905) (lf 128654941323370) (lf 12416458905) (lf 12416458905)) (node (lf 1859779) (lf 1053958873520357460) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 8191264178321450680342) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 1008894837821505688) (lf 123157383315552) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114362968260748) (lf 8634058128869695373398) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723713584) (lf 972888580924456992) (lf 202317723713584) (lf 202317723713584)) (lf 119858848161882))) (node (node (node (lf 1207006482650996746) (lf 1117015861950873696) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 102815948431523) (lf 117660227895382) (lf 102815948431523) (lf 102815948431523)) (node (lf 8191327264458147414166) (lf 7010555456314998652936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227913) (lf 7453376415266868084784) (lf 3227913) (lf 3227913))) (node (node (lf 14295441555) (lf 8265060162915189489688) (lf 14295441555) (lf 14295441555)) (node (lf 1107986675685179542) (lf 918836590779400246) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8265145767599913156766) (lf 7453340366678639755276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162443) (lf 999917878491463760) (lf 3162443) (lf 3162443))) (node (node (lf 120409073885339) (lf 128655343976554) (lf 120409073885339) (lf 120409073885339)) (node (lf 6912794691) (lf 1117018064396681316) (lf 6912794691) (lf 6912794691)) (node (lf 135805189808295) (lf 1044928582373425178) (lf 135805189808295) (lf 135805189808295)) (lf 3383707)) (node (node (lf 160531180961796) (lf 1116992774689718326) (lf 160531180961796) (lf 160531180961796)) (node (lf 14966972619) (lf 1008926170815397978) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 891813892295540772) (lf 8121147479) (lf 8121147479)) (lf 139650057355275)))) (node (node (node (node (lf 548883) (lf 139650460115070) (lf 548883) (lf 548883)) (node (lf 10847144912192639614982) (lf 1035944474071318612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1008921229322190992) (lf 1117015860944175200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924214) (lf 828759099599880230) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 139647037456496) (lf 1433739) (lf 1433739)) (node (lf 96768634421388) (lf 981901279079645268) (lf 96768634421388) (lf 96768634421388)) (node (lf 1117015867454554264) (lf 972886380290555912) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3473689) (lf 999907981276201030) (lf 3473689) (lf 3473689))) (node (node (lf 84023517546404981246148614) (lf 9150611964845915668504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 8634040096878999814198) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 7674584207470803320854) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277151)) (node (node (lf 4228112411) (lf 1053962170041974874) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1026932872743518284) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7453223284083444187168) (lf 129207851638955) (lf 129207851638955)) (lf 1008889888475185176))) (node (node (node (lf 1105927) (lf 1144030862645379156) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 1026943871886327904) (lf 11879637129) (lf 11879637129)) (node (lf 14698569923) (lf 7453115184498247565320) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 972888581327110182) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5435957257) (lf 102266125352984) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1008926175378800730) (lf 16040452267) (lf 16040452267)) (node (lf 120410617757850) (lf 7453160222693544607756) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 7674737351848366751806) (lf 3211559) (lf 3211559))) (node (node (lf 153933775577110) (lf 11544002672) (lf 153933775577110) (lf 153933775577110)) (node (lf 516145) (lf 1035927977370370102) (lf 516145) (lf 516145)) (node (lf 8634112179769926238370) (lf 999900282413105174) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424615)) (node (node (lf 1318945) (lf 128653330350186) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1026937270790029396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 118759605141536) (lf 131407411994831) (lf 131407411994831)) (lf 117659288002646))) (node (node (node (lf 106507) (lf 1053962166686400523) (lf 106507) (lf 106507)) (node (lf 1044936280432230564) (lf 918834391621926966) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12618104419007622332438) (lf 1044923083607244808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17047683296) (lf 972888581595545642) (lf 17047683296) (lf 17047683296))) (node (node (lf 1812127763) (lf 1026919681288339480) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1117018063994028132) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 1044926382410612748) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 8191264204709729747014) (lf 3277119) (lf 3277119))) (node (node (lf 14564139161) (lf 102266796474422) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 1026938375267713110) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 8191291199919214952470) (lf 131407277777123) (lf 131407277777123)) (lf 3252619)) (node (node (lf 1335331) (lf 12081004656) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 8412724221582542372950) (lf 6376005711) (lf 6376005711)) (node (lf 974931) (lf 972891879459389472) (lf 974931) (lf 974931)) (lf 125356406300772))) (node (node (node (lf 112711552868493) (lf 1053967664244621323) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 126456320917606) (lf 129204361715875) (lf 129204361715875)) (node (lf 9076798001593970114710) (lf 8781442887394336833544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 8191264192615101841456) (lf 3178765) (lf 3178765))) (node (node (lf 12147990681) (lf 8486457120597125791768) (lf 12147990681) (lf 12147990681)) (node (lf 136901614297269) (lf 1026922981836488758) (lf 136901614297269) (lf 136901614297269)) (node (lf 9371950412022486253726) (lf 7674755338759085572108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457357) (lf 1071984268622544976) (lf 3457357) (lf 3457357))) (node (node (lf 6862900449933387776138) (lf 1026932875696308300) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 56630151012419) (lf 128655343616106) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076843046387410583718) (lf 936849887898239002) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506559)) (node (node (lf 160535408844804) (lf 123157785968736) (lf 160535408844804) (lf 160535408844804)) (node (lf 16040845519) (lf 8634112174264247173210) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 999900283352629284) (lf 8523800631) (lf 8523800631)) (lf 1008906378532012043)))) (node (node (node (node (lf 1335431) (lf 1053954470104891403) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 1144030865128407124) (lf 12282290339) (lf 12282290339)) (node (lf 123159329734800) (lf 9371981942711529554020) (lf 123159329734800) (lf 123159329734800)) (node (lf 16712130793) (lf 891813892429758502) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695879) (lf 98966516727832) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1053958873117704276) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 8191264170624869285896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 999910180299456586) (lf 3195163) (lf 3195163))) (node (node (lf 100615985504407) (lf 9372062965723380514840) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911309471) (lf 8412697182392592056374) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 7674593214670058078230) (lf 6778806339) (lf 6778806339)) (lf 3408225)) (node (node (lf 6375858207) (lf 123155772211296) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 1144026463994773580) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207784521898) (lf 7305658338692754096160) (lf 129207784521898) (lf 129207784521898)) (lf 1116976279532273688))) (node (node (node (lf 581639) (lf 1026938372113596502) (lf 581639) (lf 581639)) (node (lf 15637733513) (lf 1035953270164340836) (lf 15637733513) (lf 15637733513)) (node (lf 22817710162) (lf 7453160220494521352200) (lf 22817710162) (lf 22817710162)) (node (lf 17114783935) (lf 999917875672891430) (lf 17114783935) (lf 17114783935))) (node (node (lf 9731940489) (lf 1026915283241828376) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 119858847940698) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 8781541996272953114686) (lf 3162411) (lf 3162411))) (node (node (lf 10268893321) (lf 12483723420) (lf 10268893321) (lf 10268893321)) (node (lf 175926021586976) (lf 1116992771199991862) (lf 175926021586976) (lf 175926021586976)) (node (lf 195719848542244) (lf 972881983183503382) (lf 195719848542244) (lf 195719848542244)) (lf 3441003)) (node (node (lf 10625756950164884619280) (lf 139648446742640) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495239061920104460) (lf 9150621005030519259220) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144045712696983758) (lf 7453340377673756033056) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 128654404313194))) (node (node (node (lf 1155211) (lf 1144034161180262490) (lf 1155211) (lf 1155211)) (node (lf 1044936280432214152) (lf 1008906384169500726) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 135804653084887) (lf 828753600028393480) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 999917875941326890) (lf 3293443) (lf 3293443))) (node (node (lf 1237139) (lf 1116991673835913240) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503578646) (lf 1117019163505655910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245099727) (lf 7453277316283856453644) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 127557845958726) (lf 3547567) (lf 3547567))) (node (node (lf 1270031589404983306) (lf 1035927980323160118) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369674947) (lf 1144031965579558998) (lf 15369674947) (lf 15369674947)) (node (lf 135805324288199) (lf 7453205266386399789082) (lf 135805324288199) (lf 135805324288199)) (lf 3449251)) (node (node (lf 11208532131) (lf 918834391085056054) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 8634112172065223917654) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 999917875270238240) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128654940913675))) (node (node (node (lf 918828891648401546) (lf 1144039659006836836) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633859947400709554314) (lf 139650460450942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 136904298930391) (lf 936849886690279432) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 127557845778480) (lf 3293453) (lf 3293453))) (node (node (lf 98966516727954) (lf 8265105198911463276568) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 8486421108292781178934) (lf 12416622745) (lf 12416622745)) (node (lf 193520556818464) (lf 8781559983183671934988) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424597) (lf 1071984269562069086) (lf 3424597) (lf 3424597))) (node (node (lf 8043618172539877081226) (lf 1008922875233304660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 118211393151171) (lf 139650460008560) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257893) (lf 7674701303260138422298) (lf 15638257893) (lf 15638257893)) (lf 117656804573195)) (node (node (lf 125905692565667) (lf 12483657840) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843434573) (lf 1144034160576168026) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114800375) (lf 8781505953182282924068) (lf 17114800375) (lf 17114800375)) (lf 112162668904459)))) (node (node (node (node (lf 1597579) (lf 981901276059746388) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 1053959972092461142) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 9150639029324633423974) (lf 6107619411) (lf 6107619411)) (node (lf 16712016057) (lf 999900283486847014) (lf 16712016057) (lf 16712016057))) (node (node (lf 7600842271574581133446) (lf 981870490875019288) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 981902378591273046) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287405265141786) (lf 8191291192222633558024) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 127557308973136) (lf 3178785) (lf 3178785))) (node (node (lf 118209782210711) (lf 112161730035788) (lf 118209782210711) (lf 118209782210711)) (node (lf 140200551833775) (lf 8486511180285328752694) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772459235) (lf 7453277321781414592534) (lf 15772459235) (lf 15772459235)) (lf 3514795)) (node (node (lf 14966595743) (lf 1053967667600113764) (lf 14966595743) (lf 14966595743)) (node (lf 120410416439491) (lf 8634040113371674230868) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574827) (lf 7453250305681208459296) (lf 69826572574827) (lf 69826572574827)) (lf 12080873611))) (node (node (node (lf 1630343) (lf 117656804786262) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 126455380836454) (lf 12416491657) (lf 12416491657)) (node (lf 14564368595) (lf 7453178234893030866952) (lf 14564368595) (lf 14564368595)) (node (lf 140204310388959) (lf 909828291207708714) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715081) (lf 1144008873553674264) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1035951071677956192) (lf 11879702701) (lf 11879702701)) (node (lf 52232909938767) (lf 8781343810401557757964) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 972891881472655422) (lf 3309867) (lf 3309867))) (node (node (lf 101715631349911) (lf 119858848301146) (lf 101715631349911) (lf 101715631349911)) (node (lf 6644359235) (lf 1035940076964331596) (lf 6644359235) (lf 6644359235)) (node (lf 15638241445) (lf 8191246163922941165590) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 123705863938201) (lf 112162267037772) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027432139) (lf 9371999948313946046548) (lf 14027432139) (lf 14027432139)) (node (lf 1144045712428351662) (lf 972886381901168672) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 112162266767436))) (node (node (node (lf 1155085) (lf 1035951066443415563) (lf 1155085) (lf 1155085)) (node (lf 1342130966160039946) (lf 100067638640694) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 122609976631495) (lf 972868788104249352) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 999900284157935664) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 819738702581776408) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1144042960293183594) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699612319) (lf 909828289194442764) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260743) (lf 8191291228506517274698) (lf 3260743) (lf 3260743))) (node (node (lf 102815008792731) (lf 116560716070996) (lf 102815008792731) (lf 102815008792731)) (node (lf 15302557890) (lf 123157785477216) (lf 15302557890) (lf 15302557890)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 15235080355) (lf 1008906383632629814) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 1117010363386036310) (lf 14027448519) (lf 14027448519)) (node (lf 16510632146) (lf 7453232293481722200100) (lf 16510632146) (lf 16510632146)) (lf 12080734320))) (node (node (node (lf 647179) (lf 1117019160485757030) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 1008918478797406284) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622493337) (lf 1071957875511640072) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 116560313417880) (lf 9371909843336049639448) (lf 116560313417880) (lf 116560313417880)) (node (lf 1116994424628740248) (lf 8412670160794827784246) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025179297) (lf 8781650055176219508748) (lf 123710025179297) (lf 123710025179297)) (lf 3359063)) (node (node (lf 10805813389) (lf 116558702444628) (lf 10805813389) (lf 10805813389)) (node (lf 1035945575395639430) (lf 9150539935839179931724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 7674755346455666966554) (lf 1925227) (lf 1925227)) (lf 9060614155)) (node (node (lf 15369412773) (lf 1008918478260535372) (lf 15369412773) (lf 15369412773)) (node (lf 7583965261) (lf 1026943867859796064) (lf 7583965261) (lf 7583965261)) (node (lf 17114783975) (lf 1044946175230820388) (lf 17114783975) (lf 17114783975)) (lf 123157785698400))))) (node (node (node (node (node (lf 155659) (lf 136351925198968) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 981901278542774356) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573325) (lf 9371981940512506298464) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577650871) (lf 1071984265669754916) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 128650377510923) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 1117004869854494796) (lf 96768634470564) (lf 96768634470564)) (node (lf 9150593986187843240088) (lf 1044939576281907208) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 9371954879332323426328) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550750362) (lf 8265105215404137693238) (lf 12550750362) (lf 12550750362)) (node (lf 123709622460577) (lf 7674566193072293806102) (lf 123709622460577) (lf 123709622460577)) (lf 3440987)) (node (node (lf 4228128799) (lf 1053959971018719318) (lf 4228128799) (lf 4228128799)) (node (lf 22012280840) (lf 9150593979034708475980) (lf 22012280840) (lf 22012280840)) (node (lf 1630361895557480490) (lf 1044949473094664218) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 102264783069208))) (node (node (node (lf 872488965) (lf 116557293158484) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 119858311069786) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 9372063010803357253738) (lf 14698602707) (lf 14698602707)) (node (lf 69826438225983) (lf 8781505954281794551846) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957261) (lf 1116978479696379928) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 117659824685142) (lf 16040468655) (lf 16040468655)) (node (lf 122060489244874) (lf 1044957168468213768) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 1071978769453793374) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 125355869569124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019321196232862) (lf 1026920778115612726) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007331) (lf 909828289865531414) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 14966579351) (lf 126454307094630) (lf 14966579351) (lf 14966579351)) (node (lf 8634004080183119200394) (lf 8412724220483030745172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 891813892027105312) (lf 69826438324327) (lf 69826438324327)) (lf 12081004555))) (node (node (node (lf 10268844169) (lf 1008926169741606923) (lf 10268844169) (lf 10268844169)) (node (lf 15637815433) (lf 139649520484464) (lf 15637815433) (lf 15637815433)) (node (lf 65426780905495) (lf 7674566185375712411656) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089209) (lf 972881984525680682) (lf 2089209) (lf 2089209))) (node (node (lf 14027202705) (lf 963869286505037848) (lf 14027202705) (lf 14027202705)) (node (lf 12416622757) (lf 1035953270701211748) (lf 12416622757) (lf 12416622757)) (node (lf 105784551419033653416149022) (lf 828753600296828940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 1044957172092092478) (lf 3359031) (lf 3359031))) (node (node (lf 14563942553) (lf 12080873584) (lf 14563942553) (lf 14563942553)) (node (lf 13624729795) (lf 116560715710548) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 1044946174291296278) (lf 65427854647335) (lf 65427854647335)) (lf 3506545)) (node (node (lf 1008894837821505680) (lf 125356406571108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 981902374027870294) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 8191264183819008819232) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 123157383012448))) (node (node (node (lf 1207006482449645572) (lf 1144037459715145824) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 129204227498147) (lf 119859251150938) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076798002144061571222) (lf 7453277314084833198088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260681) (lf 972886382974910512) (lf 3260681) (lf 3260681))) (node (node (lf 12147990675) (lf 918817894384107544) (lf 12147990675) (lf 12147990675)) (node (lf 1107989974220062870) (lf 954865387798429750) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9371954918371161194654) (lf 972881982512414732) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3375437) (lf 127557846040656) (lf 3375437) (lf 3375437))) (node (node (lf 120407194820755) (lf 12483526768) (lf 120407194820755) (lf 120407194820755)) (node (lf 6912860231) (lf 1144039662160953444) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266394310) (lf 7453277323980437848090) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408255)) (node (node (lf 160535408844834) (lf 1144014372453990454) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714443) (lf 8634103167064992415834) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 909828290805055524) (lf 8121147447) (lf 8121147447)) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981896874993221643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1053958872580833364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912791199888) (lf 1144037459111051360) (lf 114912791199888) (lf 114912791199888)) (node (lf 25233924214) (lf 7453277330577507614758) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 139646433361931) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1008922876843917396) (lf 3288719403) (lf 3288719403)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 127556637884486) (lf 3490073) (lf 3490073))) (node (node (lf 84023517546408279848181766) (lf 9371972893730832941080) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8523341855) (lf 963870383332311094) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 972867689532129302) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 6375596059) (lf 1026943870812586080) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 9371972922318135263308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 7674584212968361459744) (lf 130857656139978) (lf 130857656139978)) (lf 1026904287253135384))) (node (node (node (lf 73735) (lf 1144030862041055243) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 1053965469650600032) (lf 15637815463) (lf 15637815463)) (node (lf 14698569875) (lf 972854494452875272) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 8191264187117543702566) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288604689) (lf 918828892184739864) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1026940573888315482) (lf 12819226791) (lf 12819226791)) (node (lf 999919527894007962) (lf 972859992279531532) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 972886383914434622) (lf 3227943) (lf 3227943))) (node (node (lf 153933305790472) (lf 136350985846904) (lf 153933305790472) (lf 153933305790472)) (node (lf 516129) (lf 9371981917422762115126) (lf 516129) (lf 516129)) (node (lf 1876069) (lf 127555698081814) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 2214797329) (lf 1117021360918298730) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 9371972926716181774420) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 999900283084193824) (lf 131407411994799) (lf 131407411994799)) (lf 119858311258202))) (node (node (node (lf 221195) (lf 119855828041818) (lf 221195) (lf 221195)) (node (lf 1044931881714614408) (lf 954863188640956470) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 119311441748167) (lf 8781370829800298774536) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 8191264189316566958122) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 1035926880543096856) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1144039661758300260) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 828755799320117260) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309887) (lf 972891882009526342) (lf 3309887) (lf 3309887))) (node (node (lf 119307817394313) (lf 954863187030343734) (lf 119307817394313) (lf 119307817394313)) (node (lf 15235375299) (lf 1035945574522470486) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 999917874599149590) (lf 128108608643271) (lf 128108608643271)) (lf 3375481)) (node (node (lf 2617548835) (lf 136351522848888) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 1008923971792142422) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 8191291205416773091360) (lf 811091) (lf 811091)) (lf 126455917625355))) (node (node (node (lf 112711552966797) (lf 125351842578443) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 128655344173162) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509781) (lf 855785093397463048) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 1044946176036126768) (lf 3195149) (lf 3195149))) (node (node (lf 14295474329) (lf 8634031073187070640152) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 1035930181091246134) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 972888579582279692) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 127558248759390) (lf 3490125) (lf 3490125))) (node (node (lf 8043492070650799079562) (lf 1053954473460580428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 56630687883331) (lf 1117021362931564650) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266164902) (lf 118759605092378) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 100064618266635)) (node (node (lf 11611185315) (lf 125356809224292) (lf 11611185315) (lf 11611185315)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 127555698196516) (lf 7986798679) (lf 7986798679)) (lf 1035927978913873974)))) (node (node (node (node (lf 1597575) (lf 112159246647372) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 981902378054402134) (lf 15503515811) (lf 15503515811)) (node (lf 1728595) (lf 1053967664647323748) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 909828290939273254) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433759) (lf 102265051611160) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 116560313057364) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 1044946173351772168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 127556906319946) (lf 3244315) (lf 3244315))) (node (node (lf 118208171548823) (lf 12081004700) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200551866551) (lf 981884781841825846) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778806307) (lf 972868789043773462) (lf 6778806307) (lf 6778806307)) (lf 3440993)) (node (node (lf 10805829787) (lf 1117015863360159840) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 8043744303011894837332) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 7453232291282698944544) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1143997877296545816))) (node (node (node (lf 1122439) (lf 1035945571099918422) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 125355869208676) (lf 12416589989) (lf 12416589989)) (node (lf 22817710162) (lf 972859992011096072) (lf 22817710162) (lf 22817710162)) (node (lf 17114718431) (lf 127557845696550) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805715085) (lf 1053936881006100504) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 1117012566435889242) (lf 7583703087) (lf 7583703087)) (node (lf 69825498701915) (lf 7674539165976971395084) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7674755366246876266558) (lf 3195179) (lf 3195179))) (node (node (lf 12416393367) (lf 112162266906700) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 9372062982216054931510) (lf 1597507) (lf 1597507)) (node (lf 23891583012) (lf 1044939577221431318) (lf 23891583012) (lf 23891583012)) (lf 3457387)) (node (node (lf 88521357631641) (lf 1144050655263965304) (lf 88521357631641) (lf 88521357631641)) (node (lf 1495239061920104460) (lf 9371981933915436531796) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144045712696983726) (lf 7674701306558673305632) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 136350985707640))) (node (node (node (lf 1269899) (lf 1144034160575987723) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 1026920782679015478) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 7010510420318724866056) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 1144013271600185368) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 1144040761269928038) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612375) (lf 972874285930905612) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162439) (lf 1071975471858434118) (lf 3162439) (lf 3162439))) (node (node (lf 10404368998033136959498) (lf 1053942378832674870) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369674957) (lf 1144034164602814554) (lf 15369674957) (lf 15369674957)) (node (lf 128108608413863) (lf 972865490777276442) (lf 128108608413863) (lf 128108608413863)) (lf 3473785)) (node (node (lf 11476967587) (lf 954863188104085558) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 9371981935014948159574) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 127557845647392) (lf 2023651) (lf 2023651)) (lf 128654941184106))) (node (node (node (lf 918828892453707914) (lf 1053968763756265483) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8633913991695816810634) (lf 954875283268862028) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709622509721) (lf 118759604944904) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 1071975470382039088) (lf 3162383) (lf 3162383))) (node (node (lf 116558702772370) (lf 8412679151501408124952) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 918834387058524214) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 972891878117212172) (lf 193520556703776) (lf 193520556703776)) (lf 3473749)) (node (node (lf 10805813403) (lf 1026937273742819412) (lf 10805813403) (lf 10805813403)) (node (lf 127008023044291) (lf 1144050657277231224) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016103) (lf 972881983451938842) (lf 16712016103) (lf 16712016103)) (lf 119855827861515)) (node (node (lf 125906229436579) (lf 136351925502072) (lf 125906229436579) (lf 125906229436579)) (node (lf 6510223439) (lf 9372063002007264231514) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 972886382169604132) (lf 16712130791) (lf 16712130791)) (lf 117660227125259)))) (node (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1117010366875762774) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150867) (lf 1117019159479058534) (lf 14430150867) (lf 14430150867)) (node (lf 16711884985) (lf 127555698212902) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 1026906487148806168) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1008923976355545174) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 8781587002582412951560) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 122060287705182) (lf 3211553) (lf 3211553))) (node (node (lf 6715326495144419672198) (lf 116559776546900) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833759) (lf 1008906379606097974) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 7674638250666331865110) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 10671579287) (lf 125354795466852) (lf 10671579287) (lf 10671579287)) (node (lf 129206509461699) (lf 963886876006727764) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 7305703374689027883040) (lf 69826572574823) (lf 69826572574823)) (lf 12483526795))) (node (node (node (lf 1122313) (lf 117655261069323) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 1117019162968784998) (lf 15637880997) (lf 15637880997)) (node (lf 1745107) (lf 972862191034384392) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 936849888971980842) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456905) (lf 819754098428919832) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 1053965470187470944) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 828750301761896460) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 1044949475510583358) (lf 3178801) (lf 3178801))) (node (node (lf 101715094462601) (lf 123157383184480) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630403) (lf 112162669199436) (lf 1630403) (lf 1630403)) (node (lf 127558718603428) (lf 1044943975268007958) (lf 127558718603428) (lf 127558718603428)) (lf 3408241)) (node (node (lf 123705863938193) (lf 116560313548884) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082829) (lf 1144030862041284692) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372022478413690945710) (lf 8191246169420499304480) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 116560312827915))) (node (node (node (lf 1206973497100812292) (lf 1053965465221333003) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994736874783047434250) (lf 1116992775226589238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122609976533143) (lf 8191102041038283653128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 127555698294832) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 9150404799263056248856) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 136351522422896) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699579599) (lf 118759604977676) (lf 140202699579599) (lf 140202699579599)) (node (lf 3342663) (lf 999917878088810570) (lf 3342663) (lf 3342663))) (node (node (lf 120407194837147) (lf 117660227698774) (lf 120407194837147) (lf 120407194837147)) (node (lf 125358554316994) (lf 1144037463137697888) (lf 125358554316994) (lf 125358554316994)) (node (lf 135805726941383) (lf 828755800259641370) (lf 135805726941383) (lf 135805726941383)) (lf 3219847)) (node (node (lf 15235113123) (lf 1026920782142144566) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1144031961552912470) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 972868789983297572) (lf 2023543) (lf 2023543)) (lf 136351522545784))) (node (node (node (lf 81605370723245044590002182) (lf 1117019159478976523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1026932877306921036) (lf 97318390292621) (lf 97318390292621)) (node (lf 136903762026649) (lf 7453340364479616499720) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293455) (lf 118760007991358) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 8265123213309972791320) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321425) (lf 828747003898052630) (lf 15101321425) (lf 15101321425)) (lf 3424599)) (node (node (lf 87971467575436) (lf 1117009266290393172) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035945575865442438) (lf 8412679180088710447180) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 972888580521803802) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523915)) (node (node (lf 125906229502117) (lf 112161729675340) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192781) (lf 9371972933313251541088) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 972891879727824932) (lf 17114783959) (lf 17114783959)) (lf 126456320548966))))) (node (node (node (node (node (lf 548875) (lf 139650460082302) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 1008922876307046484) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 123709085556881) (lf 1053965465624068192) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372063017957162926262) (lf 828755801064947750) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1695889) (lf 1144042956669141003) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 1144026467618766924) (lf 96768634470540) (lf 96768634470540)) (node (lf 1117012018962530456) (lf 8781505937789120135176) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3277079) (lf 936857586492899398) (lf 3277079) (lf 3277079))) (node (node (lf 84022336846697872777953286) (lf 8634103130781108699160) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155389082) (lf 8412679167994082541622) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272225) (lf 972865490508840982) (lf 15101272225) (lf 15101272225)) (lf 3473755)) (node (node (lf 6375612447) (lf 1117010365802020950) (lf 6375612447) (lf 6375612447)) (node (lf 22012362760) (lf 8486529206778466173004) (lf 22012362760) (lf 22012362760)) (node (lf 131407411962027) (lf 999917874867585050) (lf 131407411962027) (lf 131407411962027)) (lf 954846692946640920))) (node (node (node (lf 2483101701) (lf 116555749425163) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 1117012565899018330) (lf 15637733541) (lf 15637733541)) (node (lf 14430134467) (lf 1144050653250650224) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640414) (lf 7453376409769309945894) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214731785) (lf 1144000077460652056) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1117010367412633686) (lf 11745452199) (lf 11745452199)) (node (lf 122060489244826) (lf 1071984263790706696) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 130857454469230) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 126455381196902) (lf 1253401) (lf 1253401)) (node (lf 1144019320927797406) (lf 9371972910223507357750) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442819) (lf 936849887629803542) (lf 15772442819) (lf 15772442819)) (lf 3359079)) (node (node (lf 14966841503) (lf 1117019161895043174) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478226456714) (lf 8634085149367948017748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 909828290536620064) (lf 61030076833839) (lf 61030076833839)) (lf 12483657863))) (node (node (node (lf 83572548509830) (lf 1035947770123173978) (lf 83572548509830) (lf 83572548509830)) (node (lf 15637880969) (lf 1144050656337707128) (lf 15637880969) (lf 15637880969)) (node (lf 12618104422856248672326) (lf 972865489569316872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089185) (lf 7453376411968333201450) (lf 2089185) (lf 2089185))) (node (node (lf 7674638256168252833928) (lf 981883685014552600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349513892) (lf 1053967669210726500) (lf 12349513892) (lf 12349513892)) (node (lf 105785658228184424395685918) (lf 7453232280287582666764) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424567) (lf 1071984267414585406) (lf 3424567) (lf 3424567))) (node (node (lf 12416393353) (lf 136351522717816) (lf 12416393353) (lf 12416393353)) (node (lf 14161600707) (lf 1117009268303659092) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 8781559988681230073878) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359091)) (node (node (lf 1008894837821472912) (lf 126455918198886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436465227) (lf 9150566962934502342742) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 1044946174962384928) (lf 202317723467824) (lf 202317723467824)) (lf 123157383045216))) (node (node (node (lf 95118293082253) (lf 1144037459110920203) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 123157786034272) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076770979996205891734) (lf 972874285662470152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 7674755358550294872112) (lf 3293449) (lf 3293449))) (node (node (lf 14295474323) (lf 9150503878454858579992) (lf 14295474323) (lf 14295474323)) (node (lf 12416639157) (lf 963872587053187126) (lf 12416639157) (lf 12416639157)) (node (lf 9371954918371161129118) (lf 7453376395475658784780) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391821) (lf 1071975472529522768) (lf 3391821) (lf 3391821))) (node (node (lf 120409073901723) (lf 136351925371000) (lf 120409073901723) (lf 120409073901723)) (node (lf 6912925767) (lf 1117019163908309094) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394278) (lf 891813891624452122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 1315106069256880132) (lf 116560716202068) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14966972615) (lf 1026940569324912730) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 936849888569327652) (lf 8523800679) (lf 8523800679)) (lf 963870384875814966)))) (node (node (node (node (lf 1138823) (lf 1008918473160097803) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 116559776186452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322190992) (lf 8634112179761805312100) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924214) (lf 8191147093527231856678) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 1144050653854679160) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 1026937275353432148) (lf 3288719399) (lf 3288719399)) (node (lf 52232909905995) (lf 7674755336560062316552) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 936859785516154954) (lf 3522841) (lf 3522841))) (node (node (lf 84023517546408279781031942) (lf 9150638986443679940632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719070564040734) (lf 9150548930943806783542) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 4228112407) (lf 1035951070067343456) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 9371981929517390020684) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857656139946) (lf 972867690203217952) (lf 130857656139946) (lf 130857656139946)) (lf 1035911484024225803))) (node (node (node (lf 188423) (lf 1008923973335646294) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 123156845953120) (lf 12416508041) (lf 12416508041)) (node (lf 8043744303020015894674) (lf 5903633718300100444168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783983) (lf 1044946175365038118) (lf 17114783983) (lf 17114783983))) (node (node (lf 5436088337) (lf 954857689203769368) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1035947773143072858) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8191246185913173721150) (lf 3260711) (lf 3260711))) (node (node (lf 153933775577096) (lf 139649520730238) (lf 153933775577096) (lf 153933775577096)) (node (lf 4228259873) (lf 1053942375879884854) (lf 4228259873) (lf 4228259873)) (node (lf 23891583074) (lf 7453340372176197894166) (lf 23891583074) (lf 23891583074)) (lf 3359083)) (node (node (lf 53328528744465) (lf 1144042958682570858) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535388921869) (lf 8634112170965712289876) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485263) (lf 127555698163744) (lf 140203773485263) (lf 140203773485263)) (lf 126455380754443))) (node (node (node (lf 352267) (lf 119854284357643) (lf 352267) (lf 352267)) (node (lf 1044936279761125512) (lf 963870387895713846) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311441748119) (lf 972867688592605192) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 1044946175633473578) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 1053941279052611608) (lf 5570224147) (lf 5570224147)) (node (lf 65424633159703) (lf 1053968768722354278) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025162959) (lf 7453250294686092181516) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 8781587036667273412678) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576584) (lf 963870386285101110) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14295867587) (lf 1053959973031985238) (lf 14295867587) (lf 14295867587)) (node (lf 135805726957799) (lf 127557845565462) (lf 135805726957799) (lf 135805726957799)) (lf 3408249)) (node (node (lf 2885984291) (lf 139650057732222) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 8634103164865969160278) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 1044949473497317408) (lf 811059) (lf 811059)) (lf 128654940913671))) (node (node (node (lf 774704907479523466) (lf 125353654616164) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129205167022243) (lf 12483723376) (lf 129205167022243) (lf 129205167022243)) (node (lf 136903762043093) (lf 891813890416492552) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 972891880533131312) (lf 3244301) (lf 3244301))) (node (node (lf 14295670937) (lf 954846691403137048) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 102266796113974) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 8191264172823892541452) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 1071978771601277022) (lf 3375445) (lf 3375445))) (node (node (lf 8043618172539944263818) (lf 1117004868243882060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 56630687948871) (lf 1144042960695836778) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 999900282681540634) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112159246352395)) (node (node (lf 12148056227) (lf 126456320852070) (lf 12148056227) (lf 12148056227)) (node (lf 5436465229) (lf 1053962167089184858) (lf 5436465229) (lf 5436465229)) (node (lf 7986798647) (lf 7453340379872779288612) (lf 7986798647) (lf 7986798647)) (lf 100063074762763)))) (node (node (node (node (lf 1204363) (lf 112157702848523) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 1008923975818674262) (lf 12282355879) (lf 12282355879)) (node (lf 5839167571) (lf 9371999957110039068772) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456473) (lf 936849888703545382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695903) (lf 954848893110747160) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1117009267901005908) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224209946) (lf 8781559980984648679432) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 1071967774337515594) (lf 3277083) (lf 3277083))) (node (node (lf 118209782161559) (lf 100067102130230) (lf 118209782161559) (lf 118209782161559)) (node (lf 140200551866543) (lf 9150566945342316298294) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181492323) (lf 828755799991205910) (lf 7181492323) (lf 7181492323)) (lf 3473761)) (node (node (lf 10805829783) (lf 1144037461124431968) (lf 10805829783) (lf 10805829783)) (node (lf 129206375243971) (lf 8412679184486756958292) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7674593220167616217120) (lf 1957999) (lf 1957999)) (lf 12080873607))) (node (node (node (lf 1237127) (lf 1035945568885194763) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1117018063457157220) (lf 11879620745) (lf 11879620745)) (node (lf 22817710162) (lf 8191029983444245594120) (lf 22817710162) (lf 22817710162)) (node (lf 17114718399) (lf 1044957170481479718) (lf 17114718399) (lf 17114718399))) (node (node (lf 11879456909) (lf 94568201453592) (lf 11879456909) (lf 11879456909)) (node (lf 7583703057) (lf 1144034164200161370) (lf 7583703057) (lf 7583703057)) (node (lf 53332690034719) (lf 972862191302819852) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 972888582937722942) (lf 3244331) (lf 3244331))) (node (node (lf 14563877015) (lf 116560313417812) (lf 14563877015) (lf 14563877015)) (node (lf 5033746499) (lf 954875283671515212) (lf 5033746499) (lf 5033746499)) (node (lf 15638241507) (lf 7453376400973216923670) (lf 15638241507) (lf 15638241507)) (lf 3506539)) (node (node (lf 123705863954589) (lf 100067639132214) (lf 123705863954589) (lf 123705863954589)) (node (lf 182524098199564) (lf 1053958868554301524) (lf 182524098199564) (lf 182524098199564)) (node (lf 1076488969238724782) (lf 972881983854592032) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12483723275))) (node (node (node (lf 1400971) (lf 1026943869403299936) (lf 1400971) (lf 1400971)) (node (lf 1342097980609806346) (lf 1035927981933772854) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 135804250415303) (lf 7453232278088559411208) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 909828291610361904) (lf 3449251) (lf 3449251))) (node (node (lf 1728659) (lf 837769596450029592) (lf 1728659) (lf 1728659)) (node (lf 105015777091735) (lf 128654940962922) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099679) (lf 855785093665898508) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211591) (lf 1044957172628963398) (lf 3211591) (lf 3211591))) (node (node (lf 1270064574955216906) (lf 100066028027958) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14228750530) (lf 1026943872825852000) (lf 14228750530) (lf 14228750530)) (node (lf 131407143526599) (lf 7453223280784909303834) (lf 131407143526599) (lf 131407143526599)) (lf 3506553)) (node (node (lf 15235063971) (lf 963870387358842934) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 1053959968065929302) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1071984265401319456) (lf 2023635) (lf 2023635)) (lf 12080701552))) (node (node (node (lf 253969) (lf 126452897808486) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 963882482523619404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043033) (lf 999900281473581064) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211535) (lf 1071984266475061296) (lf 3211535) (lf 3211535))) (node (node (lf 116560313385106) (lf 963853890657894424) (lf 116560313385106) (lf 116560313385106)) (node (lf 136901614280857) (lf 9371864823832450269238) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025179345) (lf 999917873928060940) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 88521223397517) (lf 1035944472997576788) (lf 88521223397517) (lf 88521223397517)) (node (lf 963883583311200390) (lf 8412670172889455689804) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016101) (lf 8191210137324945391642) (lf 16712016101) (lf 16712016101)) (lf 123154362793995)) (node (node (lf 12148121765) (lf 139650460385406) (lf 12148121765) (lf 12148121765)) (node (lf 7583965263) (lf 8486529217773582450784) (lf 7583965263) (lf 7583965263)) (node (lf 16712130775) (lf 8191246171619522560036) (lf 16712130775) (lf 16712130775)) (lf 119859250413579)))) (node (node (node (node (lf 1597587) (lf 1035944471588290644) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1008926174841929818) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698586323) (lf 1144040757645934694) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 1071957877524906022) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 1035913686403563544) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1026938374865059926) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 999917873659625480) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 15571026104) (lf 3244321) (lf 3244321))) (node (node (lf 7895918115861830975622) (lf 117659288174678) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 860289795624386718) (lf 9150593966940080570422) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 972874286601994262) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 12819095707) (lf 1117018062383415396) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 9371909876321398472788) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 7453277327278972731424) (lf 62129856897103) (lf 62129856897103)) (lf 126454307012619))) (node (node (node (lf 1677795333) (lf 1117010364392734806) (lf 1677795333) (lf 1677795333)) (node (lf 15637717129) (lf 1117021361992040554) (lf 15637717129) (lf 15637717129)) (node (lf 1777877) (lf 6125039683181291503624) (lf 1777877) (lf 1777877)) (node (lf 140204310257855) (lf 118759605223466) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940553) (lf 102266662223896) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 123157382824032) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825364451407) (lf 7453205258689818394636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 999917877283504190) (lf 3211569) (lf 3211569))) (node (node (lf 119307280507017) (lf 125356406440036) (lf 119307280507017) (lf 119307280507017)) (node (lf 1663171) (lf 1026937275756085332) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7674755344256643710998) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 123705863905425) (lf 117659825176662) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758980237) (lf 9372062998708729348180) (lf 13758980237) (lf 13758980237)) (node (lf 62129856716849) (lf 1044943975939096608) (lf 62129856716849) (lf 62129856716849)) (lf 117659824472075))) (node (node (node (lf 9887797105876965343236) (lf 123154362925152) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816082665643) (lf 112162669756492) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804653068439) (lf 828755799051681800) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 7453340386469849055280) (lf 3178761) (lf 3178761))) (node (node (lf 10537345171) (lf 1026922979823222808) (lf 10537345171) (lf 10537345171)) (node (lf 1107989974287311014) (lf 139650057355376) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 140202699579551) (lf 127555697999884) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408201) (lf 127557845991498) (lf 3408201) (lf 3408201))) (node (node (lf 102814874558611) (lf 123157785837664) (lf 102814874558611) (lf 102814874558611)) (node (lf 15302557900) (lf 1053967669613379684) (lf 15302557900) (lf 15302557900)) (node (lf 135805726941351) (lf 7453250302382673575962) (lf 135805726941351) (lf 135805726941351)) (lf 3416479)) (node (node (lf 1017906985415508131) (lf 1053942379906416694) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 16040730831) (lf 9372062999808240975958) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7453250307880231714852) (lf 8523817079) (lf 8523817079)) (lf 136351522422795))) (node (node (node (lf 1187979) (lf 1144040758250029158) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1035940076561678412) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930329) (lf 7674701293364533772296) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326223) (lf 999903583229689918) (lf 3326223) (lf 3326223))) (node (node (lf 30238247673875) (lf 9150566928849641881624) (lf 30238247673875) (lf 30238247673875)) (node (lf 12752216234) (lf 8634031089679745056822) (lf 12752216234) (lf 12752216234)) (node (lf 123710025113761) (lf 7453178242589612261398) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 1302559) (lf 1144030864054665300) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 9371909871923351961676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 8191264180520473935898) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 139647037456395)) (node (node (lf 1026919682631049378) (lf 1117004869317623884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7584096337) (lf 8634112177562782056544) (lf 7584096337) (lf 7584096337)) (node (lf 17114783927) (lf 8191291207615796346916) (lf 17114783927) (lf 17114783927)) (lf 126456320278539))))))
set_option maxRecDepth 524288 in
private def p32403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9647dc86b70d6a14fc3a5875d0ca219dc35f800d00fa0ae41b0903f87ee3aa478a8eb482ab40fc0aa903d9ab632cc6af80310532012c7ed4155a07e01340c5903d0316013414c81551c72346c0e880cb1feb05647f4825c8d2300c41e283e707d6083472385431ca10fbe14c84e709c20f14220900c82ab410414c803103160134197904301963fd46308ccf1b3602a433380250336049c72584fb038e030c0aa8e490d261a443ae875b0cee19ac03e83ef00bd411e27384e9208b10942554ff5853200c40c5804d1fe9410e14c8031009a3f6c68c504189520a1c4ec503fa07e356c1668cfea07f01340c59039207b38347048d110522032c0ac903b84b63fa67f48696a073013414c82cd1a3630cc68c8cab0152074481bc0251fce097281ac0c308191b3638686cc9feb3e240ac8ff50d6140ce70a9031859a3492817c75b0d2140b602580a30052017280dc0550342406a815c01f06b540a606a8022a04f065c04d5025824e011a104c0310411408e01a8046a04302c41e5807ca03f08ec142467b8cf601f209ec13d008d40060189000a03b03141ed809aa03703141ee809aa0330734103501789f6119a80ac2ed05bd1ca63a48728841b083403e5013852a3e22808c057053e026a1d3c059074d3eb603e8fad02110eae02c83aaa01b062c026900ca01f0b34333500d81960b347e6500b84ba00240a95009804a0182331c6630d6d3ef67de805c8cff19fc03e5007887e04dc2455005805a04a408446758cea01f27c5cf8b0411400e801807c8e931d7c3a485d29f6f10fc1ab4fab805a009c0214f938252029c1478667805a199c38686b1040e00240018f928ccf00b433386891f6d08367d5820ca00719ec365c7390d9540060658189009e0b340a98fef1fff3ebc34a4f99801a01f47cc864e9ffb1c3435d4ffb813210427fcc037034a115408f4ff783aa0a1a16bc0d305ad1b7636786dc9feb1c3434c4fbd9f7a01f27f9c67700f93fc6331866e9fdf032c0834fed883612c424a4feb85460c9212bc04f04ad3fa639c86b89fcf01747f2c6bb0e1a19ca037c053016e0a040374fe388323e0232dc65b0ded3f8620984f29fbf1d94381c75f0e051d463a987509fbb19f403e46ff8dfe1c6c3b546f18ebe1bc27edc1d11f8f3f1c7c44fd98bd212e43154fa9816a3ea23b0c7630ec23de27ebc3df01353f56041808900dd0b5e01b81a305ae04727e9c25900fa3e6435a46b38eb61aca7e8c07d1f563e227e7c74b0d591a7e34f86638e96198a7e6c02f00fa3eb40874fcb818614140e34fb58d6a3ed415c466d8eba19b27e4ceff0e393ee6027803103a23ee47e3c2590d563f163ae86b49f573eac3564fc380623ee27e0c1811f7f01f402f8fbd8cea1d6c3354fbb80a601ba51dc59b147519e633c807c8db31d2c36c4fb983a208227dbc0430002041a7dac75d0d7d3ece02c83d901353ec67d6807c9f5f1d2c3424fad8d0a3eae3a586789f53014c0bd806e8d031d6c3404fa7805e009c05381290e83010c03e87410cbd3e9639c86969f1f3e3c3544fa38312041a7d0c2ad05c53e7e3ad86a89f3b1d7434946d58eb61b527cdc07d0d263e663ae867682df01540b74f9781a604727cac6870e721aba7c9c10700863e463408f8f8eb6197a798c0591e61195632a86b09f1b1d94398c75f0e613e2e358807d0caa19f20b9c05502e53e260e8820682e703640b947418eb619d232cc6590e813e1e05980469f0b01540b94f0388ca119c1f384e48647177c7814321864602541904f5187fe3d427c1c1db0bb53e0621a8f7f8dee183c32dc65b0ead197632e87609efb045c1714f7b8bc2182a7bcc5df0c55197632e874d0c1d111e2f68367088d3dde0d383251eeb02642744f738bbe183a7b8cf3500453dbe37984349edb17ac31546c58ec61b127b5c4f10de21d7c3894f6988361252767c59d06ce3b3a7b3c3671da91c0608282d28de71d4c379468d8cb61a32363c7630e01195e32b86c705a53d962238f638dde1bee3b186fa9ec3176c7afc01d003e14aa7aec069037a05f27adc5f11eb304142244f57855209c27aac2a704e53d4e31385c10ec21d8c39d4f518c163d3e27884138ea21d4c38a44098812021c2094f4d8bd60c2c1684f4b882e10ca7a4c01f06ad3d1e0ea83049e8b0c04182805703aa0aa41394f2987ce3ca278dc3451e353ca62288f289e8701641f0834507553d061f381a508ba138a79fc03b06f218041bb4f3d806a02ec0a080469e771ce43434f398a9a154c2ed4f37811a024c0114f3583ae176a231c60108c600ec1f083789e6700ec1f083769e630f8c1d54f2f8176065c09c81c09e5b035c2174f2b8baa17642324f298336138a793c5f50c41053605d8035029a011a792c1450915072606980f48387072404181c29e470f742084f21812a071278fc0c1057d3c7615285ba9e3701641f083a288d311a42eb84629e330f74208808309cd3c5e23284630c023c52788c059067e3c4278ac3db09cb00ec19e837889c3139404b84e09e2700d405f80469e230eec1ec83a29e1f0f6c1bb4f0d83ea008a785c1d904e13c2630685311e0f1d3c38fc75f0e3d3c161c584989e0718343148f018e9a3bfe3b187609dfb178c3074efb81ba05b277cc5e50c1d108e210842300453bde0ec82a7043d3bd6258841b09252e161fd83ff1709) (ReplayFast.packedGroup 6 0xc4106473581423f02397c1831f4d118e231846486d30a5c1b4472d80764072395c18320091c9e0c18f928e47012c8044721852a3ee2021c02d0085054e0268152840f00c41034065809601920acc04d02b10176025805c871b01441c6437180660dc2105c0310415043e017810e821300bc084410b805e042a086c02f0219041e017810680bf012c02f40638096018a38dc3fd07610976027825c8e331d4c39546fd8ea61bf2373c7530e411b8e3af86e68d4f1d2c35346758eb619d2326c75b0c991b4e3ad86e28da31b4c368468f8da61a3a387c71b0e311c2638d87088def1c6c37b46ed8e361bb2386c7430e691c2e3a1872c8dd71d0c37546e18e861b82367c7430e45174e3b185d28d871d8c39746bd8ec61c9a35ac6cf0e1d0b0e38682c28d4b1ce438546a18e721a82006c75d0019193e3ae86a48ba71d1c2e942c38d860b0a006c64f00191936326800c8d6300c48094693819600bc7d1468980ae3d52343c0571ead19de01d8f0e874701641d1407580a601d2039c05300e50e9602c83a4875301641d4421f8072087a13cc05704f109c602b827084e7015c139427580ae09d21bec0571e1509de02b827686f300ec1bc411d806e0472091c0370245049601b812480e3014c0384121806e048208fc037023d0dee02a8efa82db01540b6416b80aa05aa0b8c05502e10dde01d837a85af00ec1be425980760dda09dc13505ad01f61a28f3280c300e477b404780c2011c7108e5f0d3a36cc6b881811c86013403e81351cf501f606980ad006e047409081a51d720744147803104b21ad43ae867700fa0f4c75b84591d51011e02380610d0e35946328e0d1c7201340c5802d0532074412e86b50eba19dc72b813b1b3e029c03e813501a600dc08e8121034a39ac1e98e6308b239a209dc037032e04ec08e80c906d11a1e03086890d261a1a356c52700451a4e349813b1c751aa611e8e4e8d13011c03086a90d1204dc09a8e908d131ab434481d10062013c14880370316097435a875d0cee034c08e8121034a1ac4054807d065e37141e98db90d7711646e146b1865e310a356c04f052200dc62b8d5b0152062c069811d0242069471686ad0eba1ad412d46ad805a19dc03e83d31c4e116471546a980c21a7609886928d2b04ec70a4693832e19f601b8f96827b02d40e0404780c2011c6b28e0d1c720a640e8813d19a6034c3298d9f01421a12329c037032e04e408e413d827a395a023c0610ca619f40238687865e366a33ec0470cfa1a1c344c32f1aa51a1e0e88291065e32fc0518685809e097435d870d0ce60da4000805c8cfb04f41978da6827b02cc01b813c86d3013c0c583688ca7011c328c32f1b29055602786a10d3a1ce43ae86b90d26402a023c037027202ec023406182aa01847108e5f1ae2390c697828f009a074479e8db3015a194c67182590d761c34339805d00521942329cd711e7a36cc0658189009a02cc0568035204a07441478031006a09647dc86b70d6a14fc3a5875d0d0a19dc084807d08820dbc1e28fda8ca337bc11d8e7a80c301846b28e0d1c72346c026818b01960a640e883698d2a0972030c2910d0e19443568d5f1a32333c026818b01960b340308ddf047638ea030c0a3006200d40e68029040e1ac4354870d0eb619f432986730d121af403e800d00c2043c15c833506d20fcc2208e471e1e3922356c6ad1a4a091c6a246ad859a0744027803105223f1a34ac6bb0e1a1a640a94687806a02cc34a86ad1abe346481282cd0d7e1a1c39c86af052238ec018823b2032377a7c4c1d11f0f013c0188fc68d5b0744027829104ba1adc3a586ad00620a447c49033059a3f9c0bd80b3203e3eea35fc18b00620b347f746959ab61a540938697806a3e1a34ace091a22032c017818b009e0a440a986950d2e1d2c39c86850d723fbc12e9033039e08ec6ed415582aa388472f8d711c8631f4697818901520744026828f00623ee412c853f0d6a1d7433b86bf00fa0ae41b2903e9fb70df475446cd809a3fd20aac1551c1a19467048d5b041e344225fc62309c1096e027825a841f032c0c5804f0522083c0a944bb89763f3408784bf0d121b3418744bb897a12ec801830e841f013c81d415582aa00c414c820f20660b3467f8d1b18663464026818b03a2097435a875d0cee19446a18fdb1fcf0cbc6814fdb816a066c348c17b02860702328c0a900fa0f148108d3f01720cbc6818d4106c314142084157809a055a107c2990062083c6af804f1fb5083e14c8031009a3f6c0c582991c7234646308f930152366c33381271c9605ec28381c282ab0d840aa820f1c1a382462b8cc70522013c328420f859a40e467f415586c240f41b08155009a083c7068e0918ae331c1488651815200947f3825a841f062c026803105321a446328e391a36334c0e880cb013e009412e86b70d6a1d2c3ae86510d0a1ab433b800d021e083c03e836b866a0dac220853f078a3ca6731837f80760dfa348c299006201347ed8299031601342468d1918c2333c7c980a91b36199c0938e4b2082066c27d8691038e3ca427180c31c8e110472483c9201941060c580a91c963e4c6cd80250a0e393414c803103160134820900d078a0f2c724904381861042820c4bb1f790d867108e5f1ae2390c63e8d2f19c600c4147804d03a202a40c480cb004a)) (q (ReplayFast.packedGroup 6 0x6047ee866300c631c47898e8f07e63bea205c20f1ad20cd40e8828f008e09747fe86730d721a84051804f0062083c09e818103663f74331806309da0f141d683f118e23a3c05f840a808f083c6b4820f19b604f419a820f008e1aa42cf8c708e431ac47348e848b3f06046328d25034602b40e8804f051e00c412e8efb0e421adc7e28fcf1fe61ac42cf82c91d2d1a7e34f81b298cb060480480fd1b011d2e19e84510e8f0f9c12c46a98166083c1bfd02306db0524748436b8c823ee2107c047041e0db47068d651c72334c02686a91b3e0604050874718ca0dfc012813b06d6346a3a3ccd31c1a0a546cf80a11bb608ec6f046a99c72074414a8cd31e7a3194331c025013e34421b6c331066a0a3c107836d1abe32cc0e880a30cc63f6c61d4663847619366ed8d5686db0cd41078047027a333c6cd836d18c2193409381991c963f2c72483811c8e0cf421f83c306ad19361b68c6101460a3c326813b1a31193601280430cbe0664026803103121a4c33a82c90c9a392406181430e96071a326c3cd079639447358e4c86db091c72743358e8e3822107c0471f8e0db47068d651c7231941078d9f06fe0cd473380a703020134326436b81960daa326c29503a200c412e87211f8a14fc7f98f1506ca398a1b5c29503a200c4021865f0d023e7c33a864d02120dac7e1437f82520dfa19ac0a703020cd41bfc13b1a350cd6065804d066a009c6f0823d1cd90cd614a81d10062010c32f86811f3e19d432681091f860f141e48335088214fc794436d9f8e011c3318e091abe3184147804d015204ec68c81890196083c6cd86a9025200c40e68fab004e1cbc32f8661001a0f143408f9f066a0424104844106da14fc1bf8e468cc7198c3a38047200a402c09d8cff03064022805c663200a1d1c0c09009815a02e40e88031051a013c12e8fc51fe60f141e0840c9e170cf41ab4df980420d626c0c181015a0744018828d009e0974390900b0d6e3f1429f8d3f1f5e3fcc065872b078a0d9422082d71d91198e7e38047200a198c61d813b19fe04a47858d57047a3602331d0050e8e011c3318181015a07440189009027637e4094900b1a7d37e60e88031047a3c2c0c080ad1bf2402e146804f04ba3bec7e283f71fe540260c081d1051a04ec7fa8d44a00b011c09e820f1aa53f1e0a386969f730ac42dd4f5781ca397e0f780228cc704f43a380470cc602cc09d8c33019606047dc4663808e1d1c09e8f57015a06040e88031051a013c7e98663191e0f140e887211df614fc2cf8c97056216ec3208c9307a63c54644466380a60744018828d009e3f4c1e283cb07920f346498c89192e069c01d8e5e86df13dc22884e304b20d1c255413d8e8e0744146836f015204f43318fc7197d198e09e836f0e8e011c33180c30152074414690051d1e336c12e8efb1ffa19cc1fd8722a00b02a4146813b1fd219ac34a81d11956400e0c48ff581963ed27f7c043004a336a7f4c1d11fcf1acc12e4663827a0dbc054874703a20a340238fe7024e050c66d80250cc53f9e05481d1051a3f6c66d819903a200c4027813b038e32ac0c48ced0a0a13ec6758fbf19dd3f6e054828d1f8f013c81b4e698caa39a27e0c04f1f7f0f2c7e94fb983a23ee209ec13d0e8e011c6d381d10276340c06581891f730a347dac1531fd209726e4cdc1079a0f2c6e486411b8904f609e80469f4f3cd40ff4fa387d2139209ec13d02863e5e0a28e909e1702a41468e20827b066409e4d8b82f607021b7c747051a011c1b78f0b1f2e32fc62180a31b153e5e7cb80a31856336c1238cf09f2f06640e88031051a013c7cb872104ba3bec35b8fc51f9e081c164869d186606247f9859f0ebe325a7cbc1271f2702ec8114f0b86de049c785869718853e2e1e48db89f0f049c7994f0b808e06641b7812702790dbe1b780a31e1632fc79e8c2a9eaf051c8114f558a120712799c509038d3a5e3af8e9686df1d1c1468f0b06de32fc6218d8b9bb6362a787c1a30cf90dbe0e88031051a013c79e872104ba14fc35b8ffd1f5e3f3c10382c90d3a30cc0c480cb02123f74220836f078a0b5c6444f0b8e8e011c7878c431e663c2c0e8828d04ba22d435b8fcf0b22081c31b82c9060a0c82799c1471b4d3c3e0cc80b502f607040a0814318e13bee1468fb504b9362e77d8d8a9e170a1477dc23b1b4d3bde1588637064939ae32082b1064d39a61e98fdc9cbf0ac404d4d958a760d6a3a3c74706623652716c0b9078201ca715c53b1c4f0cf41ad4e21839e009c331c25d0cc6010a6edc029039e344602e8fe504b91d1e3a38d111c29356e1a180229a23331c6888ddb047a38ba688c28d0052073c12e86b718af1a9c0f1476386860d042ed469380863e4434947478e8e38523afc2b10c6e0c9a3a3c047041f06640a1813c808f011c10787471c72397c0e882970ca11d7638784f08e8f1d1c1958e428eb7030c205474b8e96392a3a9c1cd03c51aa63548dde8e9713ec2828e4d079639223a3c20f051e011c1648f888ca30b247c3425b852e3e22107ce211c12383414b820f198e028c12d8ffd0ce638543288c570d2b009402e4651998e028c7048d5b0476376c0e78684841f38847048e0d0ca2356c1078d110d2a356c1078d11032e04f60bd813c8977064c25d4685852e1a123a1c04b1f7d1ce60188f8a841b) (ReplayFast.packedGroup 6 0xc40278361068e04ec7498da71d1e061c7df434798fa0d1c09486bf07e10d1e1a383f086c3096c093836106d3034c09d8ff91d210d8612d829503a231f41f882a306c204a461d86411a350d861e28c7d1a06372464480cb1b8611441b084ea84b70a540e88031009e383425d836901a6069464a81d10062049c0aa825b059204841bf84590aba0f2c1e98ec88abb3b6c1e48eca86ff3b641e58edc86d312ec04b8e0d052a0744018864d0352055412e86b71f9e0da40948d411a7e0f2469b8451052a0dfc7e145578aae15742ed436983a2340c06583688977049c25d80d3023a047c164825b1d6a3adc22c83811d5112ee706829503a200c4027864d02aa1a1435f80cb02520b3436684bb1b891a160e8864d1c1a00c40aa832d03a20a5412e86b90d960f146e08d030792032c1668db90d9a370c1878451091a188c275464d9b6604a4697437f8a7e0b5a1b0c48d0d990d1e6e083cb1b890a5e6b2829500f2049c023829706fe35ec1a380c1012e0d846be437f852a049c1bf8d7103320d1a1bfc295024e0dfc1a3c3471ad10dfe0cd8d7f07960dfc0cb8cfe86ff0a54018804f031e0b347e84347818207040bd82350c9a32ca14bc047018201e4093837f052e06647994297808e01e46b2837f052e1a140bf8197033639ec14a81d10062013c8198e93068e3492342c0c103a2049c0e0817b1cf61a1466d4297852a049c63081970d223adc28281c302f60a5a348c2431a8a074414a825d0d6e3f3c3484c6181823e1a1bfc04700f23594060812706fe0a8c0cc8e2088bb14ac2ed437f824e31841bf817f032e066c6498e7a86ff049c73d81d10062062c0aa83690192032c747837f1a4a0f2c08f845d1d25318614a81d10062013c630817f032e066c6498c959d6a3efc75c4c93852a0744018815504ba1adc7e786910d7d31860608295038205ec14b829503a20da412e80cb0d6e3f3c6498cab1bb608d46844c3b9a7e0f346a3434781960d1a14bc235052d1afe69f83cb1a851a4616686b086db011c64a804706da01e22cfc12720450dfe73d8e8f1d0a0f240aa436d824e34421a4c0cb059a0d1e25d86cc85b7090461d429799c6376c6f7428185b6055e1a483470bb5055602782971fa501e60238d6502aa027403c81571abe0db463080a70156027c6cd8e49199e3ea40bd82811eaa377c0cc8197039a390c68c82cd0d7e3e54103436d808e0dfc0abc15500f202746b281d106da029c055809f02ae354c6bd8cb302f6142412e8f5503861adc0cc819702863f3c2cf8d7082af05541b6809f014e01e46b28691197e38bc6718cdb0276055c6554e2f83a2097435b8faf1f9e1afc6498caa8d2305541b680a7013a011c7178dc7033205ec3488f97038138be0aa836d0156029c6b28079008e38bc6e3cdc71b4d38be0e8817b04ba1adc7d78fcf0d620b2434e8e2f1c7240cc73d4e39828614240e14e2f9d6a1afc69f4dc78486371a6fdc76306ad194e1ed837886db011c32981551aca011c1b68dfa9c43071c3238d1a86db0db4638813b1866032c0e8807700f23ed2348c1990d210db6120836d1a2137ee6b28155008e37ec64acc71048632526fdc2411cf6074403c825d0d6e3f3c04e86b11c5e40c2328c6510d39367e25881b282ab055471d81551aae011a6c5c1cd1f563e3c1034d578486393a1bfc2411c7505566b2804702aa0dfc6ab8d8b052a367a6c5c2951fd2197c7d58d8a9bcb0f2c33a4d9f9fd2197c7f74d579aae367a6f0c2a3057d367e7d58d8b1b3e37926c5c235048637ea6abcd8b0cbd0dfe0aa837f008e355c6b24d8b852a3fa26abcd69052a07446ab8fe70cbd355e7d582351aad360609a80f2992f069408e4c938d620b2434e437f808e35940aa8de106fe39ea647c2a5057d0dfe6f0837f052a38821bfc2351bdd05566b2804702aa194c1bf80bd0182310c6478181052a07447fa437f86fe055c647cc33027631c2644cf8b1b810dfe120837e98fb06040c48d0287e30a540e8804f00623f4a0abc29503a2400a0aacd65052a07440278031008e055c05e80b70182031461d8c7d188630ac7068c8f02aa3ed412e8d81036600047e2866b1fe60fc402f4157808e055c329cc3b048235a20abcd6503a2011c0ab86530d0a31f2329c2951bb608dc1208de48b3f40cc35841579aca0a540e8804f0062011c2cf8e0d0ca631f46158c432002014c0aa825d186606cc35c8fc5006e13b47d28ff302ae0f1424684b3192606947a0809b19120a941ea8c968ca735940238e4b200238bc1208d248b3f35942cf8c7d1856400461981970262362a2cfcd65052a074471c8ce306d2400412e80c919561adc3298fcf0b3d38e60bd8e389c97090473d4e47806e409a71ccd65008e0a540e8825d0d6e3ebc79782411cf61afc6924e2f8266408a706c18b030236ca704c09f004a010a27fc4ff038937866c0865f0086000400183689b030a5c81786b31b02002412e4d9f854602dc14082be9b03062c0a94d65808e38541218e2e9a370c141924d11817a408a632c2c701f51aa62dd85b9041f14842c94047841e011c72b466381a604922cfc2c90d61011e10780471c75102e3b1835a86d70fac1b542dd85ba176a1f9c3e708ba0b5a19ac51b0b2504f6290856a808f083c6b4840b024e0cd40e8828f008e09747fe86730146013c018820f027a))) (q (q (ReplayFast.packedGroup 6 0x195c3b34eb98dee3ad63ab8ef89d5310441e14e97896a1252749c05900aa4112748c05300aa06ec0be479d8f3a1a7473dc05300aa05f23fcc4b50ff139b608b841d1e0539a60ee85da9ccf176c0ee83049cc7013c1468fdc9caf13a4041840e89f713ec2744e518532064c33c4dc39dba13bc6e14e4d8bce18a2725c0c11c93066404d4e4387d20b5a71dc1d504e11d863b0874c9c73106424a4e2f8a6a3886783860c9b7300dc6dc4e0d884a3252299c5110a6537be692809b00aa0c126efc647064d376e2e18dc98cb21d526a2cd450e9d371e37987329b8b3f7c24a4db9807611a26d9c025075e017a6d3c645064d366e02e8fe504ad35fe2b0821e9af3062406581529acb3fc402e4d2580ae0aa404d4cb9805e3eb265bc5231887180c2ed425d851a073c12e4b59833a03640924b4d87c235925a0c1831f62043218fc19f05fa0aa418f468785fa1a1a531c58111030c2412a82fe90fb1c243b587070e1a166c2bf85c90c4d21e623683568f9b3bfc31342f78be60bdc53987cd0bf217dc2ee8a63149229bc185859d0c5224cc3b280ed0de23d2c53042f785ee03ac43ac2c703ee246242dc50f0a61208620b8820909313cc41bc70f0ed520867ec84350de61d9a3e6c5f514d617d43e680ef16811f362fb8b4d082e17e457685f316d210d43778eff0f9a1ffe1858f6c8f9b17dc5a685f316d212e43248b588f5f07dc163479f8bbe3f8a3c7c425094d05ae06a816a88f311e43cf47218b3618a223cc7cd0f5e2124621887d0e42216c23c8d248e431c844408c4310fa013402884b519121c1438186f30e2613cc0d8878f08fa11dc4108f4b106d1ebe621887d009a012c324885b10ea18643ff81630f5e32e243ac7ff02c6310c43e864910b6013402587af196d204615483268f5f1c844408051009e05e46bc887510f2346c39b86ed0ca2204403687ae9afb0fac2dd4d798f5e34bc3ff4d65868a0de263ec52f0dce1cca3e6cc7d0f9a208263ecd7d0e422204028804f1aca216c63e84391af2212437a83990e1a21d468d88789afb35f43e6c79f01e21f326bec81100a2012c41083b70dd21bcc21c43bd877a10226bcc051009633b41e08ed907fe21e26b8c3bf1ad30cfc1ab4d659886192443e4d5f873205ba6abc6f10e3e14bc2e684329aa712f424d4d47882e351637884329a8718142354d418c0a0b82361c6c31a3534fe1a083569a6f181408b82e098871e7c3e68c43109203c4692cc7d1041310e69287211102177c3ff879f02c6129c2578c429a5f099c1824d258e4222042ef8415083e3e044104d1b8b36160a68cc51b0b1934261cc84a48d871b0c3724d038de212e467fc71309e132560b184a69927147c0114c89896a125a63ec04d00a2318e1f78c6188323dbc3824c438c1e1c8444085df0e9a3bfc3158c3b86120c02619c2a906491c86323864510b621f443c879f0f9a03c407588210f1e06c4390872987fe13d2390c7130e2a1bc43a884350b96183a36bc1b109e91b3628f851d00451b2e1f684f08d7f107c25246bb80a2013c2c146b9837a06dc04d46b783f60b1a358c2670b1d1ab628d853c8d23099c17f46858dd61c1a339c1d504e51946028804b07691936028804f07e1167e3a88732876b0ff41da44ff8c7e0c0227bcfed097f1c1425dc7510c1d0fc6288858487df106424c43d7867a09621eac7290a910dfe19f83aa86df030c27f43698cda1b5a14ec36918c60a74635436d8a4216321b4c2930522321a1a4c4d305b710942524297833a03640b542958a4216e212dc18f059a041a0b7c425099212920aac0d5032a05d40b5407782d605bc06e84a4808f011c03b8d571c7501e604c840c80ef01e40aa804100ed06b60cb81c680ef01dc0aa8079008e06b46388155013a167c03c41ad848206b4621407780ee096a140c199038d01de6b2829503a2011c16d865102aa01dc6b2829503a23cf47fa8c3284b73cf463841559aca0a540e88031009e01e4093836d052e05546a981291ad235f467f80d302763fe46b88d7f030a096c6bd82811af20f4c7e94347818a0afa140c45902420a0433b425b9ad204a467f813b1ae206140938d7d01a63fe46bf829503a200c47e04155852e0db46b282950062013c03c8127008e096c0aa834706fe034c09d81a3023a047c7498da71d220b2422c81870e410d1e093836907ba069c63e8dc7025235041f883ef0c82351c1ea836f1a6d055602380791aca0db414b8347024e096c1a481a901a6055425d8097012a031428181b106060afc207895f06c301b40be41559c1a0a540e880311b6637140aa83d304ba36e435b8fcf0d620b2435d81208693049c1a480d3023a0b241b043499c1a031414a81d1006219340aa825d078a3ff433983490252350c1eb83d31a8e34dc152872d00a6103465583ad0e450d2614a81d10062013c68183491b890d1e14b8e0d008e01e46b2836d04b603141ee8347034a193425f81291a8213dc208455d8a521ab225fc1d1052a097435c86cb0d6e3ebc68180cb059a043c3668dc3061e110424684f7097d0d1e093834701a63fe425dce9104863b7a1b0c2951f110d1e706864d06c20d1a1f7c4f707ba411a1a3c1d1052a097435c86cb1a06032c16686cd1b860c3c24684f70c460fba12dc25b068e068c1bfcdc706c304a469282431a890d1e12d829503a2) (ReplayFast.packedGroup 6 0x1bc421c42cf8ae60d6a165c543053619e436c837100160cec19c8fcd059e0b2c30585d30e991f5e28685370a5e215a07fc4ed01fd1e0e28c853c8a8300e401a8c5b1dae314a097c5d90baa119a07fc09301021e0c208812f006a326401a812f194631ca006c28f00563fcc7ee9033001a19542a28541019a033c10385d301fe1d3430587928f071e043eb8ed70f051cd602687348f0704bc40a87829b17090c73747839d4a1f5c09787810126020401c9053082238c411e8dfd004e07341218e6f01520a3c7a787930086362c176865f0f063e7c1044f4f806e35240478081024e04a40e38dca9d4b1f5c0978ca30ad936563008ea48adb024c040856c99471e0476b456d88223b922b4c56d0baa15a240acf4f0c211f5e3eb8815028a328a40ac12f0126020440a4ca38f02328a3ebc781006e1f5c0938ca310ef34a40948daa8faf04bc04980810fae20562088e988faf1e0440a87d7194520563c0843f09011f5e0978039002a11c481b8e171b523a6c053835b07ea14b43eb8de687eb00546ca412f8f0200ec01c8035002a100409783f518de384c7448e8d087e122c1ad81270a5a14ec3d1c7d71bc51e46252816c87eb023c04083f50f17050c0e343f587ea1e2c0a5905f07fe0fe4097803b1da6205400a879106b603b43d147918126023c274803b007214dc1aa86310c6a20942b788768f170fd43c583ff0f02122482d879087eb1e2c3c083f5024e418c76b905aa0c7023c04081c6a0a3177c313476d873216321fac78b025e0fd420083ff0eda1e425a0c2cd05322d023b6c03b002a052c0a18ed31b7641443b6835aa0a300ec01c8e290a5a14ec6fa87d7804e3eac0e686610c9e079a3b6c03b007238a401b8d39088202440478c291d4a18143b683271d591e2e09780350076322c0a58781007604bc01a8c8b09160ffc3d180f10fad04be1ff8781111218443a786f1025e10e4412412f870200d4097843f18e904be1ff812f05e61f5a097c3ff07021e2c3c088890c221d5c34681b1025d3e660e690329daf052c6514c838122023c16483271905328e21f848a8fdb00e401a8c5b006e30d42ff863b0bf618fc65187ed190130a62fe8ea48edb00ac16682990eda2d023b7c035009601443b78c29077e31c23c0d0510c3241443c08f991dae11bc0478081024e071c0088d3d01ee0bd4830c03518f13b5e047878101263b5c32284e89a7b00ec01b83811a7a04a46df4f998f023b5c8288093011e191427484770f153d8e287852e90ef21dc41d8417088e3d8c7a540ff820603fc7cc47ed859a1fb276bc03b006a3b5c1c08ca4a0a31e04828905f807600d482ecc9f07023b4282dc03b006e0e0469c81291b751e2e3c583ff0f2141367d5865f040a19d281cc5f905d640e26d3c5f71d49328e01d80351946150c6454783811e00ec01b8d491d9a0b342a18ebb1cd63b9a3c0c7831b4e1e043228093011e00ec01b84e9209a139a82cc30905c941566868c4f0252363a752c03b006e10742334da78126023c2fb8ea48f071e0401c8e33006e353482b90550122023c0409059038e374c09482ef0f060b346d38ebea0b30be482a5057806a327a82ac78120a23a72829c0930102104477150518126023c01d80370c8a13a427385f7209b10942334ea58be613a26d6c1291b591e063c0861d024e024c0478081038e10443f44c83806e00d461b82cd190539fe71b8ed70a863bca3f3ce8b0a863a923c0c6190f020be43f348358f9a1c423f3c47708fa19148269053106a1f9c3f648358c8a414c826808f012611dc274809120a20c9c73f90550bde0d9c41a5055861621fa829c093012200ec01c85f5052b15ac14a856c906b023c04984e900722104417883509e21c4477f86270a8638da828c03b1d15413e3ae862a8f031e0482687830f1619143ca830b1eda1d763ae876aa09b00e401b85f905c51e0617a8780a09700e401b831505c9412601d8037006a348c63781291b4941060fe82c6a07300e401b82e28fd300dc01a8d2718e604a46d447e78fd21f9c81c87e4a07f00ec01c903d8a3215aa81dcd5719fd40e620b844709e21bec3885037812602042085033851e1ce2818c5d903bd409e0e6902585360822810cf3706f1407e1f483789b2f14842ca4d939b260e046cb501d8b5614842b245bd810e021432085bca0330efc6cdc33f0745054e80c8153000200246cd50198d323e947fe867104ae000c02e4d9b851a366a809c1890196043a017c02f03223f72806c42720170d342ed5009810201fc802c33f0045400e098811ea0030e441a44ff982fa03547c24ff58e1a1c1a7f7c037023e005c04d4fe98e9e3f9e38f852e9fcb107430285da9fbf14442974fdb884a12945a6846a9fa306646924fc7896a3f1c2e685cb0afe3e343134fc7896a21f47df4fc58e7a171a7e1c60508c13f061c983c298fb166c2888c7d0afd3efe25a84929f6b166428b857e9f6301b4143420f80b2015c1074fad8566170a7d4c6e70e7d3e5e029805703fa0a227c7c1f705053e2e02c805307853e261fd85c09f0f016402a84a89edf3bfc3144f5580b2015c19a801b06b53d0637b84329e67014c02b82869e5f17947f14f29883210d2781c05900aa3bea380c5f10e013bee20f84aa9dbb014c02b82888a97152c2ed4ecb80b2015421284d509593b260fb82888caf)) (q (ReplayFast.packedGroup 6 0xbc01c803700220e048308c5318621dbc1fa83630322110c62080af09de0b2c30c8647079a0b1c07b43cd8056049c23a8b41107e1f5c42042cb806a0d8c62080371862110c0c8801506ae0eb43b783d3006a00dc618803918a600ac30c848b10c6049c1658b4118f60c8c636863710c90cee017803b1d0e3a3419d8363828a141c30c848a867700d401d8c6f209215046d2402f81fe12bc6dc8039006e00d41e686670d5e0cec1b183d30fda319c64c8c3518b602c414784430ee608f40178c4f0caa073410382c9059a320440e808f01021e2c2a24363807600d4645433b8d5e0d8c01d8ed3067612bc01b8ecd1cca34e405583cb051e064411e8df5004e1e2442b8dbb09de1ddc3974789811e020401d802b0a16050c0e0817b19d2012c7de43638d5e12bc6dc8039006e0f4c16783811c623524737823d0322110c05488151bfa1dcc093803f039a40cc1b1861b0019199e1e680ff0126020401b802b0f9a1e2481b8667105e1eac68f8d4f015208f42848d0d081a341c01383ad0782061c0878cac8f5703fc1e687cd0f1240dc333882f095e36e43d58e73102a14240948dd48f5703fc33383cd0f12110c2578db9012602043d5482f895e36e40498081007200dc68a8e3508861eaa333c03b007238a401d80371a720f3401d86671cc91eae3d5840c8ccf1f3481b803b0cce04a42848dba8ccf0a3c3e680a901fe064481b8667201e0b2401d8ead103b02440478dde902b0f4c015819108861dcc000c0a9051e19d465c865f0002010a3c4c093010210443e6803b0f1203fa3e6c03518ea40dc1e680ff095e00ec01b803518ce322c61a83d30322110c3e68db9006a20ec3b9803918b600dc61a803b191600ac284861b0c8e311c41f8841056e0cbc3ebc2cb06451eae11e83c105161eaa1e6c0ff006a0f3463a86af0126020401d84110f133a2435784af1b7200dc01a8d29088614240a788770f111abe01d86af1d120e0474c43cd8fae0f323f6c2cf0f991f5e0498081006e090c208840d046a14241d687cd078237546a78e0319f2029c09480271f563fc402f4545895e36e401b8035188e326461a84ef088620ba1e6c2b304861f343eb82cf87023b9207fc2cf01fe0f342a247a38c0a39b21e6c03b079a1e8c74487d780763b4c1218e648f470e043d184fd1dca362c74c47a39d3a3bb41218e70879b024c0408039006e00ac05483cd07021e8c3eb8e9d1dc63534776823d0a1210347008dd3075a0f040138183021e33da3ebc6470122023c01b850109fa372c6a4872705920b341938eba8f4738cc27e8e30879b00ec744833b079a00ec6fa823d1da50f363d186490c8e00ec1e687d7051e1c9c197872f0efa1dfc7b98f011ed91e8e01d80371a710f361e687a300761f5e76885011b751e8e3238091011e00ec01b832f0f460c9c16487271a711e8e75584fd1d5d0f3632486470076417c1e683f70a02222c4448dbb065e0c8a2a2c0ff059e00ec01a854519161abc01a9057193232841e4823d189e00e401a8c5b039a328401b8c350122023c01586470c9214041218c4718ce060c057828f065e320419382c9040e3f3c33c877d0efe1dec2df83228ec31d847b946af806a31d22a2c2cf01fe13f482b410f851e07343a1805f06ca19bc7e7820881ff0b3c28180ff059e00e401b8035005615143d18c9b18ee329462e8c370792052c30f843f047a121c62884410c8e141c0e68c831892060c057824318d20a3c10386af1f9e3cec33c8005021d1e8e27c82ce8ba70c242b6c1630601151607f82cf007600d427c8c8c888b17fc82540ff859e03fc27c84448a8300541ad852d014e00ec01c83811d1a384c1fa87a2888b00ec2a085070a0611122a0c541007600dc00880a70ada3a2c69d843f0296060c07b82c50a8a37da2b6c5410702140c05380371a963ba421f818307ea37fc2a2c69f1f55150601d80370a0e140c27c8445025234ec1c08d4a888b37341c08dbc859f03fc3c08863059e216422285e10c161d3c378843f08722072167c4450ba603fc3c088630eee024c040803b007200dc01a802b002a0b3c2a28ed7087e150463b8c3109023c94245835b0882180462081270a6e104442f856f18e6100c2cb83c9168231b4191864110c915161678781006a3b5c63c42cf812602041c082cf1946104474d42cf802a10fc16744458ba603fc3c088630126023c01d8039102a11141c0854510b215b46ca882f0bc6182c3a787550e3e19643eb905309d217ec2b785970b82217a2a2c0390a8a40dc7184445888a1f3601a8ca0888b20542e980ff0f02218c049808f007200dc01a8c9f186a316c21e854510b2365441784e9088a1fb4305874f0e3e1f5c2ed45458f02218c1b385450a8620bc3058c290e9a1f34432481581fe1e04431881d06730ce430845d381fe1ddc047803b006e00d42e98815087e0cec7698c8b1d123b4469c823d015637d41218e65051e215c6dd905b03061c9c397900f05920f347568e6b1da9215e04780810f1520563c08093012200ec00a835b102a3a247688ed30ae6090c42f8e650b7e3b5431a85ba902b00541ad8777007600e401b803500563b5c2408f2518de41247098d230882369405581831d1a0fd46f18fab0cbe15cc340885f10b204341fb904c8ba71e0481b803b1d0e3b5c766433b807600e471443398e9e) (q (ReplayFast.packedGroup 6 0x1ccc3a886109a271d3c3084d0b8b0a33de6e38434998f15c428c8c829877054461d4cc18e62329639e85c099470ffc2e04c9d8bce16743134c9b952a20945464c7398e62eda645c31305c109ee128827b049d320e2fa856498e716745d74c6b8b3616946004c698b3616945d84b95896a12e45ca4c5d8bee403262cc59b0b4a2b4262ac4191f7d31460118c4d8852176a624cd570e9d31063638710987f1b1c1f74c379efe10e2331c663029d30c62888f08985f004c048827898533ae47a54b41812a071a447c4f508261842445c32702860b8a444c5991769220e1b3854690ff166c19d487b9ee6182c2f18aa890ef15cc29e48658b360c8a32ec5df0cba3f62431cf011df1217e3a88f7290b316747264857832a026a429c1f90a7921462cf8d1a854f07641538278909b035407c48478b323d9a420c2bd051520fe3868fb490772b442d28ade90730aac2dc41538522054a333c5e70ccd20be0188e5090570f7472b47a388e21e8a414c02900bd20962cd8fc68ea7009c3a948238546392a27dc19b09f5207e20d8d528d3f068434f4197832e400a40ec2af1afd206e0d38e6a86df066c1b74723813e1c8a40ac46f1b4d0df6153837c900f1f940394805874e0e94010834b192a09da3fec27301320e923f8c5cd09311fb60b184a88fd3058c18247e5810a021c139802107491f5e1f587cd8556026a3d5c3fd09e11e9e02888391dea212a32dcf4b0cb63bf2374c60b0ea21ba23cac1630edd1e4e7e1869c8f17167c30747898b8e3724308478787ca0aac2c485b68eff13543c7477d9d2a3a9c2be8e408ef717b42f185e918411de606280c10a151dde182827b1e890b3e65082cf1da51abe01286ae8eeb3e540864773816601c23b8c26505111dbe20f84a68e5f176c3b187278a4a008a19dc5df067519de19e86768db30c1419446b58aa2407a344c1d90d111abe04f8d6500851a7e1f184a109cd19fe29383970b1916d60e9821e8b6716cc04c85b48ce3099c14244e38c9e1aaa263c5e10a1e3fa430643f58a864092087c10f0cdd0d8e38984f48677197431342cb891a138a01cc2430071095e12b8ffd1cc50a760258051198d080e30880ff88323512049c42f0bb500fe38784f4807706442218108807308d429e40158306029c00a402f9b921702015c2cd0e4d0056094869f008500363aa8610800300bc00a8fb7059600bc0a5843f002203dc162801506b603fc257800d0a7a187c2438ed706760d8c323803f0002024c1fa803b007200aa049c037006a061c0c88c2e807300ec017843f0596052c00880f7058a00541ad80ff095e003429e861f1dae121c01f80010c8e140c1b1833b0ae600e40498091006a16ec1018543053a21fa101cc9d015e313201cc039006a31640578c3e8057090c323844109da004407b83d30126024401c80350056080c33f86b5098e15cc2dd82e7103a0a7433885430c4a3152338c03518d631341978c86853b21ec3cf881e8407191c00880f704060b9c40e42038486024c0488035053a15cc2dd403b81fe0cec1e9802f087e0044165814b01ea03dc162801506b612bc006853d0c3e3b5c24384410c8e090c01f8001040613b40498091007600dc01a802b109a206c42886110e9e1d543ab86f10dc21a3421b8387025a1054201819108d6131430086050d4a16ec40e829d0cf5080e2578091002638346af8279050a1e9a01fc647009e01443be877b0ee21dfc30885df1fc61d3c3ba87311abe346c3bc400186760e041658011005e10fc0a580f7058a00541ad80ff095e003429e861f1dae090c32385030a5a0f4c01c803700560004053818707ea00fc0948d131a3a342c14781cd0cf2043e35381e8800303fc19d83ad005e10fc00882cb029603dc162801506b612bc006853d0c3e3b5c2768363090e11042818243021e0e041e9803b007200dc6828d93198236840c883bf00020cdc6e0410f87020f4c01d8039006e00ac0258025013e017c33586710d42080c6828d931b4236340c8810e840700e401b802b030e06cc33a81291a260a3c68e400d829610fc2a2861d090d000614780a90056000433c8127007e1b6400683710012080c7e64385839a081a19dc03b059600bc07f84af006e0054008843f02960d5c07a833b0c3a191c243838502de1e3c7068d5f094611ac2ee8601100e1abc30888048d5f1d3c3aa86f10e161ff435785cd0a2e10dc41146af8a8e199c2d28882870b0b2c017843f029603fc257803b0c3a121c19d8647006e0fd41c2884d10a2214c40d85df0c1a1d3c3aa86f10e1610dc20a85cd08d6180442386678b3a151a1c2c2cb005e10fc30e833b0c8e0e144158339111d195632d86108a8b00ec01b85d90baa11aa1c2c02f0596005421f833b02961874283801101ee0d6c2a28889105210e437a86ef0dc23bfc1c283831a7a15cc173887b0a821fc22a2c02f0596005421f833b0296141c00880f706b6177c3068fe30eaa1d3441286e11dfe0e141c18d3d0ae60b9c40f87e50a8316741858e4c87eb1e1c3c9879508720f362ef8f7e8677187476b42cb805e024c04082cb0a061042165c02f087e00d401780ff007200dc015833b07a60b2c6398d271c2e06442218e9b07ea0d8c6f387e91b52009c05380430cbe1b54340810d0e560014005904d06e10b2e07f833b07a600541ab83ad006a) (ReplayFast.packedGroup 6 0x436c54646f390f6326c4e189c10de61c144e789c913760e2c62a46f38de63ca264dc6e914ea2a2c549838b193543ee6d082ab21f13c1620c8f04a1f309cc87bc02106ad43d68738f450a7943ce28c8c429d2f106474b503f8a3e14748644fe989aa383243dc9cd21de192c43d8fe921ce40fc73150f1a1ce14f41a88f4721913fa63258ea910f60d447f490ef207e398c4e6503f882a3e523eec573207e1f7429e50ef8dd226f27f4c5fd0bb2147c28c8fe9217e18e417f50ed884e3e52875c5e50bc22bf2874cf4308c115160af815b02c6015428f851d1e6e151486450e78a3e41fa855ce0d084a135c2ed860510220c127f4c15f00aa42cc8108fe9219121ee37490ab02c640cc43d90e58c720c0243dd0ab0dd240cc0b190a109d20e4425583050bae0f9c1f585d90d1215bc20a8301061212bc4e6887b0ec21d3456a8aa90df6111a819d0330fd943461f184e8a1571ba41a8864b1d52000486490d10bba18cc180815102f2270c87383c307da439421c86f70de21d5c389860b215613c2873c3891382318c54a8a971e022a22754c05300b201fc0468ea8a1cb2a2c7388a88a1c7145c2cc8546a1bb363485f50d99dca37542778eeca1a3007421790b2a17f4344864509f84b215a276dc01d01ed205602a801920fd1f760f890c88f8b177c2f285e116591eee0af8f448dd303c41aa86e908120d4c87183a90fba107423788150bee42cc86487c50fb61f543dd87c307fe0e2c76c47dd8dd219141aa86e90812438c270909f1db6434c1ff843f1dc51ba6078835306aa192c374841d0bfa03b485987c52196432422290d90fb91f163e387c521911ba61aa90e30c961ba407690c521b2437456c8a85156a2a9c5c290be8dd32aac54e8a7b157a2b0455f838b0bc60fec37483b0a1c7107c3ca816309560f8c85b50e195b612d455850df9f6a295a86ecaa515062acc56b838b07f23bd2738cfed096239c286dc38b07f2310286cc9cb136e179430587550eae196438789bb07fa171c19884f4a1af145c2cc8580a1ab17942f18a4e988313c46208496a1572ad42588aa6a13b15ac2b282190b713b6e86990ab1db617d47a1909c9db72a0c5598ad707163b6a869d0d3156e12c455450ab954a2a0c5598ad715be2b4425890aaa1a712e425a8a9a805f0fec017454589ce151284fcaab153a29ec55e8ac3157e0e2c84f50d1812209ca72bcf731cad433e38189c913763c144e0430380aa015c18150cd883a3e52865c07f0112071c73d50c98046431e0af907ea18b42540af90952172056c08f50c3944e3fb450e4db79b6e3aec2778ebea113422417f50c1838e05f2757cf43074e3abc23550bf87163bd285ec0b9082142ee2f185e5160942e618a85ff21020b9285bc355216b0cfc1d250b38a3e176a858c38b10493bd62588e711de91d762f4875d0c4d42be28b85a514c6393276dc3f91db542b6301821b0a3215cc2b350ab8716417a854cddb1ee5429e2ce85c0a14b15ac2b390a387d20962850c1a70601427628c85712139427e20d84bd10fa124a84eccc70ad60f9415785b89ecf106c7b3509b88ee42662ba8f26a12f054484ac3150601424e12a9091862a0bfa847c3670ccd423619f83a8a1171bf438250898d124052843c17502d9421608e846a9dab12d476a4bf586163f6258bcb1706162fd2841c0b71f75420634482fea0ff0c1418082a904e541f61fc84f0a0f712f45e55079867e0d6283bc51f03e214f283ac6010bb541ce18882fea0e314447f3506f8c061cba7c6cc3b1ef1222e2d2888b1f1a3932836c5f90bb541ae20d8a02a0d30c9c17f50679c423f7a82fc88b1f1a417a7a0cfdf1e821c92832c419082e2f1a831c2550609418618482fea0bf16942f386269ffb086c7fe505b816a3eea82bc5f70bb5414e12a83f09f9b3f34392504d8972189a2a3c3670a8e183a35ec6bd0e99151e3aa870b0a8d412e28785e11e1141262f08a569927324c29e50378dee3d2a819cfc70722058c3f4830105520efc139817d1bee004c7e850298c060b8a812c4a30bb5403e04a81c09bef01a46fb817ca017181408b8464a0070d2c805488b8a2e16942bf47fd8ffa201c344880502c638340be8099012e129c18085d701ee065c4454ffd8c060b7a3fec01d003e1ff27f4c03708d53f7605c80709f9b1bdc21c4fc7885a05a42534d3d9a7a2b6a7e1c34507c20e927dfc1f905093ef618982fe81bb0d2c06e8f3707551e4e3c984689f2b17f42ed4f7f81ce008a7b3c4bd09253d3e04b8326882713cc209860a9e0312c47a84ee980b20cfc8144ed589722f02768c7330dce3f7a75cc0d501e53abe04b811c9d5704542344ea58c12192a74ac01d003e09e404c83aa9b17025404b8d8a9d0f067c1924e718e0633fa736c01f01ed39ae3248ad89cc735143084e579ef62b52728c15102f9392e21380228f1714443c585849c8317ac18586289bff06d404d4d0b8a22342a6fbc1b901ed379e2e4860a9bbf056c0be4dcd869a0eaa6d0c3151b413706061817c9b4f18042304da18bfe190a6cac6f70e49364e2fd856e9b1b07740ea853c9b1709e401083aa99372a2c64d8a929aff17843c58fb490bf327442f87669acb17642ea84609a73146469c4d538b3a0c8a6a6c2e11a97067406c816c9a7b0c2c52c4d398ae61592693c3e50b71326e64d8a989a3b))))) (q (q (q (ReplayFast.packedGroup 6 0x2732783c3150bfe42248624705885e26f221bcf070a6510be0758f6f085e10dc38290c521763f8c50f4705885e1a3e3168a30886f281c217c0eb086e3dbc31690c5085e054434789e313b213dc4eb468f8d1e17945e3468f944e22e420c90c3143a1c142f8810509621bf4224442fa18a18b421785dd178e1a3c4f14bc78c1e1d3c3788f4b086a106450a468f917206c45e386f90d1e04ac0828a1c978f3d2c7948bc6886f03ac8628f6f0c5a28444ea8ef90eae1c3c21b8a049edf02440b1907f0d4b00841ad467b8e661d4477c8a108c5b18b4048867b14551a267b7873a8cf71a243168a2c898b19ec35284c48d131a2431689c29e0b420416f46898d1218b40788a0718c6287a651c5e9083612f46e2862a98d7007486348bb844e120c31048b798d6441460648b58dce1c52424c8490c5522ce0d884f28c5b024431689c50c5a0244322868901e2288450480eb147212d481d88b28c5b18b44e586450d1218b45228a25096a03ac07888b72076283a316c8b5139222ec65184b50c59328e45a8689138122d645d868901d603c465184b51fea3c1445a903b836240e6279871320671bc47944f05917603c43448ca3096a3c147fac62d1419328e5028f05144518b62cd862d19453c162cd8c669177191445d80eb139d22ee32289cf0c8a03c45098d571e0a22ea77dc2f90c4120d641a84f2978b12d425c8bc49db71d9439890631d9923c625a84b911e13b3628885809477169451d47e598b2166456a46898c8a058c7668edb02c6300c2eb841f085a0c143f2868901d61ff485084e91022021c178807305c6065c0be4ecd82c63b3476dc5f7084a399e733907e9d9b19140488ecd083e10ac1ad47fd82c61ff42544c0382c6325425590a121a11f960b183051e8a300c3f282c721420bac4084821939e20844df4ecd82c612ac64a8391214213a2737cfa90b8d39961ff903a98cf0ffc6ab8ca498c710647a04c0989b20e442544c039db641fa43dc3ef108f3fd42bf483f82c63bea3c0c1b111651ba61c58f2918c61bd40a8870d20a60c1221bc8af140606c425884f2885f41fc182801d004210bc734433987f60ec2048c3390dd226f404881631e8a0b1c83f8013086e44243c0861b0c9510de048816301d60c0483f802100260ce4374877f173e121476687810c6e15cc1bb84368fbb319c73283811cdd10de5068a0f1406211c50543398672270c04881631e8a0b1c766907f00261e0430d864b0122058c7a290e71d9a0b1c83f80130f02186c1808021102a0ce431c86330952129c3ee8389082a398c21b8c091816300c41f86f48b07178c87143398b0627242c1809102c63d1483f82c700263b3419c87810c3628fa403c08709d11f962548805100e1f9404b90c08b0702440b186e90b0621ec8198ecda21202422c1c09102c6441c048816306023d14163907f00260c2419c90e70f02186c21c86f50e1a160c85587ad948e208450e458382c60c04182825520fe008440a90e70c7218cc25487dd0712160c521859914791bce1fe86d68123024437487ad140d02463d680910c8a1bcc37486451422283c0758611115e1d5c0d8803f87fe00fa3d6c0912072205432287ad144e40fc7318415082e3b3281cc0910c8a40e41018a30a073024432286f30c8a080c5218f2901d61bc445c8f058e261ca60d8872889ef178c27b4ecd9f2a285274bd11509e1103e04b840e99ff105421a4c4187c60e9a5cfc2f50d6d2e5621385da93f3166c85440918122192a3c0d0f502be205481f853d06a23c3225dc4b50bbe12ec38287671f1a3a5a2a2c1511e0907d63988eff215d02462bb85451d520d4404889c30a8a3aa41a880910dd226f42a28ea906a202444e0841908661bbc36389cf096a3a5c3c0815121e1024686e82ff060a067c0af81f5058e324c1758013012107d60fa8b9f1e1915165ca89fb172a27e45ca89bb172a1ba4075854509c2120c50084b51dd92e5637483ad21f205445ca8a07143e318c1c58a2c972b0eb4374854521f2054467f8ecd07f22e54738838b1735151637490f90a8a0d5a5cfd03901212e566208e71172a2e7a766c6e9075a43e40a88ecd19fd151621385448123205401190bf012241a2766d119096a318c1c58a4099ff0eb43748cff21f2056c0af80eb07f234fc204854509c2120c08f8a151a923b8c1ab8443067a3b322a2c5f70a8a176a681cd031e9533fe4e189c119fe26f288cc3f91ed73dac79451178972327288ac70f0e89444e20d84b11eb544462cd8e40a21f0bbc310510d85e21882885c38b1f6920461828811060144260b191078dd243e2882c599180940ce81984af0f0215dc878cea921e1298e14f82fe8c5b1cf439d87311dfe189c31685c914c521ee37486f310f6058c87c51038b3617ac3135101864e0c0287fc3e3074943e61828301055243e287ec2550b0143be8538dc91ef5438610a856aa19f045c85c4eb585da3df2379c87b0dd21bcc87e8eb5150a2a5c55a90fb15b13ad643d86e90de643f487789c1137610648678f2907161bdc75a8a5899ff10641fc90cf1e520e2c37890e119fd43f65298ac1151a3cbc55550fb883243ea867c3f9219d43ee1fc838b219f10cc1d88c9b8dd61bd2379c87b0dd21bcc84a909102a243ec2578c9b1386270420c90cf0e2613c486dc3ff1395326e53a8a8b1526) (ReplayFast.packedGroup 6 0x21962f8841b071612f412b908b09250b0e2338c9708c1004e00989c910ca004c0488647139e0b0c4e5488382c612aa432c0130dfe2732431c1b702ea2042410c08501060c9a40ac33d06ed20168118250889317a4224401381e2004a12bc4bd04ad1bf63e2860a8dd3041469442a385460c9a081c8811d99004e0818013137a272463189c08207004c081816301a20c0418489cb139221944e740138206004c37480d10df91ff672f82c68587166c1918f7306121d3c16182fe8dfb1bf4522879f14491bf63fe86fd14811ff663183f114511bf66248f728dd328340688a0f14260fc62cd8865065642a212bc41b1eb1004e081816301a23d141808305058e0aa4009880505ce4402009c16306020c1415480910026133464a85d707e218443a786f104ad0fc650680d107e2284a265c59911050b662648e0c82070b6437f810285a71c7c6524103947e0344508810305a50b6606886fd0dfe284416c8a2713fe1ba451f42d9947e058c1828805102241fc0108a1101220b643fe84cb074a205425542d986023d1416382d91cce205620a8f40900b024404b84cd100a1fb237ec0d10dfe28fc5238815144e290c2cd8a1d0bd21bf240aca110122058c180830504aa0aa400984cd192a1fb420a83891a151d262f485eb161d1c9e188831300251bfe32480908dfb12f437e862702a23b6a37ec5e9097a106c6e286268977021c2754013902a02440b1907f1eba004c04d839109961fb225bc31902b60c02217c41920d51016203840501350346323809181a20244217425799fe399a081c163084a12da048c0d101222714078810304ae03440488f6f1442282425d8a388d330c2c651410381a202444e280f10205095e06882568d1f3104757467b8b360ffc7a9463f8c021cba316c5230e4d134e29290e088931bec77f841b097a112431580fd20b112de73386050f1503460688a2d096e218c2694437897a10da1f8c5df02c60c04182830904aa0fc2269c9e501a203c44e144b781a21a3a24ac5e9020a1ffc37f8448888b106421bc74f0e9a1c0c77f8f8d09290b0e12a87311d99034633d89c909a6281433d80d1058603b445481b1086e11144e785df096a104a21bc0ed115206c44db8ef90eae1c3c86d84f48587134c502867b13ca177c25a89bd0ec20c241808151096d03462698a050cf610dc78382c90a22123486989cf0bbe26fc31f841b19463f640a887650ece41fc3a486fd0396034422482c30d3235e221bc4d3140a19ec31684368c7f0c24180815109ed18b64df89b70962106c77c874d0df63d6c07688a8886f134c2468a050cf610dc4de43f18c1e1d3c3a687311dfe0fc47bc8389095e12a2269c67b0c5a18fc51184d2888b11144104a23883a18147338163138120867f28605102a42440ee87632191134e31f862d0cf627046358163084a3834180907f0956135c2698311002600841d28df71bdd18fe33d863f144619ec4e086230cf6058c1808309104226f23c5c1630f163832316cff50c4618b43254ff593ca19ec51189c10f2a058c7f4878a9447279433d863f8c7e2702502c67b1fe91eb618a85ff1e0918fe0b1863e8f17135c408463f8602107c3ca8c030c7e399a33dc0f10f5a27943c5867b0976288c431c5df20cd19ee2ef816306020c24307874f0e9a1bc477f84350cf63de23c5ca0d0f161eb44f288630bbe30c40f08bc690c7281425a89d510c61ffa3c5c7ad13ca040c50681631e8a0b1c18282550bbe1e2c85082e710211e2e0b184a907121e2a4f2c7ad0206273c4f28a41178e078416049e5948212fc4f25081a0e21d3a829c327207f0ac415685688f5b18b43d689cc9d6b181475a47ad8c5a1eb4518503b884e148c83a49db9f9a14ca3d6d03b0c5a040c4ed80eb148e22e40d887ad144e40e625a90388f5b18b40b18301060a3d1483f8309058e077416c85db084a1eb2797c427196d2f1e17382c693b740ec081862d13b6291c51389e3096a1ffc819876493b7058c18088110612428470687ac8cf712bc20a8c94885f02445154103885e040c0488a09138a024433d89dd1df21d3c37889db14333ca451049db9fd23d2c50c470582ae11aa33dc3150bfe1c12217c10304af02443168a3682072f1c33d8103085e3fa42fe8a2d143e106479789db062a095a797c67b020610bc7f48a1f1e5e2f1e0818a068cf7040c3474257a12a42440a8825504ae344a21bc9c11e5e26da081c42f020610dc7f48203144619ec86790b9116203f40d887a98c221d5c346812a8cf7080c33d400d8d9e003233dc9d9097f179483344b7897e38e2259c5e5091f312430544378c5a28fc7f482d398c6289a081c9bd207610bc2fe862d178e040a160c4370c21040e7f485fd02060c0417f815104aa283450289d501d622bc0d88ef90e9e1d5c39882570e1e0fc424784f284af1c0c39884951d9a074625785970c85040e7f48309140a28343d489d50a22179407588af03623be433d874d0eae1d64362870f0da213d42798333096602c416085d105a60b44081848f0b0a074412b42c18bca14443d481b11df219ec3a787570eb21d2438786d1058213d42798333096e12cc05882571d9a16fc5074257851a095a81dc62d14212f1e18a870585ce3c12217c42f0e0a40ec78390d5178e058c84a89b7185226fa6a2c4171a8940ee2178ff58c5a)) (q (ReplayFast.packedGroup 6 0x1ad27ebc0c51fad081e1668206a3e718ec2ed51f1860209e2893c55b0ac6176a2acc559224d3f5e1528fd6852339a413c4185830a0a4433a51ef8ec6008a004c009040d46be1f191aea16b0eec85a5017816216fc15c5013a02e11aa7ffd0131ffe35e22a5c54f0a9547b61858aea95db0c2c57651eb88ae11342ed50f9a1f227da7d2c5b504a52bc65788b74964f3be45934e438c0a11926cfc5611c85124e20d84928213062479d8fa50d4204246cf8158a3d3059c18051e7860a067c17f51e583c219c2574c30b15d144be273912f01351a4e0138692a3c707c435651e1883a41d28efc21b04a147761fe84f4a3b7014c02b8ec8908f39ec079400f9e06003c029801b002e006407a910901ed124e1c58847092544be046912e9b2f016402b8d96a3b31aa42c851d7a19603ca887c5f9221d475603f9022a3a7016402b8592a08f022402c9046a3a310fc1ad504780aa411a8d3c5fb0a42469a329cb4d0ca60f0a617c289051630bc80851cf80d60a24131802298fb0f0c1c48c7ca39b47248e5c26305fd472601181690601471e28d801f04ce1ac419a830507ca05a41d151c580ae016419a51c384ce19c48e0c289016e01c28dfc1f7050946f6158858e9fe30f947dc47239fe21c8a1b1cd5706c546ee2b78578a3730ffc55251b7877e01c2480c3c100e123c64788901120946d6290858ea36714848d8c5a90b1d33061598cc0a35f0d2c24e83aaa35b37dc01151ab85be0b8c0d180db1fca047a8d4c2630609469e2d48564a34b02a47d540758046039c03a51a39ef2008a737ce6f0a6946861cc87eca1430684850519f8bf616a42b34c45815202b40588c449daf187c76b519d883a466e302811708cd3d967a584171ec940968128304a3230fac8c851998d56193c0f14c4981aa31228cbc59d0bce3d4a89fc057055644fa6bbc181030e06146bb4d63809e01346b151678c02134c8b38022a32b0aac13c519387b60b5a225c5d1089504f62dc813d0b7537266e485c6821f00a408780a2a3230ac42dc518f98ea04a4694436580660d9433a518d803a03ca8c5c0cb021146262d6826b0b1d461e7348270a30b067c17e8076a307009400a5181891a05b26c0c0d31b0145fe0418097081942d61ec90b4a2fb008c1a981fea2f7013c0268cae931f007c1ac489f931e06c444f51799192231425c88d4835b02ec0d6406f80de09f40ef51778a3215c429e50e381b2438a8bac0bb038d265e0419022913306c444c48a7932e06c44535173867e43fa43bc51910ed45c634b8248a2df0e64255516d826a45ae0698120a2d3068c09151678a460dd42b543cd882e0f3421a51658bb2129c255834d21fd458e1fd8fa98b823ea429751618436457e30185210acd45763858768a2b7146c43b5159874212928a1c42908cd43a642c8fc910b5330628886cf0e1a450c298457f998215fa798cf3121d10b6e26a82da99371c6c64d8f4aa2af150c746515584da097c04845558aaa13928a9c5891071454628d858e8dbf1bc436f514f9c320b3473e514d8a421ac232bc5e90cae3f6227fc5d702c613fc64a514b840a15226d6cd2b1b5a31da8a4c3890b19451e2c483a4888b12d4222514583c2216a6e4cdc90c1931be629854318dd450e76681e104aa0a12051c0a31051065e0698196a2833d2407a513f81863f5a89ec391094944ee04a80970b71422e000908aa27300040115137823244d623390c508c944ce08c82e2a2630b8411182e4a25f015402c8089208e3e1a088c11105c544b600080df0045054e0518152a257147c0f891298426077a893c55f0bb544960d38324a24717546fd4f7f80023dfa890c0bf04a1447e07690caa23b147c0f9853c968302145a0511b82fa035407b4bd58046057c180408f80aa3e140478022972b18145ca477b8ef62f5288cca8d1e522aaa630c199102131566308c54a21305f40729108a22b13243c74c4d8c023132884c0550045441e0cc90ab038d441602a8057060944067c2817ca00b016480250f98616274287ad045095243c61ee84e8a13f058462449e593ca427a873c29f054a163a207c083081d438e0ce811ea1c3067406c811ca1bb1b1c64450db855209e2868c34b0745433e17182df2193068c08f4b0f8a362c3a25dc0830975431e86884aaa18b0f9c1bc50c387423462860ce9d0c4a3a8285dc42d02c242ec85fd0ff095542ee25284a7074a058479b50b982ba129a786c0e51e19036e17180db0bb542ae04280830649422e29e851d0a3e42260728022a0d7025c1bc4b0f961e163a82cc1b11feb0fe427a4f8d9d323a247bec38118e93de63028c4c888f106c25e84469edf12bc19d4f5d8c0a3df27adc06d07853d6663a86af19b93c1e1858ae69db706ec28548fd9cfa39641978daa91e323c447e84bd11e524064808eaf896223ea733c6070bb52bc61858af09bff046c6a14b9387f22e4a6fbc0d70bb51d262ef87489b8b021c04b81c69a17066c2744cff837237fa652c14502f9328e06a817c961f146c2c983e503f22c3a635c4b52231318e35c809b00ce3fe2624c42d094d2f562f08bd4961f14f414285731e3928b613387e9161e28b2620c3f915052c3e1338a4580da07e41444a418c7a176a516c2670a36164c2c783e51b35288e2cd8f528207040c3904a21a1520cac1914a0586160c8a4f2c6010acd) (ReplayFast.packedGroup 6 0x40456c81a51cc62a4a260c597215906960d28515119d0d8e7e186be834b040456c8063157a06c401fc611007e1d5a080c64502022b3c56b8063157a0ffc56d81a50bce16747a985c1098212e4551410195ae1914536894300c62af456d871715260ffc3e88ab102c60d8c8b28d031546383421284af020241b434d436380c62af41ff8943139201b43a2817d158e06ac1b147d180c6272455e84b51cca1d14563471780c62af41ff8adb0fa2018c55e81a509e21c5c38886591dfe171c1958fd9213211bc55147d194da250c0318abd095e12d43ca8ab08e8b191456d8ad700c62af41ff8e49159e16cc2ce85e70fa21d1455184b9020215dc77947d18c3a186c778474595ae191456d859d09821714159857703f23bc4775825308ee3c4a260cadb00c62af439d87451dfe1c3c72684f51a7a06c426088ce8f9f12e482741a585de06923d4c1050f511a6e2f58a588c3f3f8477e45a383aa46522d0c5eb08b712d482741af9aae344a0d2cadb00c62af40d284af097212d47078aa2834b2b6c52c87ff0ece1dac3a8870f0d36233c17c8ef915b1040656b845b00c62af43e881011ea22b62080c063157a0ffc46784410202069427483dd1b8a06c40d741a580c62af41ff808303363c8c0d281af9b9e187c6d441a580c606c455e410180c62af41ff88cf088213842468adb0f9e1f4c3ea84e9010605fc0cd81a5034244ec7918dcb1a92360c77381af020205642d085a31f351f560318abd07fe0fac1f383dd1d9e2b3c2ba8ee48fa32b5c031845b157a3d4456c87d10ed640dc28a8a928fa32b5c56d8063157a445c7ec8acf061234f41788ffc89830c2469b445b95461304563845b15b22b5c0318f511579116e2fb845b08ee1ce62bb8efa88b72b5c56d845b159e32743b5870f119e1a6e03188b31579116e2fb85190d36116c2ed469b8a3215c481e8c83055e083228ac0ed1285130e10e81de89832b5c2608acf1546018c55e83ff1ea22b64261846f09e22a4c6ab8712898715d40318abd15b6443c69e904e89832b6c64e83f78a1e3f9c3b2433b98363d2a031c0631cd50ade2ff9095062a3532031c0630c8e2b6a15acddb0c1908361f585b880c729b456b8063095e0cec2ce8acf1ee61d3c38187610612188c3e887d51a7a250c180815102c608345588e3915250836301821b202a0b9418082ff01b2356c8714063841a0cac3248ad915ae08344e4864715b6018c54082b51c922b1c2ef8f7306461d3c2df871f0dc6494215acad71aa62b3a106c0631502192456c921d15ad018e3238adb0c922b642ef8ad70fa60fdc92a8ac71ee643bc3c4874f0eaa1d3415982b5056e1c7c32c86c50b8216841068063061a3d3439c8f990a2a3c22186c5cf0a5d018e1068acf14b2086c031420d8c922b643238adb061a13043b084c31545018e4e483ad0f9e1f4c7f9820d0cda1a6c4a1806300da0a2c11e8cca8983192456c864715b60c343b08a6d1286130416c8ab09c1f2ac4510ca6d1c1a250a34dce170807140c70c43f787da49545638ad708060fdc3248ad90c8e2b6c2ef84ed0f9e1f4c7b9874d0eb23bfc36884c71442168c2df8e0f0c560ccc0d581871bca142c34d81b3024e4922707cacf15b61f4c184830d1a7a0c2c3128ffd041a086c71b82431c1d288656b864915b2191c5108adaa4ab192456c864715b62b5c4e48e49159e16745105253a4220d62928c52f077238bc28a902d0052315e62b866ea16b16742f386889b2b42d435f4c1b9b2a14ba3a0c2af04a11b56156806105fd0f4e1e98c1d0b4a308a1e9c59b0b3a306a102cc21184e1664612403b87be1042005c09f004a010c32f86810daa012c016819107a600ec2218741001604341028370a3330734014919889af135c85c524f8b520db2926c5210a4a09e2169c59b05a63f7a925c5930b1a0aac2dd46898d1217027d4c59d1f51492621f92349fa7013c7e94db9883e3c0c23684c9222a05bc06a8db9067e42d4231850b0d3a1e4c8378b4c9ab7181420e8fe51cd2356a923c51920e9491606081c6a487119c06982c2a2bb167442c915d0a91490613781dea47f058c83f523d9b22343c0948c52855b0ab410f523b833e0c9a175c2eb058d48e626a84251a1148de22a90e2a32304a461646418c82464291ace6d06b548ce0ab8258a463007407a500f810a403a917c01d0042324c1ad522d81ca18b2915d1031f933f247ef4ecd8b363b32914c0bb1fa1489e1098f5c9c97035c7255225899e142c1ed8468a44703540b65221816a01c290fc15706ed20d625a883497030ffc1fc8b80a37346e454e50198b260a241f29018a43b0fec3c444cd899a42e290dc02104e209dc155867ea433099c1444c8b87fa17021a6c34d0751044e0898c8a85d30ba469b52178a460dd42b2521585d23d72909c1f7178d484600f80f2a41f12c45ee4be397c62f145f9520d8bae0b82905c5210a3615e243ec5271729125e1c5887d092d3ea62878fa8a4130314791518fa31e36aa903c5990b8110de20d8436a40b0e842c65203834e13a2900c2670b2547fe1a791fd804614a413791fb8732164a040c081018640141e15087832a03548434e4983f221da0c9c3cb032619d2470c2b11c91235e46b830b11c137960578de4a3f316cc2dd83e50b2547de1df80729f23041c7c88faaa3eb0eec20646b5867a))) (q (q (ReplayFast.packedGroup 6 0x48b2837c00120dd3ece0008fb2a3df00048f74fd780023f5a470c00111c1473600091cca39300048e446cd80021b32897c001225d473e00091ce98a300046284075800201d28bec00122f9459e0009166a27f000489f4bd580022f5267fc00119fd40160009004a21300048844f0d80023c32202c0010809318e0008c629cbf000472f4c938002324a774c0011dd11cbe000872e9fa300047e8501180024042692c0011a4937be0008dee9047000441146b980021ae27abc0011ead406e000901a8137000404d44238002108a8fec163212947d629390eca3db0bcc3d751e58aba1ac230fc4b10c3d46f68f3922280ef01dc25451bb84aa0acc7d851ad80da0a22660c6591982170a8d1c649090546761a7919ca34300048ff519f85e60b1a1b5c36b05fa45ba1b5c39923f61644290836aa2b334248d085d922b1461600081630e7232528acc39923f646142544023800242ec8ac8022a33b00041ac916f02d247f28c5c5db0abb00042ae518981c21ff28c3c5a922991ff600087fca2f700040f78e5f0a4e43ba8abc067206d454e13183410002035c011514f80021fa464a826321753e460548f90a11300048445117800240dc133859123ce3f5a017c02f0c15434e069811e8997145c26541fd83fa0a2a868ce891c32150c7504fe189723a7219dc50f06753ebe24683a29a6717842cc82b496df01b41454b3da29e34a242bc76d0bb234223d9c58f01211df688b8d328e7342ec13783048e2f081476346d9844e46ea2b1c58d0b260aac8c3456187f20ffc59e455b80fa3462115c4770bee1ce20e9c51f03a614f2008c01f00223d5c5e3421d80aa215a0edd0d31fc22aaa01ac22f067a08cc1128035043a156c1158061102a43141bc8b4d1f46023404c8097043e00740ed922f0e2e165420e8f950db20c047518e811d4e1df43128b6e8457156c115833d0466089401a900b0ac2023410a8ad68ac30cf480585630ac2096420e80e31f06008c802805700a6365c141877d0f65156e19e902300fe021c79f83790ab608547d7500b8f060d6a10ec21d2046084c19e821b2042205421490c50292402a10ec33d006a01fc043837904b208742ad8b949b3b02c46ce4cb380960144659449d893a0f8c8684d9d815e36728a3c089220a0c92097c12f17291d262f18748814b02940578cc2972b2e548d151179d7e110c75650ef8bb642ee216842b0045426e28d907d9bb6492a3cdc43d1e591e5e3cd907d122a24cc35885a90f2d41f6499891504ce1e6c358907d213647e283ec5ad0f2d409690083e50d611e6e2908797928a250448a893304ce1e6c3cb90250a360bfc8f3893f20fa251c85d85970b3a16444a48317209607843389219016e026c1c991c2a177251c48a89330bc20ad482582b323c941f681289412176167483e50bb9266245413382ff0612146c49f89412176170c159867103c243a483e50bb86121cec77f8e4d20fb19144a450259266245490086b107ca165c4a08267128a1e6c3cb907d127e40942e1873d0e3e216c0f086712432439c05b91e7013540964998915056619c40f0904b204a251a84dc933122a45342d489490b2e148413382ff204a0c241918946a0fb245449981f90ce2486405b91b6a04b4094358826705fe479c3af5025a402099c83685f91f7a40941bd8d2ea0f713e4043808308a618c4274504f8c8e1222826c52904ca163a81bc267050d301e45b8c06a02f0f948a34775831e0b343ba82068faf015c3eb500d96360d9c5824fe78106025c2084fe1958612f454e4fd9a0f62ff22cfcf7b0b3e435a6f3cde71e553ebe01a91ac9f4b10942324fa18af23a7a7cdcea722ae38727a8c2a923793d360cc81c49e4701f42b74f17883e10b407a4f1190220c821fac0c508210f4e7508de91d323a241fa8e18840b0f4c1024ef384ce4542775cfcd0a5d1b7e7a586df07053b9e132852922513b3e13281de8c57179c25a862a9cd7008c2948fe49bff0de46ff4e379e221632707c3e5074538367248ad49a6f0c9469b4de7a18a04ba6edc5ad06d91316026849107a213126adc1ed004535363028fa11a8134f620e8f1699970c2c5244297884a0a5a60dc51b162315dc429495f8362257a14bc2970949145628a89908f1f07e43564297884a1e3c14b846295b7018410f82af22a12b668f68b648e9317942ef8b108be31d242f88b3495af038c01142078532081a567c5e9209920a605088288317007485d41538316054a01dc0c500752b1e01a9228957b0be484d4ab18c02485a551c14920452a060628c8e944314848cf41ad8a4a462209cc139035911c6238919c92030f948a9477b8c121dea467c17b24410676025917a82e706740b9488f8172240243ec60520191f562f1854684af17a412b478b9fd21e2a3bdc5df0ef5037625180dc8fa301f433b83c28f9b16342c983e90f991e467d282508e2f107407687908dbb06248c546698dba19a4021425b828e3c4a004cfaf1f9e002412d4037806e015c0ea80d300460aa40d186730cfa21f408f43f5839a0fd47e786c105361c5c80b8e588e8b0cfc1df83588e2f0e0463a82451d3d0f661ec91f48e2b175c171469b81ce18b228ac1b11141069683e87130e2a1c7c3a88de70a5d018e0318ad682030cc444740638202018c0d28a930a2a105c20c8aa31562192c26a8a208a2b) (ReplayFast.packedGroup 6 0x25c644b83cd242603c4308874f0de21c7c4b88f4b1fbe2b9e5d38aff13d223b24b8c89701e218443a7897113bb420430849719aae2e6a44bc6110e9e1bc49098e49079a277496b86f112e23d2c4b9894d112e27a60d887a892e3355c4b849dda20a07dc96c80e90c5a176c2fd86110e9a3bfc9098e49079a27744f4898d12a2260c5fa89a093d344140fb80e90c5a4b642ed85dd20cd27764aa8985135e2fd44c843cd879a27744efc91913be180c10d82e705be0b8c07290c893bf24642e780f10c161d3c4f38d4713d1277643283cd16ca2834573801313be2f444ee92e70c8e28e25bbc91f122e30a448e4b6581e22b9e1e689291256219448b92e70c8e24ba506c5732579277e4ef8a1b18522832432c60304360b9c16f82e30626434a2e7c5e30bca2b9a1e6c647079a484c72485cf10c9262e4c5848f1689262e247896b96924b9c57248658e92182c3a68eff10ca419c3808bd090cb1d24305874f0de22d0c6ab8f4b179d173e07885ce8e032b643908b648b9f484c3a4860b0e9e1c7c1e68e490b9e39247ef89608b9f1d24305874d0d8a1d3c38f85ce879b191c0fb82c724261c04724860912d60f345b7824304524c0a1e6d10524d21d24306874f0de2262c5d1886517920f345e0486596ee23a45d68b9715f621945d04ba38e92419a4c5cbe5091e2eec5cd8437174525fe833899b091e25e24b5d2130e9218343a68eff0e9e1bc4882898b01ea312406a896b06020c243908bc912fd262e5e88d5712f51c060fb91051c9203a496c862d17ce176c93d92890bba03c4909834f0e0125ae3a686fb13151c06306874f0e3e1c044d58fdf13391c06306874d0d8a1d5432c874f0e3e173c833896b1f12166c4d045cf9336255445089af130a14bc18585cf0e014c0e2438e031c6a073462b484180d62102931c42509aa0b6c931877e9e57122c7955301a20a192c07a9275003e0354069881109a247447954c4981ea007c06a8c4924ce47325f2cc17179e10dc5f2498b935e22844aa898504ae262a7ecd2751fb218fa834d1e720d14bf614592fd05114bfe8d68b6f25fb0aec13c4c57875a01b467c802918ae0192944c5fb2511498631a863724c14bee2ed8763087a0d5a97ccb4906162b92944c62d25114bde88292f581d2496a876c52321d9451e0459146a5e73a4c212863ea5e3180c173821b05c604647978e5ea5df4a1c7e3862ca56f441495b52eda2da353a225c10508961c0296dc319062f0c5c6f7526fa4de0b1a1c7c38f2139421612a81de942728349738a1297cf085496d4bab957e234455281b109e6187c25787951565086610c820da2760834842490992122eac9758f290f162f9a975c1b109e604ac2578105229e2e5c5e0cf2917814ba604889eca5cf166c50252e58bf643ba60cc06322222b52608cc1518223064971c5a514094b86442864d10d944560b09114a5bf20ec03152dd8c5a4a1a8c4c2f323114b6e13181dea5b33f642114bd19756196c5e852d792ea3d2c4c152d581a6053a818c5d70bb242727ecc26320611d7e1ef85b8833f067c3af4bc99e523d2c5e44ed59daa3f627e9c30105fe056c8aa809a895b15f47e9416782ce12b2969c16709552da6850881095db2bb45b450498bca4122962c5e125894b4607386cc9eaf3d5c16352cf89ae109484f9084a59b26e400989c4a59703ac7259242a593069c0d18468a58f02444dc465d922e248c48f830b0cb948ee16392c724763d12963c2c70ce60bfa962c5e30bca2c22961c69704994b061ac837524854afe04889f2a57b07ec3c152bb895e0fb476d52b99e522aca95bc2f3058e07bc070862d24e94ad63168566a5670d4c7bf52b18a724942957d0e322614ab604382bea557454419a85af07454aa66fb80f4a54f146481e833d21490b5612982d504993f6e26a8fdaa54b10a489b52a3a1761292950c1f122714a7e06b80f6a53b07ec5e351378c0a44da94dc28b12294a66038828699270d446494de78a3a379a94bc087012e07127afcf5f1bed4a567af8f78a52703ac48c52918122149c5ca528f81e22462256d0bb09594a3620e846a9fb33f645f044d7884a135a945d0d305c54a2621185da900f020c4035287883e176a942cd470ec94a0e188831301354a061a78ad6a4ff13a40d084aaa4fb148c1ac417181aa05c293dc0e9227149662ff831524b20ada93cc0d305c549de06d90cea4eb392c83a52739cbe49c6213863e91031d3477f874f0e623b344408720a4df3d14936c0d501e949ae697815f23c949a60b1856d229e499e0d38810a4cb13247d2526389164384231c46908c60dd45a64657820a195a930c1a90135497e2d585ad013549761af835b067e0f0a00ac027002940762d5901d07c20db2791cf2306d9496e20e863ea4b345ec7824079810a01e292bc2bb057a026a92ac085055e408c12652518876176a790c0851e4107060438097038148be26e809aa45b15742ca483fa0f220fa914c76306b1487683c86bea0630854818506ba0d619f2321c5b70c851d061278d1104951ce615287408003000439c47d780021f5a10ec001043904be000812ea1df000487750bb800242ea5cac001172939ae0008e6a9ee300047b84d5b8002356a56bc00115ad1f3600087cc8d37000434d5217800248ba725c0011c9518b6000862c8c7f000431f51ff8002)) (q (ReplayFast.packedGroup 6 0x2e6c5d78ae7176e191c474c5411775160e0318123805e048c47483cd258a182c3a786f111d625d42c148eb91d20f34962860b0e9e1cc43788123005e160c7a58b0d11d62c22477c24316dd23ae699896b21ad23a6091802f0c12121c17d8e9f11d215cc47589d714b618443aa870b0996295a475c609090e3a7c2b992c50a5a18443aa870b03f223ac5868283161123ae30484871bd23a7c4bc8245045a31d470c8027039a079c3518f9f04160e1428b85a70fa9160e57c8afd0b062c02474c6110e9e1c7c0178123149a3f7c6a38b068247048c2f28c368d833e5c84545479c062dbc62b82290573073471a41238bca00bc304848711d20f3447788eb020a2624976823d048e090c1188123141e151c5054123a37e095415c812102462d648b4801d012a47c215ccd0d1a3e345461a81cd051e1d4c05486a30d4e3e7c36082090b3e0ae2474c02f11d226f22a3c5170b32151c50148e9805e182417d84871d3e3be43aa870b0bca23a42b981f9152a0a0c54848e9805e182417d8ef90e9e1c7c7ef8609090e23a44c48b9692eb3d2c4eb42a18542087a477cb9d1732167c699896b140523ae47588ef0b3e34cc457896b84aa0acc8df479b812227c2096c5170b4e452a017c02f12d625d409692c50c161d54385879b149e132c52d497f8e3e3f7c52a496b805e1e6c0968a56805f1e6c4c9897f005e04b4962860b0eaa1c2c4b5479b81e21e6a4c9c02f0f3603c44e44989a2d61ba2017c97f0c1204b4962860b0f3625d407882fb13122a944c1802e9313145c3ab870f0eaa1c2c26587d514de4b7c3238baa805f00bc55249838b3e46ec699402f8c161d543858599050600bc0f081f91c5e2df24bfc12d0c124b1430587550cb21d343cd80f105f63bfc5688c1912fe29fc1fd85c70202191c55d497f86aa413c7d04979850a0a2c030917092eb1e6c4b8c0f100c525ae4df84cb13951e6e4b5879b025a4b143058755124e24ac38584cb123d25ae3cd892892bf06c44c9479b8c121e6c17d895f025a4b144a1894503f2182c3aa870b12820a0e28b859f0b3234cc12a854905660a0c10091708f37257c0fc812d258a182c3048f9712c61e6c0e1848906aa10244b5851506a649ec1638243237e0954131874f0e62227c86b88a303622d6a4b5cdcb1b56091c6238381102a36ea3cdc9630c8e181c29b92870f36176a4b1cf9706a6447493d495f825a18242bc92c50c161d54385874f0e3e257c4b58963038612246ea8fdf0a2925ae5928b211646132c5834963a58a182c3aa870b0e9e1c7c7ef8b29165e191c585850f211e2cc24afc12d0c1215e4962860b0e9e1c7c4af81c30912375428a8fdf0cb9257e096895f13364b1430587550e16260c4ce84cb1331257e09692c50c161d3c38f8fdf258a182c3a68eff12bb26ac4d185410c8e26ba4a8d2c71229252e28c8de691eb441493548df9f0e461244ecf87229d226e2368d3c8be3178c2f84695813e1a5244bc019242d219621e929e8f370d043cd418b803e062a3c4c04d1965061680c858e810301a4040410980fe473a065c0cb021102b605681848e03061c6f246f79e064682181c303239101d602980748bdb0c0c8e644cb8bda132a2e7cf0d058d112e3948ab88827191c2e7412d856e435430482fb025a15cc74f848906aa392437b8413139600bc2cd8647139d04b637b82b721aa18443ab868d0e9a1bec36289dd159229544658a9f020a1ea4196812d0662112c1c087888827191c20946f7856e018a289c5130a5d197644e81b11319187e4a292e71291173e5668a5525ce2b22209ca8314964b9c54342c19406275437488ae856f0b04209929308260b041799105256e03bc8c482c701d61adc010852303c224a4492853318621c942e585dd0bc6177c2f286f721de24bc21a82b715f1104e8f682c18826173c4f8861f03c207ec16089ec8c3f104c2e7891901e2279c5e389d10bca182c3a78d5710ee27b22e7c413079a441497a85cf0026187c7a2815f24e5187e882860123fe18442ed92750e9e10543788435141215cc90b45cf88260f3488292f5246249b483f44138b9e104c72486110eae1c3c30f8b5711be06c427a8e4907fe2d8230fc4130c221d3c38f895d01e2104c4b18e4912c2484c25f894a8b9f0f3420985cf24263924308874f0e9a3bfc30f8b5f15d62d842f286470e01187e9098d5716862d14323896a8b9f107407491db0c7d104e1e685cf08261824308874f0eae1a3438786f10b9e4bdc72486010c3e26344ba889d086a105444b85da8c3f1bc438f92f70b9e48c49098e490c02187c7948435082a176c43288970cba226a44bc8b3036212bc09580fd1e55219697b85cf2462484c72489890cbb498c980461f9fbe25e22e7c1f7220a47fc0728fd8882718443a786f1079a392490992f70b9e104c4cd8951133a4b9c32389a08b9f172c2f284351299104e1e68e4925ee25fa1e6c5cf13be173c1e6886501222ddc1e685cf0122219488289171246224448f85e503621974209861f125e12bc49085fb25dd173e1e68e492426225c47a85cf0c161d3c378895f167e3d2c5a5495f8b9e182c3a7871f12bb3f7c6ab8b4291eb03c444ac94b12ba22544af87a8912f484c44b80f10c221d5c387868d0e9e1bc472483cd12e223d47a588e9174a27a457d48f5a20a23d45e592eb160d) (q (ReplayFast.packedGroup 6 0x187c2f288ed0c1a1d3c3788f4b153a29dc4848aa491db2a3453a89091529187e01788ed01da191c30f490987fa04022b0ca6f14ce158408044bf897e242454f8c29151d242625f802f01da24fa483c0ed220a22ac56b48ed805e179407688e9928a24f446dc3ff020304046e448b381de00ba455c263114346f41824881a54221da3cdc0eb12a11bf6075802e8de7107c85f876e8b9703b401745478b363e22247c51923c10a0e1ff8a8c841706c45034041a00a3d6a017c041005e2554020802f0c221d3c378820b01e210e457f420b80822964017c041041600bc48b420b8082082c15b81f7005e254c4ab8f7b0b32167c3aa82550cb23eb4142402f808200bc10582b70506123c32386fd0e9e1bc44e880f105b212ce4ea8f2913b1123e017820b05060adc02086470dfa1d3c3788731091e07dc36080f1058e090c142825508722c0486b8afc891f191c37e87c501e2123c4c58aea891f1d3c37880f105b2123c7948b151626220458c448f96022bec4408b028507010414184b30082082c15b802f0c1226142478aeb035e2b92247c609130a1e2c308874f0de2151c79484351626172c2474547a1d6419c57d44b381e2082a141c09113a1082e02089b70c120bec02086110eaa1c2c10584b303f2392432389790566296c3e2828313f22cb2105c0410c221d3c30482fb0a8e25fc29681f91c9225e424582b31d3e37a4122822d18ea386401381cd03ce1a8c7cf820b1a66296a2a3c0410c221d5c38787550cb2182417d84b303f239244bc83550566151c69985c716360fe4579454791b62bd482c8b1c89670104096c61112fe1d3a020c4b300821794305874d1dfe04b415b895d1356179430587570e1e22843948990896701042f2860b0e9a3bfc3a786f1005e12cc37982b701e21e6c3238547115627c416c8f2917e215045f548ab8bca182c3a786f111d11bce45584b380821794305874d1dfe1d3c378802f0c1222cc09682b7096625d421c8546896704b415b88b300821794305874d1dfe1d3c25986470a8e355c37948e996d60b647948bee8de730546078541182d151e5db88e9175d12ce30484b303ee2dbc16382430916151a259c5e50c161d5c38788ed0966241c60a8bf90de62e22476c8ed176e2de43798ba6916703c409648ab808227221e6cf5f01e904b603180418bca010445587d911561794305874d1dfe1d5432c874f0e620f3409682b700820d5445948eb87fe27ea459c92b124e246c43792070c8e0ff449148ab8bca182c1e6812d0e9e22ac8ed8731056e010448488eb10a630dc366897b12b622cc4bb48eb856e410412191bf04aa191c47592e721ae26a2484c5e50c161d5432c874f0de210e44bd897712d625ca459c0d520c6167a455c3cd025a476c01785e50c161d3477f80410c1210741aa896306a603a429b927b0ffa10fc7ca824303fa46fc3259221111e098c28584af0ffe25a23eccc371239104e882927a825b010448a85e50c161d543858041079a18240fc8e4905f62504141894480830f342f2802f0c161d3c3ab86f10e1e010415b812d115603c415b84130fb20b6445992e714263ca451448b3941e3ca451248ab805e0f3402082b7025a179430587570e1e191c3ecd2bf012222ac39489ea825b1794305874f0e621bc4371860912ea07ec360812d25ce410412181fd16de46fc02d825521ae2e3c3acc3fb077104b607884390eb10106020812d08611d665de92e3176110c64e592e7139d04b648480418c120bec2f2860b0e9a3bfc3aa870b079a00bc0fc8e49008217940968193a5be390456f412d85063062020c60905f607e472489790566179430587590da21d5c38787550cb21c2c29686470862122c74f8de9048a08b463a8e19004e07340f386a31f3e17940208283204e170a020c02d0fb2234455f8ad1008206c4459812d0666064c27a44318c8e432c2fe8430930b192c4bac1fb0d8203c42fe8647091625d412182c692eb476c07881fb16de43dc1ab833d259525ae1ff92069213191c4a84431883a42cc95943cd879a24241e6896b005e12fc96682b708621794305874f0de227b47f48a18921312fc492486f9232249c857892e886328cc9718a38882727bc97189f6879b00bc77c87550cb212fc20982b7079a30449738c13134216646bf8983071225d4645838b17fa05bc5f443cd88260adc25f896b086218242bc83cd0c8e122c0e1865d1ba90f363238413056e18242bc81f7097e25ac218848b1f42151c204886f079a3b92437cef90eae1c3c346874f0e621bc4218886f05660cc48ed91bf121209548ee90d717ed21be77c87570e1e1a343a786f1086217944c2886f121126166e48d3307fa2fda484cbfb12122d824bacb8d25c62e1a4b5c41312d60adc0178ef90e9e1d343988eff097e2ea459f90af175a17f4205496b88260adc2f2860b0e9e1d543a687310cb23bfc25f80f112c226744cc90af240e26841ff8647131923ae4d992e31349112e25f893e8827179430587570e1e12fc20988cb08962b222c1c601083a11b496043cd97160ffc5c1412389be48ba017c3cd02462c2c017865b15fd0f3609183cd12d6286a1e6c583079a4b14091860b0e9a3bfc3a786f1005e23ac4b58bd3169e3ca45e18bd70a822f644c2889d0c7215b24b5c02f0246160c1e692c50c161d3477f8d4511d7) (ReplayFast.packedGroup 6 0x108c37b89190bb60c9c8118083100e008c0b64327803e108c48183a125a6008c40384e907d6026433f8327057e27a40e188fc9207007c09081c302da025404b8fe715e625ec48d85f50b761e4433f8617120525ee00f81210912463c1a789029237463c30b842e8def0b1c0f7927b0a4e007c21181fb12324bdc2ed85f70af225ec81180bf010605b437b8e9b12560fec48d497b858e07bc0fd891925ee108c93d85270bb617dc2bc86d5003e09444bd8af302da1bdc19e8a0695e7025404182be82db05b44084aeba1c23c3c1804ae7a4be15a2572c27112ed06460c88d6e9563474c5ca4a7f8a4e25cc79b85ba94b30e5c2c94a578e3e216a51dd0c7094d086672591670c02275c10c8ab08be317c44884349873e0d224c8c42f132128e65f68f29176510be63c8daf025234b2160d2c505823e0420b842f142928ce0ab8466945315e49388f56944b122c7d04a1b8d3a404a509c2051d4d26be8628379135e1192503c9e9059d27de34e8f2508d123964728cf493d70f047f39100929f253c1ad445181ca1b342ed436388a20d8a161cf430586007c798468f8d1e007c1d449e9887e45024efc53d0f0614722a6c54d23d5276619e8f3e93af148493a49d5a3d615aa4e8cd9b2495252e29091e08a3b17642ea851d129641ac92149af812e19f24d5c3410a9619fa4d4c0f106bd269665691911985268e04889a184de0bfa4cec09904ea077a104d02704120a3c73a499b8a4a15a40ef82ab0ebd1086210927a933338ec2c9499380b20cfc93d490389c2238c4788ee291cb0e0467448e391ca240c1fd88e292f325e462948e587f20ffc472499191e23a8a4c6c059072e46224c5c94d06b526268028334930b0e7404d4983881a0f7c7d9808d245925fe206917f0e5a0f7c2b4497b881200ec33f49799c260e0470b4977a3f2163a4bac2ab04e125ce2c7859100b215724b4cdd5194204a46a7495d989e37f41c08df492ab027c0538cbc92a7316c71483811c61253e19e82ce929b007c07a4929a20a43ba490c2050b663bc21fac3db07e92426301928a91f3154c0ab8f3724651af61ff86bc91d30f9c1eb48db844642922f8c8f9122617c4459c59b0d1116fe7788e730b7e3b92379cc791d360e0474646df8dbe1bca3cdcfcd1fbd1bf61fc8b908de72f3460684bd17c51b7e5e2920f17c51af674b85c68b970fec26b45618a1e3baa26bc3670dbd12fe3668fe489771af4306444b8976142a218c41f0de60cfc25542d996de46b414f829085070b6c3bf839502c244e2096cb6f1f623d6c0ea8057067e40145ea909f1d290406096810112aa00be01780eb02022964096c1010506245c459812c85071bf4096c101136e04044988283025a10c40178475024e3a4416c80df00da0d4489c911d03e62dbc12182451eb10b6609684310c8e3924080843105061f14306874f0e620b6452d8a4b14ae442c52842d982de0b641c490df14dd0a0e22582830202253432d894e88971bf4141810121aa18343a786f1149e3d2c526412d805e040409680eb23da245a096c101025910c6308874f0de20a0c080843108722532218c6fd020224c408086110e9e1bc41418609149229347a58f29149e254c5284283820200bc2e580ef1261064e2408e188203064c08082831251064e4598192850700bc075819380c60406017819312d60a0c01780eb0896191c0808430889700bc080879a83271794080819320ce24920c9c02f01d64b34080c101005e112c2b0819305071794306874d1dfe24244744193805e03ac080806d005e12fc22583550506135c80084251d261e2c1a888db08ea191c88a84c903263b6c30084071ee230ba46dc5e514de236c53342838bca18343a7874d1dfe1bc4141864712422a648888a9492434ae48888f29156d0a0e2f282830bca25741018ab285070a0c54a444b805e47b401784bf08961794833892101d629a2490c0ed0f1603ac5478203155915867cb8351231104062f2802f12d2158407780eb02022474306874f20662482080c4bf02021584017896901d611d40b784c9084a3f0c3238da7125e28ec502456192d2245401784bf020225a432384750bca273c4e585610c1925a601791ed0bca18343a68eff020225a4484c945222224224b4c4bf020225a432385e50c1a1d3477f897505b225cc2f2860d0e9a3bfc3a7873112ee39048888e4925bd25de56f8ab707163ed4706497594e644445374969805e47b4080864712d125ce5439111150525a62f2860d0e9a3bfc3a7871f1fbe25a48888ac892d31794306874f0e3e3f7c56649098c8e2522476c25505663efa2b0c74d1dfe1d5432c859b22064aec2e041019df21d3c2b0810112a21bc401780ef087224722b0c8b30202179449e893512122512080c02f01d623b477c874f0de212fc2f286090ac2254c7948aab1702040455948ed805e03b42f288ec92a73fa432548b3a3da00ba25fc02f097e22cc4a9896892d707ec8cf4969a3da1794306874f123a351c48f49578a324b92459c8b3097d254e01780eb097d187e04291f083271794306874d1dfe064c4c18c18897f187c25f85e50c1a1d3c378864712a64b9c5548f4b1531254e5528f4b152912fe25f88e98bca23a225fc9530c3e12fc2f2895112ae25764c1895c85072a34141810092bb392446d8aba92af2a9432d8a9492a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c8c7890a871f0dd40f28649001e154407887af01d6218c8828f5713b60e3c8b584871172463c8118f1308950e3e0078551220a3d5c0f282c701d61ebc1ba890d131a13ac33f838f10c615a4112916b09da16ac47044eb8aa20b1c35b800f01d644147ab80f103ca19241ba89db09d523861808179130516ae410905300e6377a275c5ab0e9245ac0f0848709d6208481188e0931b003c2a891051eae276c35b80eb01e207943248375061213ac3bcc67f06bd0e3e1c7836c89d7121c180815b0b56497c2758779131924361ba8749001e1544075916b058e078435b91051eae03c40f28649047208fc243898d1042114c470867f13512386184859711c20c8c8c78e2f121927c619084871cf9260e6368da31a42460c66b4551801e03ac1ba855103ca192400780f1090e3a7a40ec3210db3235c7604551801e03ac00785750ae60dd40788321090e260c73e4375801e0dd48828f5701ca49c21bac1e5001e03c432487af058e03ac0f780e525e6154410c8f571e6e023c029807f011605f415f8375100a20744f843758c02286c7aa90308433006c1ba82188aa3003c07282c703de1adc3d7860103ca192451480570036014c02c808b011a442436c855113e3365c01787b48db3192450d85d90d521b624edc16308560e84255445381323d3a213c42720ad07960f282c7001e1ebc04891051eae114c33f81fb13512636180817511f9206e50c8a0889f744141808fd302f205d40634453801e07948828f570f5e024429382c703de03ac078864b08a613ec136c627204609b227dd09924ea120a229c00f03ca192c3d78091220a15d431384fb06023f4c229817907be3f0227dcfb905623d3a0f2c00f03ca206a22fcdc509f5083622f8c6918e507ae0fb92fe82df07840b741e5841a003c07887af058e07840fd816e8007079400181ea91bb1bdc150420d841a149c444c33f0b1921be2ba8c82841b003c106881b9eae1f6607590ca841b0cf4106438f80b20d147ab420d801e192c5cf80f106b6003c229838f0c961f642d985750bea4264078801f06820d0c84e809901d6083424147d9973e03c41ad87398042007c1a188dd03ee010401d8b6e871f114c00780591eae0e5c1ca85b30c9615d42fa838e8c4f021404385ba8b0f16cc2ae8587011629fa229c00f01e21adc1af426d8e7216ec9568790837f0894379416fa5d2279c4ed89f082cf3c1c5a9400f801e21d48829189067a263457a8875220a003c8c4801f02ce05bc136816d024a10ac2528627037e1f6433f864908a5117e5de88891775114e080896b08a615e41028ef088a712bc8829189058e0784010896b23da148c49485dd08a61d9422f89ad1362166c52347d990361f5c17f41bf808a06fc0a7462782ce263443a9105001e462400f826d02da10ac27c84a488bf189c52344538e3e2bca136c00f10ea44148c4898d02ce2bd48f68095012e3f5491d867f0a4e0f0c92585030682152c74f416f88ea05bc3ec816c82cf263457a8875220a003c8c491ed04da059c00f816d08561294274809907d619fc91d416790ea003c136898d15ea0b1c0f09105231200844b580ef23da02548508167247619fc2cb84530bba247421c86f50dde1b3c77f892f0c4e14d476a445390ea44140078763231109b643a9105001e46240108e4b003e18fc57a80ef23da1d8c2ea85f708a6052402281330fb211a40b69001225e09b4080897d08721bd4377870d1dfe21bc4d6426d84da2962229c00f10ea47b4882918915ea1d8c0108e4b131a007c22987d902da129422f814f20b60dbc1e147d9a1423aaa229c98d10ea441400791890ec617dc2ee80211c96007c22987d9094a05b23ecc875220a003c8c48021131a2bd407791ed012a059c91d867f0b2e1f644be84390dde3bfc49786290c4e2c5c25a8e41163d263657a8875220a003c8c4801f23da26341ca923b012a05b257ac00f12d603bc1af4af38a6a2492573caf125f21f1461b49d7990a3af41c08eb09327470414247178af21c5a4c1cad915e206bc97c429789920a5a1c7c5231e860e3a150c2530542093a4bac3ff1a0523762c989750b19202e56c8af120962bb23e6c309124a24bc49590e9124d05c60b881a901d2202c2ae87cc901749ec2938ae71ccd003e0078f3d2046202c41080bd11f9202e21f8c6503ee003c8118083087e2464936881081eb2ccc0828bda801f003c32482c703f6262c43a80e9220a0b1c0f7800f01ea47bc93d833d13260d3c0fd87af1306202c46e917f02da13f490e48dd8a160b3c25785790a9e0db4080890f1222242c46e922b1225260e43a82c7220a07bc07a927b069e07ec3d780e923de0cf44c98aeb231e202e0e0900f247640d416785790a9e0db207ac875058e07ec0f787af220a10fc07a848701aa3d1440889d7012a2bcc405497b8202259a405c5790f2115f675b8e450afa3b0a3e6c1711e3606a43e647fb95e2081474147f99d7632041c08eac8f0b15e47604327a2fe103404c82711305003e0e1832700fe4414811800f0f3a023404481c309ce1e146d687fb0ff2202a193c7af064e25ec937891892f70c9c48c82c7247607bc0fd80e924f6025404c816d069e48748f784e90bee192a48dc085043d240e04c92ac864f1ebc19346f7a0461a5c05e828a864f0b1c0fd898b058e07bc93d8527003e) (ReplayFast.packedGroup 6 0x401407289268abf04044fa455983ee41a415d828488430c2c577440d82c62da446f437583ee099c33882bb20d10dbe920826f064f084483442b989d6181a153c60d0e9e249452b892684d314945f3425b8ce641a210cc10116e9078e06287b4802b37c463f8d31002a36d2037d105211214842af406580ca003c17a81e306ea01bc01782050b6615e447284ed05e60b144318aeb1c0a375c6a88015194e09048118e7710420cbc38b41e380de003c17981e30d2e03c412d925c83c701bc00782f500ca15e416280f101ca0d6c44b835f06860e5c33f85932496189c03083df049a0104647406f80ca003c17a806f05e615e407a890c82db2d347d1858c80df003c17a80650af22394179806f1e7a096c811807f010620844c5843d01d210fc2ae850b0bb6181c264816d0ff63b02037c00f05ea0194179806f045201840f191bf1f76189c3a2859083c701842bc8287131603a421f81e3059e08646fc840d0daa43e43c24219877609b42c941e3969a3e8c2c841718132087a037c00f058a0bd4032857905e609340378053210609f415d89770a4e14a493d898a80df003c17a80650af20b1412682f300de476c1448265131603a44c6927b04da401419e858d24960f7c503406f8af2262c074843f00de37e41ac833d140e0824062832680df0d3c13686530f6a03141674065801e0bcc0328247047601bc34b825b01e2039481189a9112e40241e1406f801e0bcc0328247048208ec34b828b1e7a408c041882112322044936843f0d563b02032c17103ee2394037800f05e603c4072835b06be008400d8523075a2dbc036804124ea090c11482bb0a1205f4281840522d6056c40e9055134a00a4032866f0d4e0ae40f1417182e201bc00782f305ea0b1407880e506b6225c10c8487054e00bc134832115e23b02134c269054f003c17982f500de03c407282c502e2225c1ad8219090e0d04713835f0cfe253c2ac859482e301bc00782f305ea03c4072835b06be006c1a0833f24e226ac2a58487005e05c4190921b15e215f451f426980de003c17a8170841303146f08a63057d05c60178071802628da037c07100de223c3a98ec900ae07dc21080e90b0610f40b882090c7e19da104c2a713364bf20b8c421087a10fc007875303ee03a4037858307da0bd4179817100e2441457592f50e5e18b42ee8be7131a10348bf830105fe05b412f921d095e0dbc80d86ab0be2082469a406f884201c403782688ef308a48df406f83ee03a421f843d059e0cf41ac91db25ea18b493d91270fa201bc12642698b061084038800f05ea0b14074843f087a0b3c19e82690ef24bd4316927b224e267412c4269867a44143978413224e18b479f81df04d24ab41264583884201c40078583111e1d4c0fb820f05120a2c1308265045203144c6897e8ea7003c17a81711259160e2108071129610fc21e8583059d157e10a924082e30404290800f05ea01c447282f3058a1084074894b024210fc21e85db0b060b3c44787530642157c1078289051613f4284826504520314011898d02e1157e2af859591c209322afc521042a0df42af90050b291d4e038800f084210fc080894b087a160c167888f058a48643a9822911c32a042b44753801e0b140808071084210f407485210bb6093410a855f200a1632355cdd5065e39ca2c1c07d0aae0db2210c00f05e6262a13bc95b035e2582038c071001e0bcc07ac43f131501e607a891080e3003c118823d04860bcc17a898b08421d4c6fc84210642003c17a82f311ca08f4118824313161d4c355810115e226b407485830a7e23e421e90050a9601c47ee82771f1e01e413c427784ee15f2355d27d23a61aac4904753864203a43a9810115e2238431689830782246a4c1c43d0bb6154c3fc48e180ae0a143bc47538a42083c4c686ab83be099448c4421801e0bcc4728243047a08c44c589831bf203a4882862d24b614fc210927b11f2152c19f858d00e245fc0b684fd1b29082607a820917be041459a42099ea6166c4d6407191c2254c4ae87dd244201c40e6820910421aac3fc864f0ea60cbc6234983801e0bd4179823d0462262c4c180e9220a18b44c68be7125926361a7927a930703a4882862d02024904490c42124f6152c444491b851624b2206c82108a61032486c1011241242e145891891cb003c17a864a91c325744a981cd04121aac327880b0052078a405c8e518591fee5768af115b23d8c3e28e208f3b43843ce867d192e1dbc2ae809713a109b6294826c8f6b439c15f43758b66040419083748ef304043da45f18be2243a35bc1fb22b516ae2908ddb1331161e1858ae28aa34a5c821437595e21c5a136c55d0b0e015c4b941e59f0e42ec253400f86ea1544163800f01d62bac0f2886303f61ebc136802f2476021481186490af210bc45c426d8aa2003c16391051eae0dd407581e503f61ebc07886490af209b43bc455183ca19241ba85510b66003c01783210ff515460f28649001e03c416381fb03c203ac1ba8551101627c22a8c00f01ca0b1c0f7837503ca15447ab8f3700aa014c8e9817d0bb217541bc8a1a8aa3003c16380e5003607ec0f0832106ea28a44058e8089d71324011444b85420e3e3a0891b204509b6136837583ca003c1ba86490aa203c43d780eb0d6e45ac431838f005e48ec04284872046)) (q (ReplayFast.packedGroup 6 0xac0878ddd1c0234346278df520aa002a087c7550cb2043c2e28a0e8057330c66a8c2d199232b40158ce48b2b0eb42c683bb10161f74087895c8acb00dc0fd81010a361ab48e280150aca0b1c4b582430462091c92085871e9245046fd90050c8e346420485af09f718f427d458786a649ea2b2c0370202005448c80f121ee3d242b240938ec6024a2b2c989200a09c42d88d188ab342ac16f44218a1a14ba174c0e105d248548a382130aba2e52160ce87224a129a153c97300ae157490291388417055c8cd403784160b0401b82a70c06086c15b852101de46aa153c2c1006e0b1c0f080f1054d00de10582c1084203ac16385590c06086c81482b705be068c8698521006e4bc48d891468ab3082c1608421058e07bc0f080e501d6156488290890ade161c009923f0aca1d3c378881a8b0f15744ed8b950ef6182c3a786f110361c7c298885b0b9a1bc421a8a0a8adf17fc3d69095062a47d495745659ee63dec609455985820b1c0f0855885073b2c14145599a261c7c4f6885b13dd108610582c10842156410d81c92051156616082c703c20a9e15385e1124d13fe28785488843082c1608919220a4624070842109fe180c10d8ffd0c5a055c184856f0b2e0c8c49744ff8582082c48c80e108420b1c0f781e1220a46242ac80390a4e2e5427f455f87d6492a2acc20b1232441416082c703de42ec070842103c2462427f860505d2045c0ab83091a8612bc3b0892e89ff1dec1534421858e441492c420b802a191c0808609041613fc210437d86fa46ca27fc0f10202182427f430d883a03a418644ff84162462186c55d1f290b06173830d0202005430482c0861b4a3c18644b385ce191c00a430d85ce0404304830d084327b40d789e6861b0054160c6470417441400a8421096e03ac10580f1058e3d5c33e89db23ea121416082d18a4e17ec2d481571b26089c2b2420b8842005488280e50aba114407880eb09fe18443a7874d0e3e1bc436284b305a247d418685590f52196c1054559942a3ca4501430d91623ca445742d18bca4414072855d058a44e492089a304020c2418682d089ff195440d445189fe058c00085da8843441400a8925122e179421082c703c207bc78482a70a1a17ec93a8df7123e4a2432d891c8843245c2f2892b05e6183444887570e1e1ca44914223847a088c510440d8eae1c3c82c436f95d22d7210cc1b11329077676b87f8823b0bd449640659142077401cd07f2446025413991e6802b003c17a8015020200e45b8811d001e0bd400a81010072309c5998c23040a307472085170eca1cc452190fd0ab100e600782f5002a00e410c8039064201940fd800f05ea00540808af1081a08142d98df306de03c4296855f0d82000c1218231048e1a8c5b78e611c4a321c7cf828f070a17ac1ab8689067a0e04759440d80ca003c17a8015020200e472489f486df00e400a800f05ea25ea01cc42101e20054080800f05ea047401c8c21184a2efc523855904aa435c6e3843880730054080800f05ea108408e820500ca441407286cd01e20dbc2ac92690b2a00e412a908903fa1d8c0bc85dd06020c2431487650de21cc421c8a3921ae2ee21b7c00f05ea019400a8421023a0404102836f08a207ec88280e50d9a040417a8587192610322c3c5e70c521d9439881fb05ea08c42068a3f06a2435c842908888a30c2c4f14421802a040400782f5136a019400a8101001e0bcc17a811d040a161c1a983550826165421084508b2b098c2ac4587820249b418083050612095422888590eca1cc486b89ac88a304044d34421881a0c2c48b440d8bce1a241fd89fe86df040451e411d941a019200ac00f05ea0dbc00a811d16e10dd628d81df1311047600a836f16e6003c03281fb0d5a00541b7824308420c8c2cb8d1912ca03c46b8828b13e500561b7800f05ea10345ba800f05ea0dbc20680650d6e146c0fd86ad048e090c179801501e20dd200acaf10642146c8e2858713ea07f40728b6f1ae20d5c68c924b0682165c04b83df023a233c22885dd0c9618a42768765002a1bc421c83fb16f5161e578851b13ea07f46b88d190b2e4aa42ee86290eca1bc421c8b468afb40041cc924a881b0dbc03286b70f8a18343a786f1081a15f40788439169115f600782f500ca1adc1b7851b05e60dd4206800f00ca1adc3e281fb0d5a18343a786f106de090c28d891903fa35c468c924b1692025c1f580771e522d52206c00f05ea019435b87c503f61ab4306874d1dfe1d5432c836f04860bcc20680f10afa07f45b78d711a32165c1918f890b0d15f687c885913dd103628d840d06eb0d4c1aa816d01d20dd2206cae70646165c68c8d7112150dd621e843f0f3a176c303864b08d20a5c26789d086df003c17a83750afa290c2be80650d6e1f141b789b3081a03c45f98fe317790dbe03281fb0a360dbc2be86b70f8a18343a68eff06ea278472085971256346407290048afb01940fd851b06de0dd435b800f05ea15f4523800f05ea019435b837503f6146c1b7857d0b2a28f44f185410eca1da437886591f1227fc1aa8439142116562ce8a3c8afb47143e2860d0eaa19642be8595200a44e468c83510b2e3e24500459581ca24ba2bec7c50c1a1d3477f87550cb247142be83231c820c241808f8901aa274c2c1c351227115f62cb859d1a32) (ReplayFast.packedGroup 6 0x3ac0f780e502de07f400782e90c924a420fec64502df038400187af058e002c0fd85868227000c1b1800f01c22f1c0fe9213253a03c4324811302dd0ba62fc86491176433a0fec00306c6003c90981a882270384001811303fa0d8c00782e9178e03940f78ab1219615721b1c0030f5e19140d4430da42627d2089c30d02260d7a186c1fd01c2000c0058b9f01d612245b88409170a3a620fec0030016191c00792130c9227d2089c0f101c30c340018413001e038430282c7220a07bc0fd8113252a47ba089c30d0006104c00782c7220a07bc0708b950c0a044c8bd8169060a162c82240e1861a000c16387af01c2104c00781fb03c2002c49685f90f9a3c12070c3750006104c007830d058e441408983630bf245ec07081fc86eb000c18682c703de002c3d783751259044e001830d0f5e0b1c0fd81ef03c2441401c81130826003c558855d02321f346a04113861a000c16387af03f607841b18413001e17e426d811324461f3418044db8826000c18682c706c607bc3d7803906ea003c32484e10bf2072410381c3044a089c4c844138c8a0d8a1bad10501d2108c2ae85db20da17cc00a436380061ebc262430d800621d2160d2131231085e2ea85d71ea20b02103c00f03920b8a0fec5f903920b8c11391a3221d0776572809913a10476109821715c9043e955833f066901964c38367113d000e17382f505e600540fe85fd00ca07dc087910515d6000c0788647023a4224725848b14650476131830502f20a22001c2e7021e0bcc0328aeb023a00540fe85fd000613542128fa5040e11ac7ca836302ae48c4295400385e6450417a800b09660bcc001806503ee043c88282e711561b540ee88a104be0474575801503fa17f42098157251a102426e85b709c60864452426b9f864b3a087c59505ea002c001806503ee1b04078810f16c5047603281f7023a09ac8e1411d80ca07f4173801523ea16548ed81f701ca42242ae82650ef2077a032c37503fa0b9c032878b023901961ba81fd05ce0054179830d01a20194866923100710c3600582e705ea005400181fd06ea4414162830d0d5a136a2c3c0f109b5158635686c1012107f600582e705ea0bcc001916d096607f227dc265132507f624481fd00f2353a103c00310a6258c89141fd881212245c28ee483bb22840e090870602208c563824c80070b9c00a820701e2000c2fe8dfa80070bd40018578821f2d9c2b08b4680070b9c8b6820705ea0bcc08780f1048e08c4121823d002a002c29681fd0c8e121c0bc88151bf610244a9895d0c660734001830103ba1fe2103c10f040e13ec179914089f703a41738015083a3e5427d8f970d99081e17982072281138e4d689a712de26c44ca859907fa3742103c0e905ce45b408782470462090c11e801505e60bd400585790a5a3e5c0fe91bf0c8e1b347ee89e90b0e205497d81cb04c618cc4ae89530ff2000c0eec4e3040d043e08782e7002a0bd4005811d0c8e077209dc67d0276034c64b8095012e190a0eec09113e9043e121823d05ce00540ee8f33237e0a2c13282610b8a019c467817901e20394844855d23ea45b40878dfa840f2dc41038b851a91171611e81dd048619c42cac2f50acb002c4b341dd823a03c40ee8dfa89f70bd42bc44db947a136c50841dd85ea08f41ba811d05ce00541218247220a08c4072855d248242240ee857889b7158451b41dda20a03942ae833f0c8e077468c840909f51316005892c823b002c08e439da22628c21bac2f50353002c4fa40378b1e164429383a28017002c0fb82c70016484c0808015006e16a482685210bf6476c0d4867f1bee44e213bc229051500de00581f7058e09dc01b800b2426040400a864703ee476c03691ad24320ade13290890cfe0e5c39c40fda272392c0698464806f0bcc07e80371316002c909810104ee476c0fb80e90aba0adc1148ecf13190ade005921305e607dc14591bf00c24b0a13bc00b03ee06a4163426b9a5e05e490c41a9835203c401b835e83d3136c85c40fd806e03f20eec39d0b5e16320d4c00b242604040fb91c3035200dc13b41a98016484c00a81010c8e0bcc8ed830d1129043e31786310c6616340d4898481fb18242bc40378016484c08091db002a07dc356851b01fa0d541a891890f5e090c0fe8b6f077e00dc95440fd801607dc163800b2426040428d81f70d5a476c00a824303fa46fc97d82650b0e35c401bc62f1a31002e01b800b0d6e0ada005c037253a00dc0fd801502024714356851b0aca0d4400582c70462490489c80d51bee00ae3198300801700dc08091c50aca0d440fd83550d5a146c0b680150a5a182448c85cf01d6191c1218231048e122c84480e50c220dd40e5875704d61a340058441005601a4716817b02f247dc68c85af0c6e18d404d846902fe03f43ee895d188a043c62d8c99187a327c6408c91188e00c414c84ef0989043e01381e90c9e19848d2812b065e0772015d23902da16543c38635078627dc4f5400b806e04042b28351238a07ec84480e50d5a173c118837504d603ac00a916b001601a40bd817923ee34642d79260801700dc0fd80eb020247142b2835122d642240e580e50d5a173c1188375002a18241aa86470c22122c1238243075a146c0b6852d0b2a165c2d787870c6e18d431783c30bb60fb482184151cc6))) (q (q (ReplayFast.packedGroup 6 0xa9c135860c80f318248e280790c95043e03b802f00ee000c8e28271056e043c15c835313720b061378f7e85730adc2f282290c1a000c13542b784e2146c8e28077000611444dc42a784e2471403cd0f71e9201e2138c2291d4909ae3a786f1223208440f5822284630ae497d422980ee00bc11880770c8e28b42f2860b0e9a3bfc0018a6f10ee08a2118c077005e191c03b8003046226e41a991c51efe081e28d924110ee081a118c2310bca182c3a786f10006270479489bc846301dc8e28003000226e2114ca730a8229aa000c1630c8e0c0400084cd1e21088e95c8a9483d71d5432c874f0dc607aa108ca751e5229e2103c51b00c22b6c108897680ef040443b82070392146c111822907321db4900924b07d6025c03b42298202146c11481c88447040428d820703924714111822983f60616133818484471db48fd8265217647cc68442198e463822105c16706ce2bb2103c10103fb07248e181fb800624ca0fbcb371e962ce20f7c60118a1048e87b8f49024616c4138898883d71c6c645812b871204aa0e4c003122906a691289d082df0994587413ba4be0a9a095c5971a31048e8a88d1904e202646cd411380ce3702082c265030903463b180d0816f024c14280b7051103be2d4915081d723fc1c588e681d32d3480f859081cb148479140e18726026a068cf3508b9024e2d885af013501e6011806f8c6a0a9a01cc5fd05b61354135402b871615fa00acca10d5e33e2005c39922de12a42ec86350ed9000e00580030056441400a921305ce180c10d9029178e034c97890cf01d604dc84c892c802b00543228015007200ac882800300f243b4070809300de07dc134908880df000c0158015007201e487680e10126039403780d081cb00ac8828f570006397c11187ba81c3005401c80790efe005401c8079005610947ca84d50006441487081690c8e496c7954093800600ac00a803900f243b48828aeb098a07dc134927b0c8e024c79584df24464392049c26921da17ec6284039800617ec015910505e647b48c480eb058e008429182d1125200e203cc003002a17ec015910500f247fc049845121de07bc13480d0812700ac00180150bf6441403c91ff01ca03c40494079802a01e400185fb01c2131401580e91c9207dc918894d06be2104936830318120c5a074c31923d103860159105000603a496e4079800600542fd800b00f2253479685db0a4214644cf89ad0f3625f203cc00b000600ac882801501d24a240f78269125900ae001807900560bd43248abd213219142378015043640a417581c921964bc203cc00300560bd42fa90990c8a005410d902901a604dc8674071a052180c03882de805700ac00587af13e901c60d189088057000c00582e7002a17ec2b2802b141a12cc5b180f1168e06a40fb8b6f235a044c16c8243045209545b684150bb2159c288859719ee1602015c565000606a472489a8801f0df45104003801e01e42fb8003173e03c42054003801e01e42fb82f500e2441416381ef1c9600ac001918908ee082a001c00f0c8a01e42fb82f5058e000c5cf8207044e03d43104003801e0bd4324800301d20d3c75487fc80f3003c5cf802b0bf2102c00785f905ea03a407790cf05d6089c21f862080e30b04015c00f0c8a0052008c3ff09ad003e00580e1220a003c909929d178e07bc03c8b95005600442ae8070815310141e1407981c2003c5e382e7253a484c8828003001600ac07580f100223d5c2b780710aba19fc1cb864b24960fac1ef84871f8205ec285402b8016003c909892c801f005407091050006003c2fe802b01d612dc03c81f7108201b45b791ad0f5e486407282bb24ae098c8a9813b02461c1479b40798056003c00a80e101a2191c8fa910501ca42244d1826f0c6e25ca015c015001e17f401580e1220a000c26281f723da21045758079079a01e42fe841d1fb63e5445588a10a56097c0ab8123251901e691c806584ce2282007c02b002a0384001807901d612dc03281f7108201b48d680f10c8e071c0be8485063e1e14196800e80cb038403c802b0016019403840798016019426291ed002a191c01589ad134e25644d888a5130e267c2cc8219020a3304345812a80cb0384001806500f207dc036921880f3038403280150c8e03ac0788015220a002c072855d08a228445139065086a1bbc37d89e3143a0e7445c4065805600540708065098a47b49368d2e80cb191c00580ef00c900ae00a80e1220a000c0fd896b06aa191c163848b005617f44ef851d048608c47ca92a91c962dbc92080d0805703840fd82c700060054323802b00f21584477809080f300ac07081fb12d6000c00a864706aa002c918894d0daa1314420807924da0c0c78b8639094d01e6450825f04aa070c2458aeb12fa419421a86f50df21c34368816f1a0e363c6cc807924da408c1808309063237bc1e28333188e355405489ad0312013486b8f9882df26c444f90d70a2900ae07081fb058e000c882835512d60054356851b06a208c4920908924da00ac95440e1801607f407080030aca05bc0d481f703d6476c5b780210f5e090c845835a83fb0c3400a416f8aca000c32381a902271f640fb82b723590386078856480cb20540e185790912003c0328ed2801f15e42448dd48007000c0708113220a0b1c0788f570f5e) (ReplayFast.packedGroup 6 0x10a40d68d4081b717e42b887830a32086c81e80db067a4a822f8c3a1072e13122e9cf5b07123152188c08b011219148828d3683ef1a442928d2f062217340fb82bd22ad17360af855c8b8b0fec85a45b18006161c07b45af8236066c9068d428b5b036c89c4595a0060ea20bbc177050d0e762ec927685c3107c684916f21c60b841ce8f7683fb107c0fe458b869e3dfa2c3c0d309ad105e20b8f408adf4a14567456587fe158625c919689b3000c26c455f8c4e323a295cb850dfa302a292c3150d21148e0f68ee68a3f34243b691fb22de201c0d087d68a3b11f484c44e3883e28ea26ec47d221d136e6848399072d13664e189cf1396271c1ff8fa889af086c81444cf81ce39aa23dcc5900c50c9613284c4835b35341929125012e37fa0a5c4232315041600e8213219d00560a58101063206b400a834f08f614247ad805907323dfc0f68529020911ee1a78e7b01ce3dfc6ad843584ca46b200ac319035a01b4001814b02023d5400a8387036e14247e084d6870f01b488d401588f60c640d6806d0296040409381bb02fa03542ae843507da18443aa86e1070e051c2678014870f33743578386886b3d6c0208399086911ee001814b0a5a136423d924889b30c640d6814b020214b4036850309b1135e35c925704c23ec20d6c4d7069e040430483190296136c26e820f021e191c7bf81ad04de41a226cc4d90785137600182fb0a5a13747d044df8006492226ec0030a5a492226dc31901da135e00184d4872f157c2c6414b8006052a160c3972271052e0a583190582432c08086090a5a136c32584d7249e16a41cb904d1efd135e2968609063204040a582c109b6432c17d857909ba07840f684d7209629aa26bc26709ad13768d680610e81136e17d8a250c96493c26cc39706b50b0626a814b02020c6430887550cb2270c4dc89cb21960ffc2e085970cfe0b047bf801d12e5135e1748f7e82971824325831901da040418c86090a5a3aa426a814b0b52413433f912c829715e400a81491f4208ec1208b6e802b01b409383ad002a052c26644d58c221d3c6ab89bc899f08f447744cd98f2086466f400b82c6002a262d09f0045130e0ea8248896f3f2439040e18a420382259cf291535064626c913c831b06340c88cfc831b06240c68d2a892744ec7eb8d271eb5121e33f858f04de44e2070d25f0b1e16348aa80e0890b0e640ae84a888bb263c802445193422f5221ac1ed020910ce75885431c450e4e133921900d6014c17f91e725b6024c1c9859088430c243484413922a165c2ce914d1281101628787d4879b099c834439d883e46721bec59722990dd61cc92010d221764135436b883e1db468485971edd0d8e133914d0b5a41a219cc1e10667003429a431f80060c64000893e8633000c3cb89dd12850c5e25e8492861b10847f242f58a42310a179c52924810b3600f92a480130b3400442eb8a4a130a174c52714b10b9e00189ca85a3441493442c7854a495215ac0031f4d0a9e02b915280473e1c011426b86d64562111c099213508462f487ce80130a6400441fda3fa300a0fbc2670d62479c92f8976816f107c621400190ee000203cd0052545000600081fd016e01e40fb911f06a617fc7bf851f25f5083684882631efd07de05b80010bfe37ea0b7c00312a102de75280798c8e00040fe816f00f2000c13581f7041a02dc539800314de1dec30687550cb2000c53689f90b360acc14282550b3e3e2459d40b786a6107423680b6841b006402992fc83ef44141a98f7f0a3e098c894407983fa000c0b782a704d601e410690f725fa016c3bd860d0e9e1bc411186e30eb207da106cedd031643dc80290bb095605e497e4079800607f40b782a70ef618343a786f104d6441403c82230dc6083402d875904210836306874f0de20a2c15982b50872083203cc163060a098c85d807884d7000c13589b8854f00040fe800321ee3d2407b81bb022e11d4748922509ca04ba135c16f0006273c308874d1dfe1d3c39889c9215e271a0d4c74f0de20a9a0b7c647238a07f40d4826b02de4aca135c00103fa06a408791c50a3609ac95941a9800606a415ccf4901ed0a9e21989bc8353191c0fe851b000206ec0d480ed000618443a786f10eaa1964371851b054e29bc0fb82b79f120ce42cb9148854f18443a786f1145a273c4de89cb138e3ca47a58d530ba628520d4c605022e11d493281a884e3000c4a4426b84264902118c0ab0d2508a60018936840f0704267850b07be38da0fec001000607f44a18933128218443a7874d0e623bfc103909104aa167c4a242079286252449981dda15e2502091c41d06a602de89b84be80f312ac8b984a6805f1074908913701e5000603b802f00ee000405b800314920d4c28d91c5256609bc10384512555000603b802f0006000403c826b0c2101e60008078821f000c4dc40018a3602dc0018001021e29bc0918647020a39247a487c50c1a1d5432c90051a32165c7c48a4a8247043c000851b10ee048c87b81dc821f02dc03b8003145a26da000c51b238a1824000864702de39247a48230800301dc32390f71e9221dc8e280010a362b9404c9005213502de03b802f021e01dc8e2851b04e202dc08292b2816f043c03b82710c1208a420f91c50c9607a415380b722a10a9e8e28265256509c611485e50006)) (q (ReplayFast.packedGroup 6 0xcf41eb835b1e7e0de422685190bb502b605683ed12f10a3670c828d013a3644093850724890a4e0698778851b0fb40938033100a408c4bc82491c56097621f8e18813b027462980ad824e00cc81140a3800603ea04ec03d03560c92019ce191c3a00cc04384e50a9a0f5a019c2a51c2e02744bc8e13017a02cc05d80330792382c6628d911c3a012c051866b0cda02b470f82931fe61c040c081831c363564687813f246d02b605e8e0b00660a9470b83c9017636440598cc50096028c33580ad1c221b4c35983a50722386c12e8e15066e0e342bd864084bb02f470580bb1b2202cc662804b015a384419f828d1c0e09741f04391817636440c38390851b16248d7854b0b79097601486b300960a9470b8087051a097439a87010af6356470d84a107550e961528e17010e0eb41d78e15067e405c1d283591c0e15ec29d825d1bb1028e05183ad075e385419f8fb68147028c1f0c23f1bb10e461528e17079200cc1f08e150166331402580bd1c1608fc6ec83910cd640b21c8c09d0cea0a3470387870a9e0e421f0c0b3198a012c05d8d91017a382c1528e17079200cc04e8087010a0ebc19b823f1bb200a4051866b0e861b4c056828d071a3844703857b107216dc31e83918ae6152c3b1843a854b02e405f8cc518a60a9405f80c3064b386491e812701a610fc00180f6854b3824330866d017e314c05c869519890a460368c7d07da0b4a130c1bd0eda41342ea91ee845b16cc753421984ce1fa20f4c1f9000106f60b0842d22dd06ee1928284837306e4152849283732dbc2d18fb0836f3f1c28d91fb04de008a0dac3512542324a0b9c95f1145053e0018946815329140da836101aa015405483510ddd02a60da836101aa06e402a8b6f06aa324c0548351048a44e4131814e81532dbc14f81b506c2015406a8c9306aa05cc0dc806d02c605741488425094609140548243000615dc1c38481024e3d620b9c1b506c201542eb8a4503f22dbc14f817302ba06dc1c89256836f3d6c80d84a482e729140da836100aa03540fc83512272098c5b78c93048a0d540dc814f9f0a05cc04180971b16000c1218f5b0f5e0e1c281814e836b06d428d81b91bee06dc587862f0b1d06de0da81b9036e037c6e287c50b1207e40da81b70372037c6e287c501ce2dbc3568c1b1c92090c11684e507763c941e941b986a247143778435227106de0da91c500da191c2848b0f1f82098435c41b5836e05140dc806d03760f0c1a88f8b01be1bbc8d681b516de40441f083e5091619da0ddc1b706a206ec0fc85771dba08620ddc1b7037a05040dd41bd828606da0ddc1b703763aa41a8812700da150c0f481bd16de08b47ae86551eb1150e0db81bb1d52086606f8676837b04040db81bb1d520d440da812700da0eb40f491ad16de0a7c396822d1c921e5c89f81bd18f6086467041bd98de08640de41e981be1bba0deccd90a8633120dbc1e9036e008400f8509008106de0f4850903f201b41e181e91f1606dc1f083e5037a408c5b78507059e122e121822d07a506de0de81b706fe140484f889d0dde30ba0f4cea91b8a1f143dd864506a20eac1aa80f509161f3488e86772176058484f81e90c7249140e3861f1f611f36036853b16de0aec121822d1c9216dc32983d28f77192c6e287c506a21eea3e2cf5b01861eba3ddcea90f8a37143dd83aa8f8b15dc33b47bb9b8a10b484f8d0b033617dc92285db0a722dba3d7c4111eb51ca651687288f5b439c94c47a98aba136a3cec38924021734697479b8bd612d4511479780062b4a3c5c3cd0d220ac447a478587760f646fc898f20111e06578801515b1083e107925e855f16cc157806112ed1d7625c875c8ef7000c0314779887e03da3acc8cb11aa3ea44684753919a06c455d443b88760d6a055c0a7015634123a0c48d09c11ce61cb84a48e5f11dc35747298a360dd413386b124020bfc7f88d2f23ce0d8c1bd82f4830b146c5168267030a47ec8e14723883a11bc2fb871b86a626bc92147178a3215c42fa88da8e0b0404849859e8d6f149435b46fd85de3ff22adc55b198d1be62218d4e8a3b0be428e41539cb239f471f8cdd02a635b2377c1f322710e1614783848da344148374275812209d2362cc710d8331dc2488c38866b075400181fe84470cd41118e3a8d6f0dd428d8ef304ce0bfc1588d2f23ce0f341bd8a408d5f17dc31046ab920a0c2c46c46a784c20a22072c5a901c90e8e630830085c3400c1d140f59b8a410a038c0f500e21a9c07a82e089b31a5c07b8f3d19450b8691a85f905c249e407942e181ce433a07ac21b0d4e1364322821b0d4e1aac07a8409046608b4113925305c2120c74c88e3051603dc0bd80d3231d0b86109821b0d4e03d492980e7227217e43b140f584361a9c3558213043608cc116822716de03ec0e186a70bf221940798f6105c203d226cc6af043613644e246af8436191435346aba492443a353c4891f411a4e34983f907f628ba349c8eb13f9052e2938f7e81eb138416480f50296032406980d5231e06344788c771cb637ac7c88d2a8d1b0f7c2dd468b8f0228aa1cec5d707390bae13182ea8cab192c32a84808cef447489c4673896a3daa0d6ce49035a160a337c605226519562ff853724a1190e2f3915c8c7f146c4bb46318a361db2303c4f1106e32720d6c01f0232) (q (ReplayFast.packedGroup 6 0x45e419285e91196056433d8f5300c6165c290901d10de19fc12c4211861a2334468830711920ffc1b288d50422123c465430d91a20c1c46483ff00560d9446a853f061a11bc10888cb0aee443c391430d91aa234418388c907fe158446243078c9200ae469802b11960c1c015830d11950d961b5836506bd0dae1b281f5918223441b581f511510dae72488a886cb0cdc461830711960d9446888d518ce39942cb859b095e12d40318857118d0cde469802b11960c1e183889282b32324460862307f22344108917902b20cac35e43258c92234419288c111920fe446283370eba165c2cd855b00c50c96462835511861924464864511a225d446a42118a5a188c3ac82d3119a252c031415984222312067c02b0c8a234a015c609064a234406788d5005622a429288be80571824080801500562302067c609019d00ae01588d5019f22a406788be8057234c01584c7119900ae469802b118e22fc44988a902c6425410c81008057191c46483fd11a600ac0ac88bf229a22a2015c5970b52018c288802a86cb1924464432582b2234a067c8d3019e0c8c7b985970e9a453477f88cd10b223420fac8cd064a07d419bc64511a90c961d688d3098e07a446541f5864a0c24067830b00c622fc45e85470dfa1cf439d81f511990c961fd83ad216a233472488cb05a6018c2908df9131e22fc8029200861b00040fc88a8860f02a445442c5883e34fa07cc2c501f103ae075890e854b2bc473e429da5060c1a149c137052509761a79138841b4a0490841f382c6418c76641bd8006296a0dbc003149d06ce23786ae832f4a145fa4193815207a20c0ca6f0017272c0c0800b00c606260fc81848017272c06f81890af618443a7870302022afc0058ab303022a544a2844501522b7c5418545212906260058ab30302272c3238adf0af604047b98437154a1d3477f874f0e621f6c857894515a202a428c8c4d1e5e1bbc000400b939606040f4800b01be064c55f8189030218c42cb851b152a2b7c2b78aa5084a41d42be41938c8e06246af8aa51dfa1d3477f81810c62165c56f8a6f20a212bc0db4189830229bc4a280a902021c9c2b6418181be2a540d78ac882b318443a7871f021b3f7c03140df928a037c541810d157e03b4468840d0c2104360868ab302b20c24537856d128905663238adf021a2acc06f815900021f6c19187610b2e12bc35f818908f60e840c09150831305640c4864715be130419141898312191c56f4189821a2acc06f81590002296c3ed8101140a0c2c28d85970ec2163c86184af0303075489c8fc714dd05660868ab3083e2b240ac8a5b06323be43a68eff0c8e2b7c3ff84af192a29ba0accac90c221d3c38f810d156614bc286850f016e2b42086c0df091a191c56f810d15923dcc0ac8a6f0e9e1c7c18684371549056656f8a5b0202272c5378a0504ce165c01b84530d21043606f80010fb625144e580e583e64aca06fc00b01bd023e06a808e81bf2b7c086894501be2b243ed801501ca0d3c26740e58fb62514086815915663dcc3a686fb01be2b24072801482b306f42ae836a81cb2a942ef844715a2086c072410d928a002c0868ade81cb180c55280e50c162b7c224874c81bf037c4a2410d8bbe018c06f90671591037e05489ca8017251406f8d13152a002c8198ab2801725140868101001629ba086c94523fa29ba06fc64515ba1f6c53789cb01522b241a7820d0029035e06a817901e5033e1848691117d03362f084bb0a91032e0018a8c815b0bf486d409fa4fe138204ec48d0755017e3c9850a804b009470c40339c924312012c0250066387421f80ad01ae389a019c033154625e428180ca804b032c2018025019a25e2012c025198a05ec02980cb00660cf402f8c531546142c81190c501da037c4408e2680bf0094662817b1b2205e46ac8181019613b404e8e17015e06cc3508e1d1c3210fc7158324804b032c02d80cd004a356402a80d500be25e419e8e1923a210fc2e783570ef211d43e8405f8806032a012c02500b63942012c0cd019605d46ac80251a1e065c02f897908b23862012c02500bf141470c4025819e385c6298025013e19ac6d9805f1c2a0eb44bc833f1c3221e403e40cfa05e35e2066c03315463862065ce1904ba032c24086191c39032e0658e13006638645518c53019a0e042048e16819b386422080cb1c26097462981591c2e387430c90071a1e03347928d90819b314c04e83c1198a0eec70a83cf066e027c14e83ad03120dc470481830cbe0d9434086d30e5604341c680cd019e17bc28b85a707a90626629809f004a0274334415981960e0470940cb84ba389c1528d59019602b406480d31a1e056428c8c4d1bee17d40c9415983120cf404e8b4d06ee431470a84411c361b7424886831f3a056206bc0d7067a14dc79c83911bed032e12e833d06ae3aa412e80cb074a38ac70e43a58066037c811825d1c4e0e9429b824e874b389c19e8df70a7a154c1c8c37708ae3862065c25d1c4e0cf42e786cd01ee386412e8e27054a356404e80330e962a8c09b81451c36314c6878d91014e032c1928e2b23d6205424085f5254d0c9633280a7013a3eac6ec42a584ba389c02a80d5067a0d5c05681791102194a056c00301f1027670c809d1b2202b470b8127051b141407a40ad851a025c70c843f015a) (ReplayFast.packedGroup 6 0x10c1c982e91e6a0bfc0748ea91efe18e40a7928c80cb03ac697806501d603b432390cb083a17347ca414f9a9634ba032c5fd083a03ac8e18f3500ca1dfc77482da80cb0194075c6450073009c08085fd004e10740a780ed01d600e47f482d91e6a0a0a075c14f01da191c01382fb01d6371407a81ad0a5610fc74c41ad80da0f0c1a783aa81d706b40a780eb039e191c2fe841d08122dbc073834f1ee1073e32385fd083a03ac90483f5087e1182075c14f01da191c2fe8027083a073c29585fd0d1e000c17d8da901d606c456041cf81da009c20e806d078610fc16141ad829e03b432390ca831b3fdc1454145928e0c6449f41199dbe33e41d78ee48217000c565406b8a520994035402fa35244e2013c0270232042c0178605083a0342013c145002e009a0a2c18d028a496c7c58ea90a12000c423418d883a32dc0858358828b1e8c238841d224e3ad208cc119022e051208cc119028b3b74302841d087e119c721833d218a009e20e8fe520de1a6c01341199dba042c302841d02321d8c1ac91391cd246b400181068217107492381f91dba12fc21f82cc81d70b6c0758e8e820f009c07940fd8992318a055c0ab0b26015c12e40ab80b20b02035c58f1c1e164a021d2390c9500d68eb9138805f18140018fe50a52149c01780352272095476e8647046a088488f8f5d01e500d620e8f33231500be0738027804e00bc21f80a2805f00bc08c860522860b3402182350069010e302801f002e007407e802f00d6009c0218501038501ae08c86052261010e01781190c0a450c1668003002e007c214801d01fa0f9c06a8043111e00d411e9247056a155c4c7806b04fe0a742df8a6e808700bc01380fb002e007c21481190c0a450c16682f5003a03f432080ab1e72010a055c01f059a42b41ac40438c0a007c00b801d01fa069c08c914307ce0d540ff8587221e0a1c11d86391a4a031c27e864a805f009c00180fb087e00bc2c3804304821a5c94d4043800603ec01781190c0a450c214801f002e007407e83e704360b940d38f39049a495c48a40358852449c3374027803a005c00f8ad7205600d401382ed1ef214dc6f64035802e0074240402785da078401381191a8219bc00f8d4d003a005c302914301fa0f9c2aa8035034e4b5404d80c104a5009e00e8017003e2b5c09391d1028a05247a48f790a6e31e41d6811901920b24220802701562554021865f0cc21a04336810b1a0220a465440ab83c23de429b81191a82005c00e82d50a5a035406482c9111e420c13e8305046206b431c81cf031a009c0f386a30c9e1a0433081070156010a118c2c91c7a357462f82311a2d120629c8b9488eb395473c832f1b49115e8e58090889b02147fd4449902a0b3a1f2c59910750dde1f2898e82e30ddc16b802102e1111e0018306888b4b6c17f443b883a490a108c3ff0421103628d858f0c7e189c3d6440380062a421fbc8b717fd0f9600e8017250240aa1f0c15f0aba0bfc0cf858e87ab443c177857700e10bee00182fa87670fdc42c439187221ca2091c1230e450c963248324874b06642d7431185e20c421b6c2ed244d09a60f68268860f060456e426d9d2613aa03ccf8700f10956290826c8447195c2e8849481b715dc83b82ef0bf2146c8e28c1b0d5a036c08e8223067e16b20f4cb1b0616301202dc6590dd61b3c297850d056d00360f48abb00b6018c55f825513860034183405b927a270c0f48abb060e270c55f825514f60fec02d836d1cde078490c836486db270c159903714cd016e12a8a7b157e0fec0f48abb00b60db4560864b249e18441c4874f0dc60eca1b6c9c300ce14b40f48abb0a421f1c322836d14ce4094941869086db2b0c12a8abf14f60fec0f48abb14a617ac18586890b2e41e41b6437da22239041be806284ab0f541d283d507c218443a786f104aa032c49e8a671e5247f4555425587c20f5412a8ab903d22aec4e187c70c221d3c38f810d0b520bd4826842287c3095455c83e1002a2b021f0c64507ab0f545618abf03d22aec4e1893d14ce02a455c829106c6018a1eacac3157e270c1ea8063127a02a41488ab887ab270c3e3893d03ee299a1e7c57522c10c1e7248ab884ab07a455d8e49138507a629f830703d22b0472b874f0e622b0c12a8063079e0c8c2cb836513861f1c3588d2f0bb2175449e815f2315095628b85a50b020c8c12a906106c90c1e0f48ac30a7e2afc1ea885906ca0f3c03190af0e621cf4195830687ab0f541fb8ab887ab1da432c87650e6207a45618abf0b3a14fc4e183d500c6145c2c088ed060d0f5660d89c2879f270c184869114cd07a655f8a67138607a455c83d514f60f3c4e1839303c2216c36787551ef60e921eac50f07f63d8c8b187250e3e165c2cc86ed0e7a018c2e382670566164481b838900b60eca0f4c3d514f607a41d243d593860e441e7c0630c8a1c1456043a58c8a2b021c8c0a90d6d07a64e183ad03d108b6322822c871b0bbc06d400d94f60e342cd8ac30c8a1444560800d0a5d0e36288916286d73d8c38e8eff0a810d960018a66866f39a414443258c8a0dba186c59d21510c1e3f285c28423166c3ae4093812647920fac3550001056600180cf819e056419b40cf83ea232c015c0cf00550566322802b86ca234446a802b060e23241ff830d119a17d42ba8211118a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c2628abd100d001e0028645005e0124028804b0372200409d800719e504ee002864510020034017807b0d3e128c1ca8645009206e403d81610096200c2cd8cfb09721fd42fb8d5b05b101ee026804b009e1e246578399120232ec5398801000f166c40140058c8a00bc1b2800502fa200c3f98789009a012c0cf83fd073e1d6c65a400580a20d94003802f009605740278ccf1866338c0028155197d00161b2832f0356058401780510096001c66d8615000a04ec0d640078d3e06ec0e74005884a0144025804f199e129466d8cd31cd2090414f8c2b04f201440258cbf009e333c1328441000e001403d804900a2012c12a9139072e0cf429f8ce706e21b6c79d872b1956115467641bb82760d24212802f02c201240dd413b8276201c0438161005e012410781bb894a0e84262818d04ca413478e81bb0511083e017804900a2012c02784a3199e099485d413b809200bc0b0815d04aa04ec89c818d04ca4134873820f12ed04ee0b0825502ba008409d85f0837717d47b841a582fa1dbc0cd84e282f3000c3db402f8c8a05e4036802f034a07ec0dd836500a2012c11886e5047907ee026805110ce215440c81e70ca202ac3728c3f105906ee0bc802f034a01b40268051009e06ec4228d2f10ba081468d84bd03f61cda0ddcd2f01d70144075880d104a204a0d2c04d00a22184446884f1006322438387090e1a1dac18083051a5e0c2413f92e10c5645dc23c402f82f201b4129826d005e205c1fc81a506120c0440141a580da09b4033804d00a2013c6bd8d611ae609fc13e82a9034a22741f181a7225d06960d29125037500be036802f00da0a0c1fe87f2850701346b5861b1b0909b61de840f21e900be024821903164594017842b20da0b42129c17900da0144027886110ce094c1b28219113a459442e849d0b36346c836870d0fd61da47204253809212ac216842b005e0d9211ec3b50fe508c63fb86c7009a0144644880881d70134028804b076a03ac37290dd1095081e02680510096223442a882d076a1a1471c4205809a203c42e886110ce125c42241fb8e1220c41f780ab0195079e02680510096223442a8843076a1a147f641d183a2014402583b501d61b9436387a683a3013442787ef0d3220f20e7c14f02c606920e0c051009e217443088671a361c343b4911106ca1fac0b185f90b2906b60a781a59006067e40080eb1011053e02888171032204c412880d02c61fca075c0510096013c36183b48143000c3ef405b863200a407584c700b60fe4308874f0eae1b8c38783b109ea0e2405080f101da1d4a02dc52d0202016c00a8df9131e053c1b2405b81d6040400186110eaa016c4e540eb863200a400a80eb13a627ec2f2860d0eae1c3c07688ad0d261b5a075c015020214b44c78df901d6053e80282670d2234bc0cf859081d70c643048029002a14b406b8101223e37e44c790050aba16342cb8b39080a2cec050c1010c12493c3254029805206bc0654029835e00a202eca5f1376086453c4029802a053c0d283f90c22131c075874f0eaa1d5c220871f0dc61b8438785130a6a0ec41dc83831fea0f44050802900ba0da41b8414f800629d2075c003002a040418c800d09aa03ac52f8a77043229e409ac4f70247054469740eba1aa18343a68eff020206bc5448a61149a2fd454c918701d503f60018a6081d704043049049060e0ff40d78dc915220acc82581e10ce22982072c5c103a213c202fc1ff04a5015e5648a9f151e172c53e404380ae0164045808d23b100ce021806508da035c1aa83530066146c02f91c701c6313414b820713a1017e8e286ef09f644e2019c0d706a611b40328043004e10740808db9006603ac285805f0d3a119407286010382114c1f48907040a2bc476140eb8066009c021846d01ae0d546dc810100ca3f748bf889b244619f409a80fd01d60c0415240fd9c923c52019c0d7004e010c23683551b720d4c03284d109fa488c019810101fa03ac180896681fb04043b98f1106022bc43fc40eb88a620849648d2505460a1a074c33d06b1039623489d908c9035e032806b80060512032c0ab01da010c013806b00ca0bec06b80e503263e843c086012451039619082fb1cf9035e17d80d680cb01ac07380650086009c882802f067a0c04964881081af0c84152406b88da01ac055c0ed004e10742fb846f24860cf407380f10c92432c01a8f711cd246b49149177024501960768027083a015487080e702f2019423785f708ce0cf489c8f71066d0196073805524b60192035c0430c950196076802721c210fc032806b0af234440558b4d067a3c547ad8358815711a416784fd241101ae21f806b02ea05e407380ed004e438402a804306aa0d4c95986ef0dee0a24000918f04c61e5c488891311ce235c2e2406580d601940bc802700aa010c05580e5051502ae2d985790202284a035c0ed004e0bea032c0430c96039c02a855d02ea03b401390e1008611b4912806504ca44e4055826d20762742032c0ed004e43842368175244a039c02a855d02f21074143859312e6439c231819f05fe134407e404380ca010c076864701d6432c8fa85fd0006107407380d7006a3dc43b84065808603b432380eb219647d42fe8003083a1dfc07380351ee210d4035404383f603ac13391870c8a191c2fe841d00ca) (ReplayFast.packedGroup 6 0x146c2ed83410022028408081ab0006056c014805703ce146c0e8cdf7254100a60508647005206ac0ad8003000227120afc1d100aa06ac0af801103ce1d8c95041e78142191c01481ab02b6079a0e8c1ab0142191c014815b0202000c4e2805500020f841a8826f05fa2f520adc101012734bc0299037057a0154049405380a6019c697809382be056c04941ab821e064c32380a1005203960018a68814302840e88525000626f40e880a1062a14948fe86470c221d5c38787550cb200440018203143e081c55940a180060394050800303d503960018a5f01fa000c323820f001a074400881af14d218443ab870f0eaa19640018a6f07fa1eac8ee8c8b01ca12bc0d5859706360c748a88e3b03aa09fc2628ff8841f000c00081ea840b000c52f41d183a2064c10241d18006191c0f591fd062a18443ab870f0eaa19643a781d1041e2a54378871f1e523f7c5f7420f8022355c10380ca83a3000c32381eb23fa0c5430887570e1e1d5432c874f002207440c0820787fe0392102c64702dd07ae53081af14d1079e00189c480af00648e281fe8023191c00885f300ae177430785ff019600a408085fd00062a24547830703d629d41028f011515015e2ff8011005217ec2fe800303ce081c02b8ac4840f1774008860f0e9e1bc479480030bba0044103860f03ce17fc006810103d6017449a42078022000c0c041e78bfe00440808205000617f42ee860b0e9e1bc40f342058baa175c3b6863b1a11004600185f3060e2a5c2fe8aa7001a17ec008879683f73b7c77684911b110126785804883cf3d2c25941d197c240cc06541cf8efa06942198ec6838337147234129991a34ec0948dbc8333066415141bb8a3217d487741b98112023427440799f8e01e20d6cf21252e08740e283a306260c020d2c0031541033617881108163167428782c90c22033442f830d20960c8c3aa83850e1619647e78667214e0f240588004833f273c2a389ba814302844dc419d9c9225420c5c56d13710016002882e82f3001465c4161800a19e20aec6270b661a341ef83d920f9053e158868c82870ffc620413ba36a1e5a09ac453240503ae86c900c81bb12d425e8b04815b000c4e040ab8c92003204dc6450099014622b8bd4809f397401d8e9a809b000c55b404b81824042024c601207901062fc910c805f000c55a4007a066174c38986ca800b0014689802f00061e940bc80070e9a3bfc020800500060124006879900ca08643df81350f8101260208267000a182401986470f7e0c1c3f185e30842026a003c04b000e1c0c026804f00060122027c04106ea05e2026c0030f71012e371804a80830104002877b1a3a1932020c04110d601343d880030152250a026c005008221ac00081f90f6101060028d1d01560014080804f08f2013402086bb098221c2026c005020202ac02784790c060134028886d111a14647b9874f0e0643cc056884f07de207c413848f107902b60028425250e20f432d8826809f014402780dc815702b40558479005e1d3c39886e3000a013c075859f0f62191c42e86510f4202a440940eb80a2013c44280dd8a2e1612056c0ab08f20014027886b0b3e21b2055c02f0e9e000c3e48005020202ac84a8005020243cc20a87030006013402880ad095e127c24d87c0815b00140808731000636842cb86bb0fa502ae002810100a2013c87990ad10ee15cc0f891951c9e03746b140a1815224ca025c05100960eda024c04d00a2012204dc62910b2165c8da847880f7099c1c8840c80931ef41f787c080830014028804f10a23dca017c6110009001e00187a4800b00140018798800b028432480030f4a05e4002802f000e01043228049009a012c027809702b632bc133837e808300bc00280070c8a0124026804b009e0104657836104ce0a9c408804d009641b46588dcd02863712020c02f0096013c02082fd199a18746684041a396057c0178005000e010432283bb009302a402480510096013c1e18ccf0f12445c131825f015a1d7c6718cf31e3233bc312888710e23b443264007805e0144025800700f6026c1788cda813700bc025805100f6013c667826304ce1e240568ce302b6001404d84af0c8a139c270820507ba02ac0a78ceb040e0ff418587ee813701ec028804b005e33bc0278ccf04c6099c3c480ad0c8a338c0ad8007000a012404d80eb08ee44b421383731ac903ae00286df03f603ac18587ea80f7001403d8267211901ee0038005005e06740ad815d00f61a4432283a918ba04ea03dc07b0c8a114a0aec04b009e0bc4666407b874e0b8481b85f90be60a8a003c00700f5026e0258051009e333c41c84e719e633bc31281fb111901ee01780510096336c30d8cf0800f0014017800700f6191404d834d07520d2c62e906d02fa04ee00281c1029e07440f3409b8092099c81285cd033901ee02483a7206e099c0ce815b24ad001e026804b009e421c6e28caf04ce0e9a002c02f000a058c10c807b0c8a001a03dc1630f12026c001804902c61e240be804d009e012c657826304be062c09d8e6d21fe01ea09dccff07363cda04dc1630c8a02a41ca800706b501ee84f80f6800f02ac0d24005800a03c43db400580060014322802f00f6057404d800714e5026e322804900a2012c027839904c20f0c66782ab07be1a3489f82650136)) (q (ReplayFast.packedGroup 6 0x52a056c0030c8e02b205bc05b000624544dc89bf016e07f401740b78006270c02d89b9015a425c27b40ad939e3dcc48a89b90a5a1d3c38f8f63138e10f407386d1005502ae6e18ed881371734900405380a6486203dc003152901de21e835a80eb0c840e7816706de2bb42588e7e80df18cc2ed403f806e000c015803f03f2245202ec7d107b642f2026d1c501ce45f201fc02b020247141a98f7f005600dc29d91e2806f040401f802f005600040fa80370152000c10189bc807f00ac28d81f5001e1ab400080370152000c01f8415084a1d240d4860c807f1db42a584da806f01dc015c003007e00ac00a835e805700fc18c80ed007e005403789bb00de00fc02680371ee61d3437d8015063204040328a4b005629dc12b805c80df00fc02680371ee61d3c38f87550cb21b8c297850d02020adc06f404d809a00fa01bc03f002a01bc0808a73006e273a037c03f0632005441f8a72809b191c02d403f80062954037807b009a01d403280ed145628d4345803e80eb01bc03d86090006013407380ed02420bec2448a9f0dd2033a037c647009f000c4e28003127e000c52a804d00ca1d240018101009e000c1858acc809f18343a68eff14d22a7c10c8acd005e12f47b6404d800618240078101151e05144e28a690432013407f802e809b3dcc593402383a62b6a00fc02f009e41dc03a82c5003e008c28d90050e71008e026806f004501363568d8d1e6a18bc8a8401f80ea0b1400f84a7094a0074774401f803e013432584f91d3d007e3c780751e92007c8e2801d24f618e418189b880eb146c35691c5073218c48fd81d5217634241f586352495013e0178e490a3602b40558353016e1ab48e290772542013c2d58c4d00fa469c356851b015a02ac1a980b720ee4714950804f0b5601f403a8165013640fc194409b815a02ac8e286ad06a64a8428d80b720ee013c87c8e8080eb1ab428d80ad01560d4c05b9077238a4a8402785ab00fa01346fb81e50136085c32581e509f22b5c16790231a2201d40428e3b02a5013e8e28fc702d2255c02740ad8d5a47141a883990b5641dc18190bb04d502ae28d91c5058a35a41ab8f0b249e346425284ab0342176c92f860120f6026c1678003008a39b204dc4fd1055013e9338302809b191428d91c520ee42ec02681b3009e136c6b48738809b026c322804f0c92146c8e290772176147c2048c1b0e7205b41d090051ad202ac02680db15ca235c19080852046275a04dc649013502ae1818fc720da04d204dc127238a146c83b90bb1836191402784db0e7205b420490051ad21bcc0d99023010a201c7e38ae4809f471483b81ba809301242048f0b037d01361d091c515ad00be001804d0136056c017804f155a17d42b88efa809b2abc05580ad009902ae0778a9b005e2acc2b280aa815b1914017409b82b603bc54d802f015a294423f847d001a2a2c0cb809a82b700bc05580ef015a2944067802f09da19140ad40ef805e026c017804f155a08ac01780cf0c9200340d8804f155a2acc1ff80ad14a2188c27a871113823bfc5328e4106fa01ac23d40ad800602b40278aad15661f0c2bd802f0aee0bbc1c68645155e16cc2cc8ea6815b000c559802f015a1924178800d07fe03bc39784dd0c8a2a6c5458d03009903be001802f009e15dc55640ad8006013c556802f0aee000c031804f155a146c01785f90bb61f0c29e80ad0bf23f9432492b107a902b60278aad01de34fc05489c0809f000c0af8a51005e19140268ab3009e165c2ce859b155e0f3c031404f82be29440178ab30a5a03bc0278aaf0aea19240068c6715161374056404f805e2acc0278645009a143c0c482010656190a0c4c15f14a200bc55982ef0c8a01341d9802f0bf20622027c15f14a200bc55982ef0bf21914026804f155e179c2ce85c30e7e1cec38c8eff09fe3934100818986120b7a027c02f15661914026821b0aea013c2cb859b22be018a027c02f15661924006857505de0ffc0278ea682bf000c4e0800314ca00bc32282c902be062401bc26705fe41a422982b1006d0626001815f14f22acc0178645009a018c288859b22c5057e077806d00062acc164802f0c8a01341488063079a0aec81b415b809a0c2c54d81db044504ee2cd8062815b15d417790cb036601c2033c067243100be01780ef015a064c017813b0c221d3c38f800300c63f7c556413b80062acc017815f1ee61d3477f8003015a056c5288a050a82165c09d8a6482b702b400187c302b5057e001804d1382000c077809314c9056e07781f714c904ee8a68aae8207165c2ce813a81df000c49d40a180062b3203dc319000624fa009c2910025001e25a800680d728b403d406780ce1a449418d2f0b9a4092014c143001900462cd87330ece040a007c02900062514008800f0052000c4a189330e0a2502008c6090052004403540578472122a008c029000624cc014800303122452007c01100ae146405085a91b2e03bc68c8d39068a01f4007826f03dd003e02b80a102b615cc007415b9c92015a050c0570c8e000c0ce40578052000c49f8029000606bc49b40298052028408081ab0c8e18240088ea900ae079c28d853d10ee482c2bc835108a218dc6fb848680af00a4050810102be191c0d5815b0022000c7a381ff0a363aa46fb858280530044050810103ce) (ReplayFast.packedGroup 6 0x426432287a3059a041c86580a1016216cc750806307ca271a058c0e70c0a009c20e8e6b0aba21f42b140a1a0da1574048409b8c92023e013808e81270544738804e80f703fc000c003000101e66e78dbf0702312a03bc82108a61042037c3811d3501ae24684e680cf12347c2402f894e00ba02dc4ab005d014e1cc802e809f058c017404d884a00ba01fcb410381003e0ec800e8073006c06b4033868201da015c5f90199004e31b814e801f084c193400ba3a6121a000c00f0016004c015806f007e014c3bd80a91fd2000420b80668057003c017802b007e106400980530ef602a47a080008057004c1aa800b060e191c00683ff00a600e403384b109e21c4c38f877b1fbe0002009c0530ef6002c183805b002600341fe802b005e0e2c01980391dea019a019c05b0ef600bc87d803e8057002c0158fe9001d00ae01580670026003402d83070066326c01f403380a602c4007402b8016016c029877b07120e2c017800f0ada18e43f640138c8e002e183804f001600ac0198001009e014c3bd8013001d002e02d80330002014c005810280670c1c724804f00f200ac035809b0ef6145c2ce805b0066019c18b802f009a1bd43b48c9d095e01ec7a5803e80f71afc1c483fb0afd013638584ca80671dec04d859d00b6024c017804d00f60034019803e8127026c21280930712220c0074093a0be12bc64a800e80f7145c1c5887b1876222a026c00f009a1dec054805b07fa31ac01f806500ce1d740958ef4809b42c402d804d00f302a4007404d809a00fc25a8e65000101361ff821100ce009c3cd804c80a70c1c007807b00f21e74029407980f2024c01540798eca099c03d80a11c8207dc026405380f200bc38f870300a600ac7b3806700ca00fc09183ee80a728b4000918700a6451404d410387f600ac169877b02060c24348804e82070fec8b185c90d1101e610c80e480df0d3c20f819100f2007413185ed088a01bc0eb810880f301e431c830282031be476940ff8006023a07ec15706f103be001804e81cb000c00740df828245d206bc021041902c60b18430815b1e5401740018002042a050c0010205026e0008796811f00044e6407b80021f82033c001154d016e0008a84809f0004538404d8002297201fc001152d00ae0008ae0801f00044a3400b80022b8409d83068003003c0008003001624fc48a81f903e9003e00080030016003c01589c514d2441404781ed0b1500de20f802e805700041aa800e802b01944dc400f801e00040018015032607d40f8804c802b013c0079105000200fc0fb8003002a07d4015804c801f00dc000800f0006002c41f8a68806f064c01b80010c221d5432c800301be067c0314037801e00040c98003007e47f44dc400f805e00dc0078003032644144dc4037800200dc0fa81f10846016c2ed80370326000401f86110e9a3bfc3a78731000617fc30189c71372273c85789c880b74b440004037805e003e0058001007e184400189c514d2019454f8437001e054484a80a0801f0004308874f0016000c53489c500ca2a7c21b841b0e0613dc24c8ab90c8e2e341c58c1680030004001800b127e00040018933000200dc0fc86110e9a3bfc3a787311c92003c001818503ba018a01bc001039100ae137912a801f003c1388001801e000401580030326273a000c0030056064c4de80010f3e00ba000c02b000606040078001095e21fc03180370b2e00ac28d876d1ad2346201bc02b001e3dbc000c0030302000402d80628003427c7c381930a364614262802103e2220400080370f5215f408e8631073212142eb84a91dee0b9480a90e280b73dcc3a68eff0bbe064c00187210612062a027c00b01c900ae005800314d2003c001800b014200ac3e589c503ee013a015c00303020fc4031401580062714005c0ef015a0ce40158015063e016c03386110eaa19643a786e30e3e000c005852f0a1a0adc537405b8c221d3c38f8003021900ae05683391db9002e058801500f614b430480ad01ae002c01581010c221d3c3aa87510e3e1c0c02d85330136078418f80f1150e42548fe8151005e33042cb8da1095e3da453b405b80f600ac4b8801512d900ae30480ad00b6005403d852d0c1202b406b802b0c8e2dfc2ef80ff0f160c62015c52d0bc603f401580ff815a191c02181f7002a0c7c0f08e2e81fb02b4304805b80b61494325400b80060054005407b80f603be296802a81630054102407b835e01ea04dc5df0021002e0058a5e80f701ec11480fd013602c4017800300c6000c00786110e9e1cc40f98a98816308a407e809b001e18443a7871f066602c47ef8bba8163078405691050c221d3c0589071086e2ebc5cd82eb20764224549409b815a4414308874f0e061c7c69780670432054404d81e1005e0e243f88530811f46b4131858a802b18443a7871f00060434001808f002a24cc0c086110eaa19643a7871f015a099c8398fbd060a0dd4292837b05ea25dc286853103c20a1415985c308262522047c015015a023c88281f6811f182422380ad002a148c30887550cb21d3c38f808f001e191c88f858a811f02b403686090086192c29a81e116de1a9c15985c30b8e165c1f682610cfe3f0435c808f02f9036e252802e816f1dbc01740ad800613540018915137214b40159105015a254405b8fe50a52))) (q (q (ReplayFast.packedGroup 6 0xf2471a8d4f014a3bc4776829b088605e2026d10500061a1c8a8809101aa45f4426404181ca055c2ea81a9021d00861908056803b332c53940198042006409d400b839200060168003019a010400580ed0032005401680bf0002023c00181ab0042021c12c8083003a047c05e84e9104202b4032804d06b2014c09690f90efa36dc50b4057839e2bb40b381011cfd0136010801d0032039495086ad216d002e00580e520ed002e6fc8087005a02fc0478083002a0b2c01082590166021400e83c3013a002c1238147019a08ec08f81b5032608bc17985bb00e9002e0438021005a02fc6fc80b307860274047801504b201340668019003a15740438083059602140c481570b7625dc0b2800b03b2049403a404d887a033400c801d010e008401680bf1bf202cc1e1809d0aba0214026826f012a152c4bb404d805a00040018083003a019c059817d008301148c6402d808200b41378019003a15740268085019a25da016c02d0082472c0018915239606ca016c02d019a2082016c069002a015c020801d02ca03cc10990cf049203b40164095803a00642ae826f0b1d01a635280e500d1015e0628087004201341bc80690106006492b80cd0abe015a034c04d00d243dc00a81bb089101a60348019003a00aa034c04d019a010404380830d4a37e400a8449011e031405c83bb09d201940c681930106021400e881120d246041378274808301a406180010106025402080f8812b013403480cd0186112400190ab0002020c00e8019023e031c6fc840703560252063c0cd012a05940e982e4818701a400a889703e21a92034c06902ca03cc10980cd0ab101a601080e506b2020c00080e50d4a005407c8003011e4634066806900020394352801d0006021c010804d06f2030c08980c704863e32089c0e50f09030e03480c3078503e60a286628187020c00a90f100ca019c08989b8809b026c00c801d0c5a057c2ed815f00320074316804d03b207542b5814b256901360618015009a062400c801d0c5a085407c81de8187021c01080c2809b021c010804d018709640da404d8002057c00c801d0c5a030c026800301060074033808f0032055413783e1008221920aac2690121030e0be806925f5030682e8ee2816b12c425e81028003033406180bb0042021c0e4801504b206d422480e506b2030405a8627011e05b40b483c31a1605541098105000209220aac0bb0182021c410815500c2130a0aac021003a25cc17f809d006e055401741c98d4a070607281f1112d06ee0478408836b057c04d84d2805703940da400180560002023c0470001018e031800083671bfc0004041808200020d7c22d000106ae1ea800083532c4400041a78e2e00020d0c6af0001067e28e8000833b0e34000419b862200020cbcc1b0001064e887800083234264000418b85ee00020c4cf270001061623b8000830311cc000416d8c3600020b5c615000105a6309800082cb17e400041638bee00020afc5f50001056e2b8800082af188400041538c3a00020a7c47d0001052e19e8fa321460054805414585f2000209dc45108ad04c63398a4d02521682028c45100a104ae001808f001904a61858a4c824723dc0d2919711f5048600085f50ad240fc09e411d811e070a08ac619000104363bc92490002185c29b8df68217000474c86191d35042609380fa81a7034c07b8015132e434a083c3ff172502c604b808701320f74058406f802a23a4037410380062b0a07fc015102903ce177800081e3179c2f481a481df1d0405540e58aee0002071c4b50099035e1ff860681a300042fb84af096a11ac5a680da819b191400040b19f66019202dc04f00b502ae0278300814f000c56840a1800217d42b892a6813f027c7578904813f12f425a88f2813715d4000409592d21b62047c649000101ee1b384bd0251000600080fe80df01f40324001800203ba029c015006e014c04f805300c901ae29d844880cb00dc06d402d805a00dc79a405d812a3dd2019c6c507023a2c6b384911d0900ae0238575008e14ec113802b0bf200cc2ec80d10c8a0952019c0470a7617e401985da808f0bc43248127008e3a340138409075a0f04266404785e21cbc26e83d7102a02341c68e2680730174204402780de31e200ac02701ca00e407880148073009c03d402d803a3d1c0ea91e72301009e04785f708de009c016843b01d2191420e846f069e009c2fb802d0876000c047803908ca034c33e80f301120254041809700ca3dfc15f902309ca0ad410a8575049900e6237834f0c92107401385f7005a10ec04783e7218a411c2ba803900ca3dfc34d82b5042a39a44f282c70d5216e434f874500a605f40cd806a8073009c01680031d7200e40d38f1080730c04499402d8c92147404d864501c6107407680030bee11bc01380a1007244d47548d81022a04c4099825d0d5e072c0f68e6910820a241428f83236e223c92b82a3078a0bfc0b5805b01620fcc35a80cd008e00b46c18d751aaa361c2778324808f011c05588b71dc100b601684911ba63bbc75f8e531c6635dc0538299095903363608c90816311bc7c640a18812107404785f708de0be4074846702663e3204dc0ed0391023e047822b0bee11bc013841d0e35023e1aa85f70a324bea031c577221d009e001808f08de009c20e809b05de) (ReplayFast.packedGroup 6 0x2a9454f836b036d013e0478043009e001c000801f030a03c4001800d097201841b38f6480c3000c0168d02809f010c027808f0196001c000801f030a000c54484030aca2a5200fc003019e023c001800d00c6010c030804f000e06c400f84f30e261bc403380d708722bf2033c4391601018e0308043000e17ac185812b0362007c4244061811e013c02fc4830001017604780f480a710fc000404f800600040a7924880870334021404b82061024083810a8087010c047800100062b3402580cf029e061454c833b1551012e287810300062b7c1ff852f116a1b5a021c0070006033456a40318002006600a81850145001e09580cd000600c41ff8007122a24cc498894906c617ac4a1830b1165001e04d80cd011e04ac01883ff021601dc7f3803b1d52000c00c809b019a023c095803107fe042c03b8003000e29cc6658e80800f000401d810b00860334001804f0126012c0cf81851512001c554404b89be0002021c06d194a03d41b04031811e04ac01d80cd000625140de8a6f15be17ac185803107da01dc22d80aa8063000c4e589450062000201dc0030812050c08540319eb60cfc8e8402f81ea0e1a00cc9b912a2006429081e301c202fc02f401f81c60342009c001029e1024471810a801f040c1fb859d180d000600080cd001e042c0478fe7005e43c40c891930006004c7448e9d003e307c1b38bdc803f12e455240138002003c0858191005e464c0478c0100622f32000c0cd001e042c0478fe7005e43c400f81910002000c0218013034a36ac74e803b0972003201dc04b1825004e007810b032200bc8c980130062014a009c00f0216023c0c880010b3a3a84009803b11f9014e06680031551010e021808f0322003c08584091d52000c01781ab019a3f9c878919302ca014c02e92810016084c208802505be0f7c05887e7061202d485a8aa880bb000c029800f0216064401791931d120d9c5444053819a003c085808f1fce00bc8788191034a014c0658fe11769014e0178191034a010c047800f021610247548003035603347f390f12502002c20880b1016a3a72025cd5706623f12017c191005e010e066808f001e042c03b80011b560cb473e403186ce3a22007c003011e0034066800307fe2b7c1ff8031001e0c2c0de403f83d20ffc60f830b1655003e0478003032200b401f8163006206440668e7d08a603f406681910062114c7dc90d10642003c156404180ba35f201fc0010322205401883ed003e03347448f7d1d3e091411f82331bd20f4c01281cd0c4e408c0938377007e3ee447e403f819a025c1f58453024a3a7473e8d2908861dd2018c193032201040258233004a00c40b2803f022208fc122801f05920fb400080cd102a36ac0578053079239646f483d3051e0e142d98fcf2332010c2ae816119ba061c3a283971d39014e0578031059239546f1828f070a3f3c8cc8cd90e8a3a141e38161030604cc691404b9efa2054744403f8082023c0c88003035602348ea803e80830644017c2cd002a000c07b8015003e0db408b819b1c4e04ba000c01f005e00040b2840a800300040b1802f003e102a000c0cd0002114c73e80990322007c01786a5043e009414c80312056023c6e28127252e0f1404b8815024a3a246948b3d0416063c004900d0d920584077830f08024304346810a805f00040478dc501da4a5a016c00d07fe2b42000c041000206440858141007d00060178191000200540b1808f2086070c865810b00960b340168233007f31d41c084e51d1100b61718139007e00b40e1801f007e02041af404b8002023c5a08191002a11040e4821f0d3a033402681c302ea35b46948b3d1ffd0006000801f000648d2000c11d011e000c00090cb0355000602580cd220e342c020819105ae007c03080010176014c21e80db00fe162c22e4061a20e342c5a0821d016e408c029c7f9018202d40b3404b803e0334001811d220a023c038804b009b2084140404b82ea0c02020c08f208500be047802f1b8a410c01781a103223e4c224402f82ae062c066808f032600bc020819106020bfc0ca806101be09ea020c3211042114c7e88199074605dc0d6402f82ae17540c9808f019a00bc02083211042114c7e887b31e9901060c9801f0322043c17f830100c2065419a824b1206012a017c02f02ae17540c98191019a157c157814104a100be0478dc503222d040c98f1f00061e4405d8281043a0c044dc401f81ca41dc0c8806300821b540d0808f005e0c045ac801f00a63f9c85081950099007e07281a100c6055c020802f06022d6417f8191220a41dc36a85d503520334155815d0c4e16cc4808d7d003e03542c180730342023c0668b3d1dda046406e8af680a700bc07281910342055c02091050baa06a429e9077011e014c02b8551038a02ec0354057812222245ea405381ca018c0ab8041005e0c0483b85d5035214f406680530132096c774858c80a703940d0806302ae0104017830116b241dc0c886d50baa06a404780cd09d201341049121082101360d08815011e3b4c59e80ea805f010407281a100c6033401781a316b22042017c0e502ae175429e81a10322205404780cd00c601dc03588212046049c08581a908a63ee409a804120ee1b542eb804d005e0c14408907f158e05fc2c6833f200a3ebc1df80c91da6)) (q (ReplayFast.packedGroup 6 0x5c0108011001e1ab413982fe80230f0c7748300801f004c00480072046002c8ea8005019a208400c801b0d2e0a2c001808f06b2494c1a18056800f00540028013001245ac0038023004e0004015800f12d2023c471801120f200b2008c011002a000c00280cd011e004c09a87410ff200dc46b925320f2016a008c015000a45ac047807d0022238c474802d819a023c009801500ca027c7714011800e008c0098968801f00ac0028015002600248b5800700460334047834f001e0f5c037874708a625a486c809f0d563b12007c0150056023c7548013069e00140138001001245ac0038023019a007c03c84d30b1644e4453800f0cba05cc6fb85e912d21434290852f0a2a1b9c25b801111ad00ae01380150046023c00f803909a6023c2048ea900260d3c06680151fce43c401183bb2272019406a81fa804f00540028013001245ac0038023019a023c22483ed00ee3f9c20490f1077625a403281fb1d82027c0a886ab1ce2048a003c023011e004c00a8007001203d479e84488003008c00a878306a6069c0004025845e0002011c16d0001007e0b5800080370904000401984760002003c09b000d005e0af8294800f001c009c1530001001e00081450026000c04781c32196001c0bd80e7002e006401a8d5b0ee10066009815f000e39241a79228802f057c04781c3002605ec0668dc521961a6c5a080070b72427419e80168027001c724800300ba023c0668005009a004c736835c802f00040af8df70ace356c13b4013811e2d040e18f5b067e000c04790cb002e46b4736808f2196057c00980f6802f00040af82351ab63ec4009c051249a37da004c1450001001e000808f000e051407a400780063b9404789cb07fe270a002c0f3000303340478005000e00240098007000a135c00280070436005c04d8009049e477c000801b00323fac16e9105196e14843bb90e301b211646ad89030241006e00280030112046c0ce8070803300140b282de802f0014000839d089e1c52009c09b008d0026003800102920024002800323aa004c00a8070802716c4002400f91322602004c00502ca000428c815b10ee08944ea80a0800f003c004800718f100260008009030a005400184d900020064004400f800200240078459030a000c2728dc50036033a007c00900260e040858017001e00040018293003700f40008185000604342174017801200040c281588027000408a8e8c801f00040c28005074a3f2a004c005000200240078115008d003e0138009801e042c004852d000a05940018105003e01c40118055002e006c02c91d5204200ca007c0090a5a001400184091d5201c2004c0010012003c241801307fe042c1aa840880270004241800900260d540254013804a004c1b380a68027009400784b90026000400281650362487c745845f1b49004e000848300120d54009400f8002120c004802d0012003c07281ae804b00240128003153900960018aa9034a0004078805f004a06c4015802d0b662f5c2d288351b622d440e1845f015900b600280e502ca000495886ac805700041ff859d02160a34226868d1b6100960d288f707fe1674085844d0d1a0394753400980121e34002800300e100260028003001221cc0384009801200140b28003020a007c0118071002e006c03f8089011602348ea883320423fbc0e3807a804700042418005000602dc02a8070803f001400181b900e10026002800310d201c2002c001022a0014000801f08b2060400480231fce1bca011c0050002007c0c2867c803f0004002813722d60012004c005000204fc00180d2800f045400040058056001c047800502be1464004840906a23aa40e84009800e023c00f8441000a002403e802b0142367c68c81f902dd002600380e5000a00ac00f8441037e0282002c0070056007c072808f000200c40938023046e08940a6802d001211340858041004a00fc1e58004805b110440a40098062008c0228001000e00ac0a68225046e049c0fc801f01ca023c012803b021600fc1e58041000b00b41b38e811a4636740048004805b023c001802c808300ac0118225011e001c07280cd0006114c7dc8f9b005900fe00f8441000e0394066808f007e04d4751403f800e00ac0118225003e110407280cd011e010c0208f9b007e3a02021c00701ca3a8a01dc0cd00063f9c7d9868d1a322542011c00701ca00ec3798007005607e4072808f089a008a01dc007005607e400f844101ca05c416b890304a100c600f84410002023c02984828057001c072887720ee0a841c7800701ca21dc83b82a1004f05240004023868e1e4200fc001087e001c00f851902be023c00180232372042c2048ea91bee00aa011c00701ca146443b81f102be023c02483511d52314200fc007003e069401881f90006271a00fc01f0076001c07280cd011e000400a8163030a07040258351004600c4021804f055a08842da80991682113407e802708e9013e06682510abe240c1bc8f9a8087033434b9023044a194c3138f9a8063001c0728015038200040c2844a8047001c07281f911b9007e003808f0002000c01d8185004600c44e5801f0019008e00380e5019a167475381af0c4e065c28d80230f6a201201dc007011e000c54e89bf1272007e054803a800f000400180070086007c0c2804f034a) (q (ReplayFast.packedGroup 3 0x23c00080cd0006001c0848003001a0014008801d0612002c0559039001e2b7a008c00102522a62007c00500060c2400e80ab001600341ff8001001a13d4098871320662a62005c1b10019001e0008127000a0334003804d0006002c007838701f5003e0008003024e0ae2003c0030016049c00780110026001c75d4011800200a40549234801f0004084400b80060b9c0478001001a0ffc36b87130de210e44de4007800200bc20440018012001c0008f130015000600480070d2e005407f87d1000203a2005c0070032006c00486970516009400a8005002645ac01180cd011e007c8118085010e2084403800b027a) (ReplayFast.packedGroup 0 0x48003019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32403 : (runProg 6 (evenMask 217) (s32403,get4 s32403 0) p32403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h74 h84 h89 h96 h98 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s32403 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4407 u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5267 u22 22),Z917,Z917⟩,⟨(R u36 Z2048 36),(R Z5844 u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3058 121),(R Z7561 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4707,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5369 u26 26),Z1114,Z1114⟩,⟨(R Z2289 u100 100),(R Z6852 u44 44),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3422,(R (R Z7739 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z497,Z4882,Z497,Z497⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5470 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u128 Z2490 128),(R Z7192 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3733⟩,⟨⟨(R u7 Z707 7),(R Z5022 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),(R Z5729 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7386 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3986 u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4571,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z5286 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2117 121),Z5868,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3121 u122 122),Z7599,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4747 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5385 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R (R Z6879 u44 44) u52 52),Z2336,Z2336⟩,⟨Z3472,(R (R Z7765 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨Z543,(R (R Z4929 u14 14) u22 22),Z543,Z543⟩,⟨(R Z1601 u96 96),Z5494,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2544 121),(R Z7248 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R Z5046 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1914,Z5762,Z1914,Z1914⟩,⟨Z2833,Z7439,Z2833,Z2833⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4618,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1013 84),(R Z5309 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2189,(R Z6783 u28 28),Z2189,Z2189⟩,⟨Z3257,(R (R Z7650 u28 28) u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),(R Z4788 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R Z5401 u26 26),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2417,Z6941,Z2417,Z2417⟩,⟨Z3547,(R (R Z7792 u44 44) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u74 Z583 74),(R (R Z4947 u14 14) u26 26),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5546 u29 29),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2629,(R Z7279 u44 44),Z2629,Z2629⟩,Z3829⟩,⟨⟨(R Z805 u96 96),(R (R Z5200 u22 22) u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1963 98),Z5790,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7474,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4283 u26 26)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4663 u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1053,(R (R Z5330 u26 26) u29 29),Z1053,Z1053⟩,⟨Z2236,Z6823,Z2236,Z2236⟩,⟨Z3352,Z7704,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z469 74),(R Z4825 u29 29),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1390 u89 89),(R Z5417 u26 26),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2448,(R Z7000 u28 28),Z2448,Z2448⟩,⟨Z3656,(R Z7839 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z632,(R (R Z4973 u14 14) u29 29),Z632,Z632⟩,⟨(R u36 Z1766 36),(R (R Z5574 u29 29) u120 120),(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨Z2658,Z7338,Z2658,Z2658⟩,Z3880⟩,⟨⟨Z864,(R (R Z5219 u22 22) u120 120),Z864,Z864⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4308 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4419 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z5271 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5848,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3071,Z7572,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R Z4722 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5373 u26 26),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2293 u100 100),Z6863,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3428,(R (R Z7750 u28 28) u44 44),Z3428,Z3428⟩⟩,⟨⟨Z515,(R Z4891 u120 120),Z515,Z515⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u128 Z2500 128),Z7209,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3739⟩,⟨⟨(R u7 Z716 7),(R Z5029 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨Z2761,(R (R Z7393 u44 44) u52 52),Z2761,Z2761⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R Z5291 u22 22),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2125 121),(R Z6721 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7614 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4768 u22 22) u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5389 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6907 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z7776,Z3498,Z3498⟩⟩,⟨⟨Z551,(R (R Z4933 u14 14) u22 22),Z551,Z551⟩,⟨Z1605,Z5499,Z1605,Z1605⟩,⟨(R u121 Z2551 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3786⟩,⟨⟨Z754,(R Z5050 u14 14),Z754,Z754⟩,⟨Z1922,Z5774,Z1922,Z1922⟩,⟨Z2862,(R Z7448 u28 28),Z2862,Z2862⟩,(R Z4213 u22 22)⟩⟩,⟨⟨⟨Z194,Z4631,Z194,Z194⟩,⟨(R u84 Z1017 84),(R (R Z5313 u26 26) u29 29),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2212 u44 44),Z6790,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7673,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z387,(R Z4792 u26 26),Z387,Z387⟩,⟨Z1341,(R (R Z5405 u26 26) u120 120),Z1341,Z1341⟩,⟨Z2428,(R Z6967 u44 44),Z2428,Z2428⟩,⟨Z3609,Z7818,Z3609,Z3609⟩⟩,⟨⟨(R u74 Z587 74),(R (R Z4951 u14 14) u26 26),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u65 Z1701 65),(R Z5550 u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7283 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3835⟩,⟨⟨(R Z810 u96 96),(R (R Z5204 u22 22) u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1984 7),Z5795,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7478,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4291 u26 26)⟩⟩,⟨⟨⟨Z288,Z4676,Z288,Z288⟩,⟨Z1060,(R (R Z5334 u26 26) u29 29),Z1060,Z1060⟩,⟨Z2240,Z6836,Z2240,Z2240⟩,⟨Z3359,(R Z7719 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z476 74),Z4862,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1423,(R Z5424 u29 29),Z1423,Z1423⟩,⟨Z2452,(R Z7018 u44 44),Z2452,Z2452⟩,⟨Z3674,(R Z7846 u52 52),Z3674,Z3674⟩⟩,⟨⟨Z644,(R (R Z4978 u14 14) u29 29),Z644,Z644⟩,⟨Z1776,(R Z5580 u29 29),Z1776,Z1776⟩,⟨Z2662,(R Z7356 u28 28),Z2662,Z2662⟩,Z3884⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5226 u22 22) u29 29),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u71 Z2022 71),Z5827,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R (R Z7527 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4535,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R Z5275 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5854 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4734 u14 14) u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5377 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,(R Z6870 u44 44),Z2310,Z2310⟩,⟨Z3441,(R (R Z7755 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨Z522,(R Z4901 u120 120),Z522,Z522⟩,⟨Z1590,Z5480,Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z7221,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3758⟩,⟨⟨(R u7 Z723 7),(R Z5038 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,(R Z5750 u120 120),Z1899,Z1899⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7413 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4595,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5296 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨(R u128 Z3243 128),(R Z7623 u44 44),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4776 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5393 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,⟨Z3505,(R Z7780 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4937 u14 14) u26 26),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5505,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7260,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩,⟨⟨(R u32 Z777 32),(R (R Z5054 u14 14) u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5780 u120 120),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2866,(R Z7452 u28 28),Z2866,Z2866⟩,(R Z4239 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4642,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5319 u26 26),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨Z3321,Z7677,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4796 u26 26) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1363 u28 28),(R (R Z5409 u26 26) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2434,(R Z6978 u44 44),Z2434,Z2434⟩,⟨Z3619,(R Z7827 u44 44),Z3619,Z3619⟩⟩,⟨⟨Z599,(R Z4960 u14 14),Z599,Z599⟩,⟨(R u98 Z1744 98),(R (R Z5556 u29 29) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2645,(R Z7292 u52 52),Z2645,Z2645⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R (R Z5208 u22 22) u29 29),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),(R Z5804 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7482,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4298 u26 26)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4691,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1070,(R (R Z5338 u26 26) u29 29),Z1070,Z1070⟩,⟨Z2272,(R Z6842 u28 28),Z2272,Z2272⟩,⟨Z3376,(R Z7727 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z485 74),Z4868,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1430,(R Z5429 u29 29),Z1430,Z1430⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7025 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3708,(R (R Z7851 u44 44) u52 52),Z3708,Z3708⟩⟩,⟨⟨Z650,(R Z5012 u14 14),Z650,Z650⟩,⟨Z1791,(R (R Z5584 u29 29) u120 120),Z1791,Z1791⟩,⟨Z2694,Z7364,Z2694,Z2694⟩,Z3935⟩,⟨⟨(R u84 Z894 84),(R (R Z5231 u22 22) u29 29),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2032,Z5834,Z2032,Z2032⟩,⟨(R u57 Z3034 57),Z7534,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4551,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z5279 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2089 57),(R Z5861 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3114 128),(R (R Z7593 u28 28) u44 44),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4742 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5381 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6874 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,(R (R Z7759 u28 28) u44 44),Z3447,Z3447⟩⟩,⟨⟨Z535,(R (R (R Z4923 u14 14) u22 22) u29 29),Z535,Z535⟩,⟨Z1595,Z5487,Z1595,Z1595⟩,⟨(R u121 Z2535 121),Z7232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨(R u71 Z739 71),(R Z5042 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1905,Z5756,Z1905,Z1905⟩,⟨Z2826,(R Z7419 u44 44),Z2826,Z2826⟩,(R (R Z4059 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4607,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5302 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R (R Z2162 u10 10) u34 34) u44 44) u46 46) u58 58),(R Z6769 u28 28),(R (R (R (R (R Z2162 u10 10) u34 34) u44 44) u46 46) u58 58),(R (R (R (R (R Z2162 u10 10) u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3247 128),Z7637,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4782 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5397 u26 26),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2407,(R Z6930 u52 52),Z2407,Z2407⟩,⟨Z3522,Z7784,Z3522,Z3522⟩⟩,⟨⟨Z577,(R (R Z4943 u14 14) u26 26),Z577,Z577⟩,⟨(R u1 Z1674 1),(R Z5533 u29 29),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2596 98),(R Z7274 u44 44),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3823⟩,⟨⟨Z795,(R (R (R Z5194 u22 22) u26 26) u29 29),Z795,Z795⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5784,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R Z2875 u120 120),Z7468,(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4654,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u22 22),(R Z5323 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2224,Z6813,Z2224,Z2224⟩,⟨Z3335,(R (R Z7693 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,(R Z5413 u26 26),Z1374,Z1374⟩,⟨Z2441,(R Z6994 u28 28),Z2441,Z2441⟩,⟨Z3645,(R Z7833 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R Z625 u29 29),(R Z4964 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R Z5567 u29 29),(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨Z2652,(R Z7322 u28 28),Z2652,Z2652⟩,Z3864⟩,⟨⟨(R u65 Z849 65),(R Z5214 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2007 71),Z5813,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4303 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4699 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1075,(R Z5365 u26 26),Z1075,Z1075⟩,⟨Z2280,(R (R Z6846 u28 28) u52 52),Z2280,Z2280⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R Z491 u66 66) 74),Z4874,(R u74 (R Z491 u66 66) 74),(R u74 (R Z491 u66 66) 74)⟩,⟨(R u84 Z1440 84),Z5464,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u128 Z2486 128),(R (R Z7032 u44 44) u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3715⟩,⟨⟨(R u74 Z683 74),(R Z5017 u14 14),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1814 u100 100),Z5713,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7377,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3959⟩,⟨⟨(R u84 Z903 84),(R Z5260 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z2041 36),Z5839,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3048 121),Z7552,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4392 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4411 u29 29) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R Z5268 u22 22),Z932,Z932⟩,⟨(R u36 Z2049 36),Z5845,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3059 121),(R (R Z7562 u44 44) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4710 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R (R Z5370 u26 26) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2290 u100 100),Z6853,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3424,(R Z7740 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z499,(R Z4886 u120 120),Z499,Z499⟩,⟨(R (R Z1497 u94 94) u125 125),Z5472,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u128 Z2497 128),Z7196,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3735⟩,⟨⟨(R u7 Z710 7),(R Z5023 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z5732,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7388 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3990⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4574,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z998 84),(R Z5288 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2119 121),(R Z5869 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7603 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4748 u14 14) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5386 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2339,(R Z6880 u44 44),Z2339,Z2339⟩,⟨Z3488,(R (R Z7766 u28 28) u52 52),Z3488,Z3488⟩⟩,⟨⟨Z544,(R (R Z4930 u14 14) u22 22),Z544,Z544⟩,⟨(R Z1602 u96 96),Z5495,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2547 121),(R Z7250 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨(R u71 Z748 71),(R Z5047 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1919,Z5764,Z1919,Z1919⟩,⟨Z2834,(R Z7444 u28 28),Z2834,Z2834⟩,(R (R Z4110 u14 14) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1014 84),(R (R Z5310 u22 22) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R Z3263 u125 125),Z7654,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4789 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5402 u26 26),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2420,(R Z6942 u44 44),Z2420,Z2420⟩,⟨Z3560,(R Z7793 u44 44),Z3560,Z3560⟩⟩,⟨⟨(R u74 Z584 74),(R (R Z4948 u14 14) u26 26),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5547 u29 29),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2632,Z7280,Z2632,Z2632⟩,Z3830⟩,⟨⟨(R Z807 u96 96),(R (R Z5201 u22 22) u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5792,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7475 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z4666,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1054,(R (R Z5331 u26 26) u29 29),Z1054,Z1054⟩,⟨Z2237,Z6830,Z2237,Z2237⟩,⟨Z3353,Z7712,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z470 74),Z4852,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1391 u89 89),(R Z5420 u29 29),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2449,Z7003,Z2449,Z2449⟩,⟨Z3661,(R Z7843 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z635,(R (R Z4975 u14 14) u29 29),Z635,Z635⟩,⟨(R u36 Z1768 36),(R Z5575 u29 29),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2659,(R Z7341 u52 52),Z2659,Z2659⟩,Z3881⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5220 u22 22),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2018 71),(R Z5820 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z7524 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4311 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4420 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R Z5272 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2078 u100 100),(R Z5850 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7578 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4726 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5374 u26 26),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2294 u100 100),(R Z6865 u44 44),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3436,(R Z7751 u28 28),Z3436,Z3436⟩⟩,⟨⟨Z517,Z4892,Z517,Z517⟩,⟨(R u32 Z1560 32),Z5477,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2502 u110 110),Z7210,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3754⟩,⟨⟨(R u7 Z719 7),(R Z5032 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5740 u120 120),Z1879,Z1879⟩,⟨Z2764,Z7405,Z2764,Z2764⟩,Z4022⟩⟩,⟨⟨⟨Z88,Z4586,Z88,Z88⟩,⟨(R u84 Z1002 84),(R Z5292 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2126 121),Z6725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7619 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4770 u22 22) u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5390 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6911,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,Z7777,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z4934 u14 14) u22 22) u120 120),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5500 u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2556,(R Z7254 u28 28),Z2556,Z2556⟩,Z3787⟩,⟨⟨Z758,(R (R Z5051 u14 14) u120 120),Z758,Z758⟩,⟨Z1923,(R Z5776 u120 120),Z1923,Z1923⟩,⟨Z2863,(R (R Z7449 u28 28) u44 44),Z2863,Z2863⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5316 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2213 u44 44),(R Z6791 u52 52),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R Z7674 u44 44),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4793 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5406 u26 26),Z1355,Z1355⟩,⟨Z2429,(R Z6969 u52 52),Z2429,Z2429⟩,⟨Z3610,Z7820,Z3610,Z3610⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z4952 u14 14) u29 29),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R u65 Z1703 65),(R Z5553 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,Z7284,Z2640,Z2640⟩,Z3854⟩,⟨⟨Z811,(R (R (R Z5205 u22 22) u26 26) u120 120),Z811,Z811⟩,⟨(R u7 Z1986 7),Z5796,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2940 57),(R Z7479 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4292 u26 26)⟩⟩,⟨⟨⟨Z289,Z4679,Z289,Z289⟩,⟨Z1062,(R (R Z5335 u26 26) u29 29),Z1062,Z1062⟩,⟨Z2241,Z6838,Z2241,Z2241⟩,⟨Z3372,Z7720,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z478 74),Z4863,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1424,(R Z5425 u29 29),Z1424,Z1424⟩,⟨Z2453,Z7022,Z2453,Z2453⟩,⟨Z3675,(R Z7848 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z646,(R Z5006 u14 14),Z646,Z646⟩,⟨Z1777,(R (R Z5581 u29 29) u120 120),Z1777,Z1777⟩,⟨Z2663,(R Z7357 u28 28),Z2663,Z2663⟩,Z3885⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R Z5228 u22 22) u29 29),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2023 71),Z5828,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z7528 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4539,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),(R Z5276 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5856,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u128 Z3102 128),(R Z7590 u28 28),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4735 u14 14) u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5378 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6871,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,(R Z7756 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z525,Z4903,Z525,Z525⟩,⟨Z1591,Z5482,Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z7222,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3759⟩,⟨⟨(R u7 Z725 7),(R (R Z5039 u14 14) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,(R Z5751 u120 120),Z1900,Z1900⟩,⟨(R (R Z2770 u118 118) u125 125),Z7416,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4600,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5298 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6758,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3244 128),(R Z7627 u44 44),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4778 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5394 u26 26) u120 120),Z1182,Z1182⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,⟨Z3517,Z7781,Z3517,Z3517⟩⟩,⟨⟨(R u74 Z574 74),(R (R (R Z4938 u14 14) u26 26) u29 29),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5506 u120 120),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7261 u44 44),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R Z780 u14 14),(R (R Z5055 u14 14) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1947 u34 34) u54 54),Z5781,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R Z2872 u120 120),Z7455,(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4240 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4646,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5320 u26 26),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2221,(R Z6808 u28 28),Z2221,Z2221⟩,⟨Z3325,(R Z7682 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4797 u26 26),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1364 u28 28),(R Z5410 u26 26),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2438,Z6986,Z2438,Z2438⟩,⟨Z3620,(R (R Z7828 u44 44) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4961 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u98 Z1746 98),(R Z5558 u29 29),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2647,Z7301,Z2647,Z2647⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5211 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),Z5807,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7483 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4299 u26 26)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4692,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1072,(R (R Z5339 u26 26) u29 29),Z1072,Z1072⟩,⟨Z2274,(R Z6843 u28 28),Z2274,Z2274⟩,⟨Z3378,(R (R Z7728 u44 44) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),Z4869,(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u84 Z1434 84),Z5459,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7026,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3710,(R Z7852 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z651,(R Z5014 u14 14),Z651,Z651⟩,⟨Z1802,(R (R Z5585 u29 29) u120 120),Z1802,Z1802⟩,⟨(R u84 Z2696 84),Z7365,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3939⟩,⟨⟨Z897,(R (R (R Z5232 u22 22) u29 29) u120 120),Z897,Z897⟩,⟨Z2033,(R Z5836 u120 120),Z2033,Z2033⟩,⟨(R u121 Z3045 121),Z7538,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4379 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4558,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R Z5281 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2095 57),Z5864,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3115 128),(R Z7594 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4743 u14 14),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5382 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2321 u61 61),Z6875,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,(R (R Z7761 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z538,(R (R Z4926 u14 14) u22 22),Z538,Z538⟩,⟨Z1597,Z5489,Z1597,Z1597⟩,⟨(R u121 Z2538 121),Z7242,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z5043 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1908,Z5757,Z1908,Z1908⟩,⟨Z2827,Z7428,Z2827,Z2827⟩,(R (R Z4060 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4610 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5304 u22 22) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z2164 98),Z6773,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3254,(R Z7646 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z365 71),(R Z4783 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5398 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2412,Z6931,Z2412,Z2412⟩,⟨Z3524,(R Z7787 u44 44),Z3524,Z3524⟩⟩,⟨⟨Z578,(R (R Z4944 u14 14) u26 26),Z578,Z578⟩,⟨(R u1 Z1675 1),(R Z5537 u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u98 Z2602 98),Z7275,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3826⟩,⟨⟨Z797,(R (R Z5197 u22 22) u26 26),Z797,Z797⟩,⟨(R u98 Z1951 98),Z5785,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2876 u120 120),(R Z7470 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4272 u26 26)⟩⟩,⟨⟨⟨Z247,Z4655,Z247,Z247⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5324 u26 26) u120 120),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2226,(R Z6814 u44 44),Z2226,Z2226⟩,⟨Z3337,(R Z7694 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R Z4810 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5414 u26 26),Z1377,Z1377⟩,⟨Z2443,(R Z6995 u28 28),Z2443,Z2443⟩,⟨Z3647,Z7834,Z3647,Z3647⟩⟩,⟨⟨Z628,(R (R Z4969 u14 14) u29 29),Z628,Z628⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R Z5569 u29 29) u120 120),(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨Z2655,Z7326,Z2655,Z2655⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R Z5215 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),(R Z5814 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7495,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R (R Z4304 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4702,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5366 u26 26),Z1103,Z1103⟩,⟨Z2281,(R Z6847 u28 28),Z2281,Z2281⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u74 (R Z492 u66 66) 74),Z4875,(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R Z1443 u96 96),Z5467,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2487,Z7035,Z2487,Z2487⟩,Z3716⟩,⟨⟨(R u74 Z689 74),(R (R Z5018 u14 14) u120 120),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1815 u100 100),Z5715,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,Z7383,Z2719,Z2719⟩,(R Z3963 u120 120)⟩,⟨⟨(R u84 Z905 84),(R Z5261 u22 22),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z2042 36),(R Z5840 u120 120),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3055 121),(R Z7555 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4396 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4414 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5269 u22 22),Z935,Z935⟩,⟨Z2058,Z5846,Z2058,Z2058⟩,⟨(R u121 Z3060 121),(R Z7566 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4711 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5371 u26 26),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2291,(R Z6854 u52 52),Z2291,Z2291⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z503,Z4888,Z503,Z503⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5474,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2498,Z7197,Z2498,Z2498⟩,Z3737⟩,⟨⟨(R u7 Z713 7),(R Z5025 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z5736,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7390 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3996 u29 29)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4578 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R (R Z5289 u22 22) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2121 121),Z5871,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3231,Z7604,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z338 7),(R Z4749 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5387 u26 26) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6881 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,(R Z7767 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z545,(R (R Z4931 u14 14) u22 22),Z545,Z545⟩,⟨(R Z1603 u96 96),(R Z5496 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2548 121),(R Z7251 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨(R u71 Z749 71),(R (R Z5048 u14 14) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1920,Z5768,Z1920,Z1920⟩,⟨Z2836,(R Z7446 u28 28),Z2836,Z2836⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4623,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1015 84),(R (R Z5311 u22 22) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2209,Z6788,Z2209,Z2209⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7656 u44 44),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4790 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u74 Z1328 74),(R Z5403 u26 26),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2423,(R Z6961 u28 28),Z2423,Z2423⟩,⟨Z3572,(R Z7794 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u74 Z585 74),(R (R (R Z4949 u14 14) u26 26) u120 120),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u65 Z1698 65),(R (R Z5548 u29 29) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R Z7281 u52 52),Z2633,Z2633⟩,Z3831⟩,⟨⟨(R Z808 u96 96),(R (R Z5202 u22 22) u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1977,(R Z5793 u120 120),Z1977,Z1977⟩,⟨(R (R Z2903 u52 52) u64 64),Z7476,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z4670,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1056,(R (R Z5332 u26 26) u29 29),Z1056,Z1056⟩,⟨Z2238,Z6833,Z2238,Z2238⟩,⟨Z3355,(R Z7714 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z472 74),(R Z4856 u120 120),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1393 u89 89),(R Z5421 u29 29),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2450,(R Z7005 u44 44),Z2450,Z2450⟩,⟨Z3671,(R (R Z7844 u44 44) u52 52),Z3671,Z3671⟩⟩,⟨⟨Z638,(R (R (R Z4976 u14 14) u29 29) u120 120),Z638,Z638⟩,⟨(R u36 Z1771 36),(R Z5576 u29 29),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2660,Z7347,Z2660,Z2660⟩,Z3882⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5221 u22 22),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2019 71),Z5824,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7525 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4523,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5273 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5851 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7582,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4727 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5375 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3437,(R (R Z7752 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨Z518,Z4893,Z518,Z518⟩,⟨(R u32 Z1563 32),(R Z5478 u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2507,(R Z7211 u44 44),Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z5036 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,Z5742,Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),Z7406,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4587,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5294 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2128 121),(R Z6727 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7620,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4773 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5391 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2347 u125 125),(R Z6913 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,(R Z7778 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z4935 u14 14) u22 22),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5502,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2560,(R (R Z7255 u28 28) u52 52),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u32 Z775 32),(R Z5052 u14 14),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨Z2864,(R Z7450 u28 28),Z2864,Z2864⟩,(R Z4222 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4638 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5317 u26 26),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2217,Z6792,Z2217,Z2217⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z401 1),(R Z4794 u26 26),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z5407 u26 26),Z1358,Z1358⟩,⟨Z2431,(R Z6972 u28 28),Z2431,Z2431⟩,⟨Z3611,(R Z7823 u44 44),Z3611,Z3611⟩⟩,⟨⟨Z590,(R Z4956 u14 14),Z590,Z590⟩,⟨(R u65 Z1704 65),(R Z5554 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,(R Z7287 u44 44),Z2642,Z2642⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R (R Z5206 u22 22) u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),(R Z5799 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7480,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4295 u26 26)⟩⟩,⟨⟨⟨Z293,(R Z4683 u120 120),Z293,Z293⟩,⟨Z1064,(R (R Z5336 u26 26) u29 29),Z1064,Z1064⟩,⟨Z2269,(R Z6839 u28 28),Z2269,Z2269⟩,⟨Z3373,(R Z7721 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z479 74),Z4864,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u84 Z1428 84),(R Z5426 u29 29),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,(R Z7023 u44 44),Z2454,Z2454⟩,⟨Z3677,(R (R Z7849 u44 44) u52 52),Z3677,Z3677⟩⟩,⟨⟨Z647,(R Z5008 u14 14),Z647,Z647⟩,⟨Z1779,(R Z5582 u29 29),Z1779,Z1779⟩,⟨Z2664,(R (R Z7358 u28 28) u44 44),Z2664,Z2664⟩,Z3915⟩,⟨⟨(R u84 Z891 84),(R (R Z5229 u22 22) u29 29),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4542 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),(R Z5277 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2083,(R Z5857 u120 120),Z2083,Z2083⟩,⟨(R u128 Z3104 128),(R Z7591 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4737 u14 14) u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5379 u26 26) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6872 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7757 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z526,(R (R (R Z4921 u14 14) u22 22) u26 26),Z526,Z526⟩,⟨Z1592,(R Z5485 u120 120),Z1592,Z1592⟩,⟨(R u57 Z2516 57),(R Z7223 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3760⟩,⟨⟨(R u71 Z733 71),(R Z5040 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,Z5753,Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z7417,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5300 u22 22) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z6760 u44 44),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3245 128),(R (R Z7628 u44 44) u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4780 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1191 32),(R Z5395 u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2404,Z6927,Z2404,Z2404⟩,⟨Z3519,Z7782,Z3519,Z3519⟩⟩,⟨⟨(R u74 Z575 74),(R (R Z4941 u14 14) u26 26),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7263 u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z785,(R Z5056 u14 14),Z785,Z785⟩,⟨(R (R Z1948 u46 46) u54 54),Z5782,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2873 u120 120),Z7456,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4647,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z5321 u26 26),Z1023,Z1023⟩,⟨Z2222,Z6809,Z2222,Z2222⟩,⟨Z3326,(R Z7690 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4798 u26 26),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1372,(R Z5411 u26 26),Z1372,Z1372⟩,⟨Z2439,(R Z6988 u44 44),Z2439,Z2439⟩,⟨Z3642,(R Z7829 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R Z621 u14 14),(R Z4962 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u98 Z1755 98),(R Z5565 u29 29),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2649,(R Z7303 u44 44),Z2649,Z2649⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5212 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z5810,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z7484 u44 44) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4695,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1073,(R Z5363 u26 26),Z1073,Z1073⟩,⟨Z2275,(R (R Z6844 u28 28) u44 44),Z2275,Z2275⟩,⟨Z3382,(R Z7729 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z4870,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,⟨(R u84 Z1435 84),(R Z5461 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7027 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u74 Z679 74),(R Z5015 u14 14),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1805,(R Z5586 u29 29),Z1805,Z1805⟩,⟨(R u84 Z2701 84),(R Z7366 u44 44),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3943⟩,⟨⟨Z899,(R (R Z5233 u22 22) u29 29),Z899,Z899⟩,⟨(R u36 Z2035 36),Z5837,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3046 121),(R Z7548 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4387 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5283 u22 22),Z958,Z958⟩,⟨(R u121 Z2112 121),(R Z5866 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3116 128),(R (R Z7595 u28 28) u52 52),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z334,(R Z4745 u14 14),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5383 u26 26),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,Z6877,Z2332,Z2332⟩,⟨Z3470,(R (R Z7763 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨Z540,(R (R Z4927 u14 14) u22 22),Z540,Z540⟩,⟨Z1598,(R Z5491 u120 120),Z1598,Z1598⟩,⟨(R u121 Z2541 121),Z7243,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),(R (R Z5044 u14 14) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1909,(R Z5758 u120 120),Z1909,Z1909⟩,⟨Z2830,Z7437,Z2830,Z2830⟩,(R (R Z4068 u14 14) u29 29)⟩⟩,⟨⟨⟨Z141,(R Z4611 u120 120),Z141,Z141⟩,⟨(R u84 Z1011 84),(R Z5305 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z6775 u44 44),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3255,(R Z7647 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z366 71),(R Z4784 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5399 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2413,(R Z6936 u28 28),Z2413,Z2413⟩,⟨Z3545,(R Z7789 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z580,(R (R Z4945 u14 14) u26 26),Z580,Z580⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5539 u29 29) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7276 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3827⟩,⟨⟨Z799,(R (R Z5198 u22 22) u26 26),Z799,Z799⟩,⟨Z1954,(R Z5787 u120 120),Z1954,Z1954⟩,⟨Z2877,Z7471,Z2877,Z2877⟩,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4659,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1049 u29 29),(R Z5325 u26 26),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2233,Z6815,Z2233,Z2233⟩,⟨Z3341,(R (R Z7695 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),Z4811,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5415 u26 26) u120 120),Z1386,Z1386⟩,⟨Z2444,(R (R Z6997 u28 28) u44 44),Z2444,Z2444⟩,⟨Z3651,(R Z7837 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z629,(R (R Z4970 u14 14) u29 29),Z629,Z629⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5571 u29 29),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2656,(R Z7333 u28 28),Z2656,Z2656⟩,Z3868⟩,⟨⟨(R u65 Z856 65),(R Z5216 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z5815 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R Z7497 u44 44),Z3018,Z3018⟩,(R Z4306 u26 26)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4703,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5367 u26 26),Z1105,Z1105⟩,⟨Z2284,Z6850,Z2284,Z2284⟩,⟨Z3388,(R (R Z7737 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨Z493,Z4876,Z493,Z493⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨(R u128 Z2488 128),(R Z7178 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3719⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5019 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1816 u100 100),Z5719,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,(R Z7384 u44 44),Z2735,Z2735⟩,Z3967⟩,⟨⟨Z908,(R (R Z5265 u22 22) u120 120),Z908,Z908⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨(R u121 Z3056 121),(R Z7557 u44 44),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4402 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4418 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R Z5270 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2071,(R Z5847 u120 120),Z2071,Z2071⟩,⟨Z3069,(R Z7568 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z322 71),Z4719,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5372 u26 26),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2292 u100 100),Z6855,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3427,(R Z7749 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z514,Z4890,Z514,Z514⟩,⟨(R (R Z1499 u89 89) u125 125),Z5475,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u128 Z2499 128),(R Z7198 u44 44),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3738⟩,⟨⟨(R u7 Z714 7),(R Z5027 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z5738,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,⟨Z2758,(R Z7392 u44 44),Z2758,Z2758⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4579 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),(R Z5290 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2123 121),(R Z5872 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7612,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4750 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5388 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6883 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,(R (R Z7768 u28 28) u52 52),Z3491,Z3491⟩⟩,⟨⟨Z546,(R (R Z4932 u14 14) u22 22),Z546,Z546⟩,⟨(R Z1604 u96 96),Z5498,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2550 121),(R Z7252 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3784⟩,⟨⟨(R u71 Z751 71),(R Z5049 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1921,Z5770,Z1921,Z1921⟩,⟨Z2838,(R Z7447 u28 28),Z2838,Z2838⟩,(R (R Z4198 u22 22) u29 29)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4630,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u84 Z1016 84),(R Z5312 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2210 u44 44),(R Z6789 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7667,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z386,(R Z4791 u26 26),Z386,Z386⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z5404 u26 26),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨Z2426,Z6965,Z2426,Z2426⟩,⟨Z3575,(R Z7796 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u74 Z586 74),(R (R Z4950 u14 14) u26 26),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u65 Z1700 65),(R Z5549 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z7282,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3833⟩,⟨⟨(R Z809 u96 96),(R (R Z5203 u22 22) u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1981 7),Z5794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7477 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨Z287,Z4671,Z287,Z287⟩,⟨Z1058,(R (R Z5333 u26 26) u29 29),Z1058,Z1058⟩,⟨Z2239,(R Z6835 u44 44),Z2239,Z2239⟩,⟨Z3357,Z7718,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z473 74),Z4857,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1422 84),(R Z5422 u29 29),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2451,Z7016,Z2451,Z2451⟩,⟨Z3672,(R Z7845 u44 44),Z3672,Z3672⟩⟩,⟨⟨Z641,(R (R Z4977 u14 14) u29 29),Z641,Z641⟩,⟨(R u36 Z1773 36),(R Z5579 u29 29),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2661,(R Z7355 u28 28),Z2661,Z2661⟩,Z3883⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5225 u22 22) u29 29),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u71 Z2021 71),(R Z5825 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z7526 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R (R Z5274 u22 22) u120 120),Z943,Z943⟩,⟨(R Z2080 u120 120),Z5853,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7585,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4730,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5376 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2306,Z6869,Z2306,Z2306⟩,⟨Z3439,(R Z7754 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z519,Z4899,Z519,Z519⟩,⟨(R Z1579 u29 29),Z5479,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),(R Z5037 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,Z5746,Z1898,Z1898⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7407 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4594,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5295 u22 22) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2131,Z6749,Z2131,Z2131⟩,⟨(R u128 Z3242 128),(R Z7621 u52 52),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4774 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5392 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,⟨Z3503,Z7779,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z4936 u14 14) u22 22),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u32 Z1614 32),(R Z5503 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z7259,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z776,(R Z5053 u14 14),Z776,Z776⟩,⟨Z1928,Z5779,Z1928,Z1928⟩,⟨Z2865,(R (R Z7451 u28 28) u52 52),Z2865,Z2865⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4639 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1020 84),(R Z5318 u26 26),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2219,(R Z6802 u44 44),Z2219,Z2219⟩,⟨Z3319,(R Z7676 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R Z4795 u26 26),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1361,(R Z5408 u26 26),Z1361,Z1361⟩,⟨Z2432,Z6976,Z2432,Z2432⟩,⟨Z3613,Z7826,Z3613,Z3613⟩⟩,⟨⟨Z597,(R Z4957 u14 14),Z597,Z597⟩,⟨(R u98 Z1743 98),(R Z5555 u29 29),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2644,(R (R Z7288 u44 44) u52 52),Z2644,Z2644⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R (R Z5207 u22 22) u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z5803,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7481 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4297 u26 26)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4684 u120 120),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1067,(R (R (R Z5337 u26 26) u29 29) u120 120),Z1067,Z1067⟩,⟨Z2271,(R Z6841 u28 28),Z2271,Z2271⟩,⟨Z3375,(R Z7723 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z482 74),(R Z4865 u120 120),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u84 Z1429 84),(R (R Z5428 u29 29) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2463,Z7024,Z2463,Z2463⟩,⟨Z3707,(R Z7850 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z649,(R Z5010 u14 14),Z649,Z649⟩,⟨Z1782,(R Z5583 u29 29),Z1782,Z1782⟩,⟨Z2665,(R Z7359 u28 28),Z2665,Z2665⟩,Z3931⟩,⟨⟨(R u84 Z892 84),(R (R Z5230 u22 22) u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z2031 36),(R Z5832 u120 120),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3033 57),Z7533,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4543 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5278 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2086 57),Z5859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3105,(R Z7592 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z331 71),(R Z4741 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5380 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6873,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R Z7758 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z529,(R (R Z4922 u14 14) u22 22),Z529,Z529⟩,⟨Z1594,Z5486,Z1594,Z1594⟩,⟨(R u57 Z2518 57),(R Z7228 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3761⟩,⟨⟨(R u71 Z736 71),(R Z5041 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1903,Z5755,Z1903,Z1903⟩,⟨Z2825,Z7418,Z2825,Z2825⟩,(R (R Z4058 u14 14) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4603,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5301 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z2160 u10 10) u34 34) u44 44) u58 58),Z6761,(R (R (R (R Z2160 u10 10) u34 34) u44 44) u58 58),(R (R (R (R Z2160 u10 10) u34 34) u44 44) u58 58)⟩,⟨(R u128 Z3246 128),(R Z7630 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4781 u22 22) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1202 32),(R Z5396 u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2405,(R Z6928 u44 44),Z2405,Z2405⟩,⟨Z3521,(R Z7783 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u74 Z576 74),(R (R Z4942 u14 14) u26 26),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u1 Z1672 1),(R Z5532 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2589 98),Z7272,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3808⟩,⟨⟨Z788,(R (R Z5193 u22 22) u26 26),Z788,Z788⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5783 u120 120),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z7457 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4259 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4650,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5322 u26 26),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2223,Z6812,Z2223,Z2223⟩,⟨Z3333,(R Z7691 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4799 u29 29),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1373,(R (R Z5412 u26 26) u120 120),Z1373,Z1373⟩,⟨Z2440,(R Z6992 u28 28),Z2440,Z2440⟩,⟨Z3644,(R Z7830 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4963 u14 14) u120 120),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R Z5566 u29 29),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨Z2651,Z7314,Z2651,Z2651⟩,Z3863⟩,⟨⟨(R u65 Z847 65),(R Z5213 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),(R Z5811 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7488 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4302 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4698 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,(R Z5364 u26 26),Z1074,Z1074⟩,⟨Z2278,(R Z6845 u28 28),Z2278,Z2278⟩,⟨Z3384,(R Z7732 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R Z4873 u120 120),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1436,Z5463,Z1436,Z1436⟩,⟨Z2485,(R Z7031 u44 44),Z2485,Z2485⟩,Z3713⟩,⟨⟨Z680,(R Z5016 u14 14),Z680,Z680⟩,⟨(R Z1813 u100 100),Z5711,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2707 84),Z7367,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3947⟩,⟨⟨(R u84 Z901 84),(R (R Z5234 u22 22) u29 29),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z2036 36),Z5838,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z3047 121),Z7549,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4391 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5285 u22 22),Z969,Z969⟩,⟨(R u121 Z2115 121),(R Z5867 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3117,(R Z7596 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z335 7),(R Z4746 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5384 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R Z6878 u44 44),Z2334,Z2334⟩,⟨Z3471,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3471,Z3471⟩⟩,⟨⟨Z541,(R (R Z4928 u14 14) u22 22),Z541,Z541⟩,⟨(R Z1600 u96 96),Z5492,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2542 121),(R Z7244 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z5045 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1911,Z5760,Z1911,Z1911⟩,⟨Z2831,Z7438,Z2831,Z2831⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4614,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z1012 84),(R Z5308 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6780,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3256,(R (R Z7648 u28 28) u44 44),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4785 u26 26) u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5400 u26 26) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2415,Z6940,Z2415,Z2415⟩,⟨Z3546,(R Z7791 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z581,(R (R Z4946 u14 14) u26 26),Z581,Z581⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5545 u29 29),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2613,Z7278,Z2613,Z2613⟩,Z3828⟩,⟨⟨Z802,(R (R Z5199 u22 22) u26 26),Z802,Z802⟩,⟨(R u98 Z1957 98),Z5788,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2888,(R Z7472 u52 52),Z2888,Z2888⟩,(R Z4279 u26 26)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4662 u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1051,(R (R Z5329 u26 26) u29 29),Z1051,Z1051⟩,⟨Z2234,(R Z6819 u28 28),Z2234,Z2234⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R u74 Z467 74),(R Z4820 u29 29),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R Z1389 u89 89),(R (R Z5416 u26 26) u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2446,(R (R Z6999 u28 28) u52 52),Z2446,Z2446⟩,⟨Z3653,(R (R Z7838 u44 44) u52 52),Z3653,Z3653⟩⟩,⟨⟨Z631,(R (R Z4972 u14 14) u29 29),Z631,Z631⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R Z5573 u29 29),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨Z2657,Z7337,Z2657,Z2657⟩,Z3875⟩,⟨⟨(R Z859 u89 89),(R Z5218 u22 22),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2013 71),Z5816,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7506,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4307 u26 26)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4706,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5368 u26 26),Z1108,Z1108⟩,⟨Z2287,Z6851,Z2287,Z2287⟩,⟨Z3390,(R Z7738 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z496,Z4881,Z496,Z496⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5469,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2489,Z7182,Z2489,Z2489⟩,Z3722⟩,⟨⟨Z705,(R Z5020 u14 14),Z705,Z705⟩,⟨Z1817,Z5724,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z7385,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3971⟩,⟨⟨(R Z915 u66 66),(R Z5266 u22 22),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u36 Z2047 36),Z5843,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3057 121),Z7558,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4403 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32403 ok32403)
