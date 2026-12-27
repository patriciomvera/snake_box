import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s23319 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503878454858579992) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1130488178260787212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 7453250294686092181516) (lf 114912724082885) (lf 114912724082885)) (lf 131407411994831)) (node (node (lf 1663115) (lf 1080958476085624876) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 138001997414432) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 82466593570838) (lf 119311307530437) (lf 119311307530437)) (lf 2056429)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (node (lf 450585) (lf 1130522267014070342) (lf 450585) (lf 450585)) (node (lf 15101304989) (lf 122052099309600) (lf 15101304989) (lf 15101304989)) (lf 3342667)) (node (node (lf 85232590957989897410068490) (lf 123158993305676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 882780298319101960) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 972881979022753840) (lf 135805324288199) (lf 135805324288199)) (lf 1116992772475125814))) (node (node (node (lf 1335435) (lf 9150359765465805717532) (lf 1335435) (lf 1335435)) (node (lf 7046750217) (lf 1130485979774369812) (lf 7046750217) (lf 7046750217)) (node (lf 6375989323) (lf 8781541968785162420236) (lf 6375989323) (lf 6375989323)) (lf 13577312605488510992464)) (node (node (lf 7527046280383705464964) (lf 128654404042796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 1130496976098770982) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 936831191234248726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 1008908577555562554) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 32439015923739) (lf 1130531064717836382) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926440472734) (lf 1071965570347876384) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 120956816408724) (lf 126458199326806) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768159698950) (lf 8560172030501967134728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 925801) (lf 1071984262045827120) (lf 925801) (lf 925801)) (lf 1080976068271767563))) (node (node (node (lf 10000375941) (lf 1053928081825726492) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1130494776001740822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223439) (lf 693635709696950292) (lf 6510223439) (lf 6510223439)) (lf 2056371)) (node (node (lf 1433759) (lf 112162266251316) (lf 1433759) (lf 1433759)) (node (lf 99517816152213) (lf 1130517867088445482) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8781541974282720559126) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 7896026205551422750854) (lf 963886874261880896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 7969669054559328321544) (lf 4094074909) (lf 4094074909)) (node (lf 7181492323) (lf 855775192826642470) (lf 7181492323) (lf 7181492323)) (lf 3506553)) (node (node (lf 12819095707) (lf 9150666047623862812768) (lf 12819095707) (lf 12819095707)) (node (lf 5973270537) (lf 7010429357724455305228) (lf 5973270537) (lf 5973270537)) (node (lf 131407411765419) (lf 8191291225207982391364) (lf 131407411765419) (lf 131407411765419)) (lf 16644104312))) (node (node (node (lf 73733) (lf 9150638988642703196188) (lf 73733) (lf 73733)) (node (lf 26941055131661) (lf 137999044444186) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 882786895388868628) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577650871)) (node (node (lf 14026940557) (lf 136351522422836) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 138004682096688) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 972862187813339162) (lf 119311441764505) (lf 119311441764505)) (lf 3457325)) (node (node (lf 5972893705) (lf 15033172032) (lf 5972893705) (lf 5972893705)) (node (lf 35738356260897) (lf 6272640657369000624136) (lf 35738356260897) (lf 35738356260897)) (node (lf 129757943185604) (lf 8191327237512327004198) (lf 129757943185604) (lf 129757943185604)) (lf 1116976279800709144)) (node (node (lf 11208532131) (lf 137997836353544) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 8781325796003048243212) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 8560289168072744091736) (lf 15906726061) (lf 15906726061)) (lf 8264952076524132401176)))) (node (node (node (node (lf 286739) (lf 9150548914451132366872) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1130493675819008012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 882782497342357516) (lf 121510062301325) (lf 121510062301325)) (lf 8855513644349823500462)) (node (node (lf 42334217805837) (lf 8855355984270085161004) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 138003608223776) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 972859988789952534) (lf 119311307415701) (lf 119311307415701)) (lf 3187075)) (node (node (lf 117108257235091) (lf 954865381221597242) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705077) (lf 1130517869235929162) (lf 8120705077) (lf 8120705077)) (node (lf 1008927826794610844) (lf 936853181466918944) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3375445)) (node (node (lf 837755303000948874) (lf 9150666036628746534988) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5704884293) (lf 972852292208689160) (lf 5704884293) (lf 5704884293)) (node (lf 135805726941351) (lf 936856480001851440) (lf 135805726941351) (lf 135805726941351)) (lf 102263910252602))) (node (node (node (lf 1597603) (lf 810733700873879580) (lf 1597603) (lf 1597603)) (node (lf 303113) (lf 1130494775867523092) (lf 303113) (lf 303113)) (node (lf 7449862223) (lf 8560226075896518934540) (lf 7449862223) (lf 7449862223)) (lf 1085498367919587536)) (node (node (lf 647215) (lf 100067638165556) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 1130512369261789222) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 7231979443291280621590) (lf 122610110881991) (lf 122610110881991)) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 123157785346106) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004372998078618) (lf 5682227753418909384712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018337) (lf 1044949469739221024) (lf 53332690018337) (lf 53332690018337)) (lf 3375473)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 8560181037701221892104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 7674737351848366751806) (lf 136905372803303) (lf 136905372803303)) (lf 1008923970718318603))) (node (node (node (lf 13221666949) (lf 8633995046589074866204) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664867) (lf 1130511268676403222) (lf 96218878664867) (lf 96218878664867)) (node (lf 7584096337) (lf 7674539170375017906196) (lf 7584096337) (lf 7584096337)) (lf 1126035161941164210)) (node (node (lf 1187857) (lf 8855392017465150701620) (lf 1187857) (lf 1187857)) (node (lf 12148048020) (lf 1130534359763107882) (lf 12148048020) (lf 12148048020)) (node (lf 6510288983) (lf 8781587010278994346006) (lf 6510288983) (lf 6510288983)) (lf 3178785)) (node (node (lf 1677910037) (lf 1080980466318344256) (lf 1677910037) (lf 1677910037)) (node (lf 96111964126363120197550110) (lf 7305604282303086018568) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859747) (lf 1071947978161651750) (lf 1859747) (lf 1859747)) (lf 3391869)) (node (node (lf 14966841503) (lf 9150666050922397696102) (lf 14966841503) (lf 14966841503)) (node (lf 7047159877) (lf 7674512144379207122956) (lf 7047159877) (lf 7047159877)) (node (lf 9224444023324234301610) (lf 8781623064364780814404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9150287705672744402968))) (node (node (node (lf 684626317392527492) (lf 136349911810076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1130514567479771162) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1044916484390125588) (lf 6107603027) (lf 6107603027)) (lf 136905775456473)) (node (node (lf 1812111379) (lf 8633913996089433210934) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 1130517868430622782) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026649) (lf 8781541976481743814682) (lf 136903762026649) (lf 136903762026649)) (lf 3277119)) (node (node (lf 119307280490633) (lf 1117021358502264896) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362477601) (lf 7305658325498614562824) (lf 4362477601) (lf 4362477601)) (node (lf 129757942939812) (lf 936842186350526506) (lf 129757942939812) (lf 129757942939812)) (lf 810742500255236140)) (node (node (lf 15235080355) (lf 137997836484616) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 7305604284502109274124) (lf 129206375243971) (lf 129206375243971)) (lf 1941677) (lf 9150395792063801491480)))) (node (node (node (node (lf 1138821) (lf 8855491081263790243864) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 137998104920076) (lf 3288653861) (lf 3288653861)) (node (lf 8707854107422429315212) (lf 1044912086343614476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385)) (node (node (lf 81000834017453136398098442) (lf 963864884297777196) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 1130496975964553252) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 7969741119849947774998) (lf 990909030104334484) (lf 990909030104334484)) (lf 3318163)) (node (node (lf 99516339658901) (lf 1053944574500143162) (lf 99516339658901) (lf 99516339658901)) (node (lf 532505) (lf 1130534361910591562) (lf 532505) (lf 532505)) (node (lf 105784551419033653416149022) (lf 891820483057057824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539285)) (node (node (lf 18143888236557) (lf 9150548947436481200212) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 7305766411889671651336) (lf 14295867589) (lf 14295867589)) (node (lf 9076843046387410583718) (lf 1044943972181000240) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 112159514787904))) (node (node (node (lf 2483101701) (lf 7527091322972686172188) (lf 2483101701) (lf 2483101701)) (node (lf 7046832137) (lf 1130512368053829652) (lf 7046832137) (lf 7046832137)) (node (lf 16040730831) (lf 675621311187435540) (lf 16040730831) (lf 16040730831)) (lf 1007735)) (node (node (lf 1433745) (lf 963869282075672628) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 1130525563401519142) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 8560145016600784257046) (lf 122609976631495) (lf 122609976631495)) (lf 3326223)) (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575931) (lf 5682263782215928414216) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401054597152) (lf 747687701318516772) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506545)) (node (node (lf 6375612447) (lf 15435874394) (lf 6375612447) (lf 6375612447)) (node (lf 5436399685) (lf 8560262102494514708488) (lf 5436399685) (lf 5436399685)) (node (lf 61030211084363) (lf 8191327250706466537534) (lf 61030211084363) (lf 61030211084363)) (lf 14362001419))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 1130522263792844822) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353741) (lf 891794094777696276) (lf 132506252353741) (lf 132506252353741)) (lf 8121147495)) (node (node (lf 5435957261) (lf 117659824472116) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 138002265882672) (lf 3691307031) (lf 3691307031)) (node (lf 6510288981) (lf 882790193923620890) (lf 6510288981) (lf 6510288981)) (lf 3293473)) (node (node (lf 1677910025) (lf 1053959967663112256) (lf 1677910025) (lf 1677910025)) (node (lf 105015911309487) (lf 891787497707929608) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 7674728331454972461094) (lf 15772442819) (lf 15772442819)) (lf 3506557)) (node (node (lf 53330676293661) (lf 136355548954736) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973352457) (lf 8781316788803793485836) (lf 5973352457) (lf 5973352457)) (node (lf 7315742797) (lf 8781587036667273412678) (lf 7315742797) (lf 7315742797)) (lf 7822194189957278826520))) (node (node (node (lf 1138699) (lf 7822257251347178405932) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 1130531060154433562) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916691) (lf 8781532965983954173972) (lf 14295916691) (lf 14295916691)) (lf 136905708339416)) (node (node (lf 12013707411) (lf 7896161326730020814902) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1130534361105285182) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117012018962530456) (lf 1044926379994693664) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3162439)) (node (node (lf 118757524684936) (lf 16643981376) (lf 118757524684936) (lf 118757524684936)) (node (lf 5033746499) (lf 8191102041038283653128) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 7969885246033140170794) (lf 57731273252903) (lf 57731273252903)) (lf 1035922481624170540)) (node (node (lf 11611185315) (lf 1130514566271811592) (lf 11611185315) (lf 11611185315)) (node (lf 1053955576127045770) (lf 882782497342226444) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 61030076833871) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 6862963500321660567580) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 1130512367516958732) (lf 3288653833) (lf 3288653833)) (node (lf 5436465223) (lf 7969876222341210996748) (lf 5436465223) (lf 5436465223)) (lf 62129856913457)) (node (node (lf 112711552835717) (lf 123156845821996) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 1130514568150859812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 8781415873493153955862) (lf 48934106488855) (lf 48934106488855)) (lf 3514795)) (node (node (lf 117110136316053) (lf 8486421110491804434490) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 1130531063778312272) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 1071964470836232224) (lf 123160269340878) (lf 123160269340878)) (lf 3318163)) (node (node (lf 86322065875085) (lf 9150639019429028773972) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 7305793433487435923464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032807) (lf 1071971067906097200) (lf 8121032807) (lf 8121032807)) (lf 128652189450304))) (node (node (node (lf 9463472261) (lf 837755298638151708) (lf 9463472261) (lf 9463472261)) (node (lf 58827026571307) (lf 1130534358286712852) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972615) (lf 8559964871516177481748) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 1695883) (lf 1116991671687970868) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 1130507971483648042) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 7969876227838769135638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 1008918473160097856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 6124994647185017716744) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 972867685371478052) (lf 123709958095064) (lf 123709958095064)) (lf 3408249)) (node (node (lf 4228112407) (lf 16107044954) (lf 4228112407) (lf 4228112407)) (node (lf 5973352519) (lf 6051198665889813790732) (lf 5973352519) (lf 5973352519)) (node (lf 61030076801067) (lf 8191246189211708604484) (lf 61030076801067) (lf 61030076801067)) (lf 15436177510))) (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (node (lf 8633913990596238000266) (lf 137999044313114) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670284) (lf 765693303735009300) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712130775)) (node (node (lf 3288604689) (lf 9150620987438333214772) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 138003205521456) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120967257) (lf 765696602269892634) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 2214797333) (lf 123151745499200) (lf 2214797333) (lf 2214797333)) (node (lf 105015844192414) (lf 738665108900970504) (lf 105015844192414) (lf 105015844192414)) (node (lf 15235326117) (lf 7969885243834116915238) (lf 15235326117) (lf 15235326117)) (lf 83572212367384)) (node (node (lf 87046201075363972919820304) (lf 1130480481410842632) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50033081294923) (lf 7453160222693544607756) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 8781587038866296668234) (lf 7315497005) (lf 7315497005)) (lf 8855211858086892765208))) (node (node (node (lf 614411) (lf 9150422824656682041388) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 138000118136864) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 7969930269934786052116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1007675)) (node (node (lf 14161207443) (lf 117659958689846) (lf 14161207443) (lf 14161207443)) (node (lf 450613) (lf 1130525565414785092) (lf 450613) (lf 450613)) (node (lf 50033349713947) (lf 107756703318048) (lf 50033349713947) (lf 50033349713947)) (lf 3342663)) (node (node (lf 50031738740763) (lf 8855401037858544992332) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 7010528434717234380808) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 8191327239711350259754) (lf 128108608643271) (lf 128108608643271)) (lf 1080962874132037643)) (node (node (lf 12148056197) (lf 1130531058946473992) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 1044912086343483404) (lf 42336231399437) (lf 42336231399437)) (lf 132507192090831) (lf 1035911484024553496))))) (node (node (node (node (node (lf 155659) (lf 7896161310237346398232) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 76973665943564) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 8560054939110678544396) (lf 114912724082829) (lf 114912724082829)) (lf 131407411994799)) (node (node (lf 1155085) (lf 1116987273641459756) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 138002265882656) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 882787994900365334) (lf 119311307530389) (lf 119311307530389)) (lf 2056413)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (node (lf 991287) (lf 1130525565549002822) (lf 991287) (lf 991287)) (node (lf 14832804045) (lf 130849266073632) (lf 14832804045) (lf 14832804045)) (lf 3490125)) (node (node (lf 6862900449933387776138) (lf 9150621000632472748108) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 891787497708060680) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 999903577189630000) (lf 128108608413863) (lf 128108608413863)) (lf 12214919222))) (node (node (node (lf 1597579) (lf 6862999529118679597084) (lf 1597579) (lf 1597579)) (node (lf 401445) (lf 1130488178797658132) (lf 401445) (lf 401445)) (node (lf 7449731147) (lf 7674755338759085572108) (lf 7449731147) (lf 7449731147)) (lf 13577312605488510992432)) (node (node (lf 7527046286980775231620) (lf 9150666019036560490540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 137999849750566) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151126) (lf 972859988790083606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 1053944574500356154) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 1130534363252768862) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609909481630) (lf 1044946171204288544) (lf 122609909481630) (lf 122609909481630)) (lf 3359079)) (node (node (lf 120956816408716) (lf 9150639020528540401750) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 8781532959386884407304) (lf 127008023044291) (lf 127008023044291)) (node (lf 991337) (lf 7305793463174249873470) (lf 991337) (lf 991337)) (lf 963886877818667092))) (node (node (node (lf 11074117765) (lf 1080949679992602652) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1130496975025029142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 7010456383720266088468) (lf 6510223437) (lf 6510223437)) (lf 1859795)) (node (node (lf 1695903) (lf 7896161325630509187124) (lf 1695903) (lf 1695903)) (node (lf 12148162724) (lf 1130522265135022122) (lf 12148162724) (lf 12148162724)) (node (lf 53332287348821) (lf 7674755344256643710998) (lf 53332287348821) (lf 53332287348821)) (lf 3244315)) (node (node (lf 1253401) (lf 116554273030208) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 693629111553441800) (lf 4094009373) (lf 4094009373)) (node (lf 1892579) (lf 909818389160394790) (lf 1892579) (lf 1892579)) (lf 3187075)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (node (lf 7047012361) (lf 7231790286609372577804) (lf 7047012361) (lf 7047012361)) (node (lf 129207851638955) (lf 8781587035567761784900) (lf 129207851638955) (lf 129207851638955)) (lf 16644137080))) (node (node (node (lf 139273) (lf 128653330300956) (lf 139273) (lf 139273)) (node (lf 24741897609229) (lf 1130507970409906202) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 891794094777827348) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2039929)) (node (node (lf 14026940553) (lf 837769590544482358) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1130511271360757822) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 7453376403172240179226) (lf 136904298930391) (lf 136904298930391)) (lf 3309873)) (node (node (lf 84122774184073) (lf 1117019159478976576) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592305) (lf 747672308155727880) (lf 4362592305) (lf 4362592305)) (node (lf 129757943185572) (lf 855777391849898026) (lf 129757943185572) (lf 129757943185572)) (lf 85766202163207)) (node (node (lf 11476967587) (lf 1130493675550572552) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 6125012663782550487052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974509) (lf 8781650096957661364312) (lf 1974509) (lf 1974509)) (lf 8486313005409049673752)))) (node (node (node (node (lf 548883) (lf 9150593950447406153752) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1130494775330652172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 891789696731316236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080995317913600174)) (node (node (lf 80999653353768227677749252) (lf 9150503889449974857772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 138004279394336) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217476) (lf 1044917583901622294) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195139)) (node (node (lf 99516339626131) (lf 963872580610555962) (lf 99516339626131) (lf 99516339626131)) (node (lf 434201) (lf 1130522267282505802) (lf 434201) (lf 434201)) (node (lf 1826911) (lf 972881979022753824) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 837756402512576650) (lf 136353133035596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 1044909887320358920) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 972885277557686320) (lf 131407143297191) (lf 131407143297191)) (lf 1053944576715079738))) (node (node (node (lf 7158066364012550996100) (lf 9150395794262824747036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 1130496974890811412) (lf 7046733833) (lf 7046733833)) (node (lf 14027448523) (lf 8781587004781436207116) (lf 14027448523) (lf 14027448523)) (lf 132507124990184)) (node (node (lf 81605370723245044590002182) (lf 837768491032854580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 1130514568285077542) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 7305766419586253045782) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 84023517546408279848181766) (lf 8634112156672061128762) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1126004372998013082) (lf 630578716770140168) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332689952801) (lf 1071971067906097184) (lf 53332689952801) (lf 53332689952801)) (lf 3441009)) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575395639430) (lf 8781541966586139164680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081641) (lf 7969885257028256448574) (lf 16712081641) (lf 16712081641)) (lf 1008923973604081750))) (node (node (node (lf 13221798021) (lf 8855355975473992138780) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 1130512368188047382) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 8559982885914686996500) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 991349)) (node (node (lf 1140957193) (lf 9150539922645040398388) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 138001460478000) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 8560262110191096102934) (lf 66526963769431) (lf 66526963769431)) (lf 3211553)) (node (node (lf 18143619768329) (lf 1117009263874179136) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732417495893935505438) (lf 738665108095631368) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772475619) (lf 7969849215037097885734) (lf 15772475619) (lf 15772475619)) (lf 3416479)) (node (node (lf 999903581552459926) (lf 136354877866086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973254153) (lf 7969660049559096819724) (lf 5973254153) (lf 5973254153)) (node (lf 9224435015574619766954) (lf 8781560015069509140550) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 85772107743256))) (node (node (node (lf 79174032212100) (lf 98967589650476) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 1130517866014703642) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 1071938082557001748) (lf 6107619411) (lf 6107619411)) (lf 136905708339416)) (node (node (lf 1812127763) (lf 1080963973643763766) (lf 1812127763) (lf 1812127763)) (node (lf 855784546461073558) (lf 1130522266477199422) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 7969930273233320935450) (lf 136904298930329) (lf 136904298930329)) (lf 3309887)) (node (node (lf 84122707067016) (lf 15704342592) (lf 84122707067016) (lf 84122707067016)) (node (lf 1597507) (lf 7453232278088559411208) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 972870983906361386) (lf 1892455) (lf 1892455)) (lf 819749699509993516)) (node (node (lf 15235113123) (lf 1130507969201946632) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 7674539165976971395084) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906480301) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 128653061865496) (lf 1204357) (lf 1204357)) (node (lf 319525) (lf 1130507969470382092) (lf 319525) (lf 319525)) (node (lf 8707854109071898083468) (lf 1071933684510490636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946257)) (node (node (lf 95117487743109) (lf 9150548925446248644652) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 137999715532836) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 8560036930209727168534) (lf 990910679573102740) (lf 990910679573102740)) (lf 3350935)) (node (node (lf 117108525703317) (lf 1116994970222854202) (lf 117108525703317) (lf 117108525703317)) (node (lf 991297) (lf 1130522267685158992) (lf 991297) (lf 991297)) (node (lf 12913153249393756454942) (lf 936856480001851424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359063)) (node (node (lf 15944730714125) (lf 1117009263874228308) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 7453340364479616499720) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 1071965570347876400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9328869440))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 860169) (lf 1130514567077117972) (lf 860169) (lf 860169)) (node (lf 13893198023) (lf 7231799298206673846292) (lf 13893198023) (lf 13893198023)) (lf 111830139851395718072385586)) (node (node (lf 1695889) (lf 1008905279020466228) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1130531060959739942) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 7305793441184017317910) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 118209782161559) (lf 9150666026733141884986) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 666607513789169672) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 7674593222366639472676) (lf 123710025179345) (lf 123710025179345)) (lf 3359091)) (node (node (lf 2080595991) (lf 1080992560946430042) (lf 2080595991) (lf 2080595991)) (node (lf 5973270597) (lf 5534689831825006821388) (lf 5973270597) (lf 5973270597)) (node (lf 61030211084331) (lf 8560262132181328658494) (lf 61030211084331) (lf 61030211084331)) (lf 1117015862219309152))) (node (node (node (lf 319495) (lf 963856088204754972) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1130525562327777302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 936830091722489876) (lf 123709085556881) (lf 123709085556881)) (lf 8121147479)) (node (node (lf 2214731785) (lf 12080332852) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 138002668585008) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 891797393312579610) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 48929945346057) (lf 1080981565829988416) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309471) (lf 936823494652723208) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 7969876236634862157862) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 53330676293657) (lf 137999850315814) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047159817) (lf 675616913140924428) (lf 7047159817) (lf 7047159817)) (node (lf 7315742765) (lf 8560262136579375169606) (lf 7315742765) (lf 7315742765)) (lf 7895981166252251250712))) (node (node (node (lf 106507) (lf 7896044227642150830124) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 1130534358689366042) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 7674737328758622568468) (lf 14430134467) (lf 14430134467)) (lf 2056315)) (node (node (lf 14161191059) (lf 8265096208204882935862) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 1130512371275055172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454554264) (lf 93461709930528) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211591)) (node (node (lf 118757524668552) (lf 8855392030659290234956) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 8560036922513145774088) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 8781541985277836836906) (lf 61029808136231) (lf 61029808136231)) (lf 1116987274916986924)) (node (node (lf 12148056227) (lf 1130517864806744072) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 891789696731185164) (lf 1679437) (lf 1679437)) (lf 13503521126143398363182) (lf 963853888912883736)))) (node (node (node (node (lf 1335431) (lf 774704902110019612) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 1130514566540247052) (lf 7046832167) (lf 7046832167)) (node (lf 6376005711) (lf 8781532961585907662860) (lf 6376005711) (lf 6376005711)) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 1130517866685792292) (lf 4362477615) (lf 4362477615)) (node (lf 52232641470535) (lf 855766396733620246) (lf 52232641470535) (lf 52232641470535)) (lf 3383707)) (node (node (lf 99516339626117) (lf 8633995063081749282874) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638710399003) (lf 1130534362313244752) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008928926440472734) (lf 936857579513495584) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375457)) (node (node (lf 121506572230797) (lf 136353669906516) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 7453367386077380771848) (lf 1630279) (lf 1630279)) (node (lf 860263) (lf 999917870841004080) (lf 860263) (lf 860263)) (lf 136348770959424))) (node (node (node (lf 10000343173) (lf 8633913981795782049820) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1130488178931875862) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 8781325800401094754324) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 1302663) (lf 12080119860) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 1130511270018580522) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 8781532967083465801750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293463)) (node (node (lf 7895918115861830975622) (lf 1080976068271767616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 675614714117668872) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1044925280483147812) (lf 123709958095056) (lf 123709958095056)) (lf 3424633)) (node (node (lf 6375596055) (lf 16643981402) (lf 6375596055) (lf 6375596055)) (node (lf 7047094343) (lf 6124985642184786214924) (lf 7047094343) (lf 7047094343)) (node (lf 61030076604459) (lf 8560181070686570725444) (lf 61030076604459) (lf 61030076604459)) (lf 1117021359777448042))) (node (node (node (lf 1368199) (lf 9150620974244193681436) (lf 1368199) (lf 1368199)) (node (lf 8633913991695749628042) (lf 1130493676758532122) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322190992) (lf 7305676346494193844244) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130743)) (node (node (lf 5436088337) (lf 128654940913716) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 138003608223792) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510288921) (lf 7305676349792728727578) (lf 6510288921) (lf 6510288921)) (lf 3244331)) (node (node (lf 2214797321) (lf 737344) (lf 2214797321) (lf 2214797321)) (node (lf 105015844126878) (lf 7674584199774221926408) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906709669) (lf 8560181054193896308774) (lf 15906709669) (lf 15906709669)) (lf 1008889885857349639)) (node (node (lf 87046201075363972919787536) (lf 1130484879457419272) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829174317131) (lf 7674521151578461880332) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177963) (lf 8191327260602071187536) (lf 16175177963) (lf 16175177963)) (lf 9150359763266782461976))) (node (node (node (lf 1155211) (lf 102266124582956) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 16844718112) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 8191291198819703324692) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056427)) (node (node (lf 12013756563) (lf 12214550582) (lf 12013756563) (lf 12013756563)) (node (lf 8120623157) (lf 1130534361507938372) (lf 8120623157) (lf 8120623157)) (node (lf 12765696389844703002698) (lf 108856349163552) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457353)) (node (node (lf 85231410240267290920763402) (lf 9150548943038434689100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 7231889363602151653384) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643239) (lf 8781623050071129653290) (lf 128108608643239) (lf 128108608643239)) (lf 1116991672963498036)) (node (node (lf 810742502000967812) (lf 1130534357481406472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 8560027917512914272268) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090799) (lf 1080947480969347096))))) (node (node (node (node (node (lf 286731) (lf 8265096191712208519192) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 76974068596748) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 8781415867995595816972) (lf 112713566560397) (lf 112713566560397)) (lf 1080995317913796814)) (node (node (lf 42334217707533) (lf 11543248940) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468971) (lf 138002668584992) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 891795194289324054) (lf 117112149942421) (lf 117112149942421)) (lf 1941725)) (node (node (lf 83417800140907063963435012) (lf 136351656640566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532533) (lf 1130531063107223622) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 882809985133166624) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 711654513434574986) (lf 8855491109851092566092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 909801896485978120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 1044939574134423600) (lf 131407143526567) (lf 131407143526567)) (lf 102258876825607))) (node (node (node (lf 1335443) (lf 810733699129049116) (lf 1335443) (lf 1335443)) (node (lf 3288637449) (lf 137998641659924) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 7969930265536739541004) (lf 6375989319) (lf 6375989319)) (lf 13577312604388730732592)) (node (node (lf 385031) (lf 131952938975276) (lf 385031) (lf 385031)) (node (lf 91882494649641645491191824) (lf 1130507971215212582) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110882003) (lf 1044917583901753366) (lf 122610110882003) (lf 122610110882003)) (lf 3293453)) (node (node (lf 1237015) (lf 1080966172667232314) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1130534363923857512) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 972891874627551264) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 128657222615126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 7969885227341442498568) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 7674728344649111994430) (lf 16175145191) (lf 16175145191)) (lf 1008922874092453972))) (node (node (node (lf 13221601413) (lf 1116978477548437532) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 137998776008726) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 7231817312605183361044) (lf 7583965261) (lf 7583965261)) (lf 1859763)) (node (node (lf 1695919) (lf 8265096207105371308084) (lf 1695919) (lf 1695919)) (node (lf 12148162708) (lf 1130525563669954602) (lf 12148162708) (lf 12148162708)) (node (lf 5973401685) (lf 7969930271034297679894) (lf 5973401685) (lf 5973401685)) (lf 3277083)) (node (node (lf 18143619768341) (lf 1008922871206674496) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 6125012661583527231496) (lf 1564735) (lf 1564735)) (node (lf 1925347) (lf 972868784883105830) (lf 1925347) (lf 1925347)) (lf 3219847)) (node (node (lf 12819095703) (lf 136354475212896) (lf 12819095703) (lf 12819095703)) (node (lf 5973352517) (lf 7305577262904345001996) (lf 5973352517) (lf 5973352517)) (node (lf 9224444023324234498250) (lf 8191327254005001420868) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 6346382606463792283672))) (node (node (node (lf 204809) (lf 9150666010240467468316) (lf 204809) (lf 204809)) (node (lf 26941055082509) (lf 1130511268944838682) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 936830091722620948) (lf 1728595) (lf 1728595)) (lf 8121032793)) (node (node (lf 1204243) (lf 7527109351664846848054) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1130512370872401982) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 7674737332057157451802) (lf 123709622509721) (lf 123709622509721)) (lf 3522869)) (node (node (lf 119307280507029) (lf 15435874368) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592289) (lf 7010510420318724866056) (lf 4362592289) (lf 4362592289)) (node (lf 127558517031076) (lf 882798990016774186) (lf 127558517031076) (lf 127558517031076)) (lf 85771235622940)) (node (node (lf 11476983971) (lf 1130494775062216712) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 6272586616372495335436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177933) (lf 8781695132953935151192) (lf 16175177933) (lf 16175177933)) (lf 8633886957998994522136)))) (node (node (node (node (lf 548899) (lf 123155503644696) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1130496974353940492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707800064226900869260) (lf 936825693676109836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1080995317645164718)) (node (node (lf 81000833945388945089052676) (lf 7896161321232462676012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 138004682096672) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 1071939182068498454) (lf 990910679573217428) (lf 990910679573217428)) (lf 3219847)) (node (node (lf 117110136283283) (lf 102260621705274) (lf 117110136283283) (lf 117110136283283)) (node (lf 991285) (lf 1130525565817438282) (lf 991285) (lf 991285)) (node (lf 53332690034775) (lf 999903577189629984) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 1286173) (lf 8265105231896812109908) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 1071931485487235080) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 936857579513495600) (lf 135805189808295) (lf 135805189808295)) (lf 1116994971498381370))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (node (lf 401417) (lf 137998641790996) (lf 401417) (lf 401417)) (node (lf 14027448519) (lf 8560262104693537964044) (lf 14027448519) (lf 14027448519)) (lf 132507124990160)) (node (node (lf 1187979) (lf 918833285130879028) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 1130517866820010022) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 7674701301061115166742) (lf 119311441649815) (lf 119311441649815)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126002723126591642) (lf 6124949611188743929864) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 1044953867785797664) (lf 53332287299617) (lf 53332287299617)) (lf 3457393)) (node (node (lf 2214846487) (lf 1053965465221333082) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442438) (lf 8191291192222633558024) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549880550) (lf 7969930293024530235454) (lf 136355549880550) (lf 136355549880550)) (lf 1035945568885194763))) (node (node (node (lf 7231862348606289805445) (lf 7896161312436369653788) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 1130514567211335702) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 747678904554356756) (lf 123709085573325) (lf 123709085573325)) (lf 958549)) (node (node (lf 2214731789) (lf 116560312827956) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 138001863180336) (lf 4228309031) (lf 4228309031)) (node (lf 8120901719) (lf 8781623039076013375510) (lf 8120901719) (lf 8120901719)) (lf 3244321)) (node (node (lf 2214797335) (lf 14227767360) (lf 2214797335) (lf 2214797335)) (node (lf 11732417495893667069982) (lf 747672307484590088) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 8560145025396877279270) (lf 15504007363) (lf 15504007363)) (lf 3441021)) (node (node (lf 35736342732825) (lf 9150666053121420951658) (lf 35736342732825) (lf 35736342732825)) (node (lf 7046995977) (lf 8191020978444014092300) (lf 7046995977) (lf 7046995977)) (node (lf 9224444022773874507946) (lf 7969930297422576746566) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 6862963498122637312024))) (node (node (node (lf 83572078723204) (lf 100067101294636) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119165653132) (lf 1130522264061280282) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 16712122600)) (node (node (lf 10134659219) (lf 1116992771199598646) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 1130525565012131902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 8191327230915257237530) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 1117024657037197376) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 7674593206973476683784) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 1044928579018031146) (lf 61029942616135) (lf 61029942616135)) (lf 837764098019508268)) (node (node (lf 8338730055520019054755) (lf 1130511267736879112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576194228362) (lf 7969687071156861091852) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1957999) (lf 8855256894083166552088)))) (node (node (node (node (lf 1335429) (lf 9150666008041444212760) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 1130511268005314572) (lf 2617548809) (lf 2617548809)) (node (lf 1695823) (lf 7305793435686459179020) (lf 1695823) (lf 1695823)) (lf 62129856946225)) (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1130507971080994852) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 765694403246637078) (lf 1761367) (lf 1761367)) (lf 3449251)) (node (node (lf 99516071190661) (lf 12482773050) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705049) (lf 1130525566220091472) (lf 8120705049) (lf 8120705049)) (node (lf 12913148743045081579550) (lf 972885277557686304) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490139)) (node (node (lf 18143888187405) (lf 9150593983432754987092) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 7674701293364533772296) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 972888576092618800) (lf 1908841) (lf 1908841)) (lf 123151745286151))) (node (node (node (lf 1409392645) (lf 837755296893321244) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 936830094608564244) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 7305586274501646270484) (lf 14966972619) (lf 14966972619)) (lf 2056439)) (node (node (lf 1302667) (lf 1035926877187342388) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 1130534359494672422) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7453367393773962166294) (lf 122609976533143) (lf 122609976533143)) (lf 3162391)) (node (node (lf 118209782145171) (lf 131953878499386) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 6124985639985762959368) (lf 4094124077) (lf 4094124077)) (node (lf 123709890961617) (lf 8191102056431446442020) (lf 123709890961617) (lf 123709890961617)) (lf 3252619)) (node (node (lf 4228112411) (lf 1117021358502264922) (lf 4228112411) (lf 4228112411)) (node (lf 7047012421) (lf 5682263784414951669772) (lf 7047012421) (lf 7047012421)) (node (lf 59930564976683) (lf 8781623061066245931070) (lf 59930564976683) (lf 59930564976683)) (lf 1053968765970890854))) (node (node (node (lf 581639) (lf 9150548916650155622428) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 1130531059885998102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579089) (lf 1044916484389994516) (lf 132505178579089) (lf 132505178579089)) (lf 7986798679)) (node (node (lf 3288473609) (lf 9150593965840568942644) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 118755108257840) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 972862187813208090) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 5972893719) (lf 1117010363385823296) (lf 5972893719) (lf 5972893719)) (node (lf 860289795624386718) (lf 972852292208558088) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638225093) (lf 7453376409769309945894) (lf 15638225093) (lf 15638225093)) (lf 136348770959367)) (node (node (lf 87045020344130017658339344) (lf 138001460928574) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532535098593280008) (lf 7231799293808627335180) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7584194637) (lf 8781623065464292442182) (lf 7584194637) (lf 7584194637)) (lf 774702704831594520))) (node (node (node (lf 221195) (lf 837764094731173932) (lf 221195) (lf 221195)) (node (lf 129753983254668) (lf 137999715434528) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134419) (lf 7969885233938512265236) (lf 14430134419) (lf 14430134419)) (lf 1007723)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1130517868833275972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 1071950177184858144) (lf 52232909905947) (lf 52232909905947)) (lf 3227975)) (node (node (lf 1269787) (lf 9150539935839179931724) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 8781397851398063046664) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 7674755355251759988778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 11543830572)) (node (node (lf 12148121765) (lf 1130522262853320712) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 936825693675978764) (lf 44535388921925) (lf 44535388921925)) (lf 13503516619794991923246) (lf 83568924033048)))) (node (node (node (node (lf 1597575) (lf 7895981168451274506268) (lf 1597575) (lf 1597575)) (node (lf 319497) (lf 1130525561656688652) (lf 319497) (lf 319497)) (node (lf 7449747535) (lf 7674737324360576057356) (lf 7449747535) (lf 7449747535)) (lf 62129722499121)) (node (node (lf 6346382602072256233604) (lf 8855491092258906521644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1130525563267301412) (lf 4362477613) (lf 4362477613)) (node (lf 65427317907527) (lf 882787994900496406) (lf 65427317907527) (lf 65427317907527)) (lf 3178765)) (node (node (lf 117110136348821) (lf 9150503897146556252218) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064422427) (lf 1130531064315183192) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340830) (lf 972886377069330464) (lf 123160269340830) (lf 123160269340830)) (lf 3440993)) (node (node (lf 121506572181645) (lf 1117010363385856086) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 7969876220142187741192) (lf 6912860231) (lf 6912860231)) (node (lf 8121098345) (lf 1044953867785797680) (lf 8121098345) (lf 8121098345)) (lf 1105984))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 137998775877654) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 693635708623208468) (lf 16040845519) (lf 16040845519)) (lf 2056419)) (node (node (lf 1433735) (lf 8855355988668131672116) (lf 1433735) (lf 1433735)) (node (lf 3557072917) (lf 1130512369530224682) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 7674737329858134196246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 7896026202252887867526) (lf 1117004865827602496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 7010438362724686807048) (lf 4362575901) (lf 4362575901)) (node (lf 123709958062288) (lf 7969849213937586257956) (lf 123709958062288) (lf 123709958062288)) (lf 3449251)) (node (node (lf 6375858207) (lf 126458870415456) (lf 6375858207) (lf 6375858207)) (node (lf 5436399625) (lf 6272559594774731063308) (lf 5436399625) (lf 5436399625)) (node (lf 58830516477995) (lf 8781541999571487998020) (lf 58830516477995) (lf 58830516477995)) (lf 15704612970))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1130494776270176282) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 8781415872393642328084) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577781975)) (node (node (lf 5436219409) (lf 9150666023434607001652) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 138004279394352) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 8781415875692177211418) (lf 8120901657) (lf 8120901657)) (lf 3260715)) (node (node (lf 48930482233353) (lf 1080987063388209216) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015575691422) (lf 7969732104954111623176) (lf 105015575691422) (lf 105015575691422)) (node (lf 15637979301) (lf 8781559997477323096102) (lf 15637979301) (lf 15637979301)) (lf 1008889885857349643)) (node (node (lf 87046201075363972785569808) (lf 1130485978969063432) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 58829979623499) (lf 7969669056758351577100) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941739) (lf 8560262142076933308496) (lf 1941739) (lf 1941739)) (lf 94568200896536))) (node (node (node (lf 1269899) (lf 954857684640202796) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 138001460477984) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 8781587009179482718228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056379)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (node (lf 532535) (lf 1130514570432561222) (lf 532535) (lf 532535)) (node (lf 15101305045) (lf 114354578391072) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 1080976068271882316) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 7305676339897124077576) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 891817184522125360) (lf 131407277777095) (lf 131407277777095)) (lf 100064886784054)) (node (node (lf 1368103) (lf 1130484879725854732) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 765688905688498188) (lf 59928551661581) (lf 59928551661581)) (lf 132507192058063) (lf 1116976278525181976))))) (node (node (node (node (node (lf 548875) (lf 9150539907251877609496) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 137998104789004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 855760899175481356) (lf 114912724033677) (lf 114912724033677)) (lf 1080995317913796782)) (node (node (lf 42333143932933) (lf 8633995055385167888428) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 138003205521440) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 936831191234117654) (lf 121510599237829) (lf 121510599237829)) (lf 16779149532)) (node (node (lf 99516071190675) (lf 918836583665762362) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510361) (lf 1130534361642156102) (lf 4362510361) (lf 4362510361)) (node (lf 14832738461) (lf 891817184522125344) (lf 14832738461) (lf 14832738461)) (lf 3342673)) (node (node (lf 837756402579759242) (lf 9150639015030982262860) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1613893) (lf 936823494652854280) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 891820483057057840) (lf 127008828350631) (lf 127008828350631)) (lf 102263910039610))) (node (node (node (lf 1597587) (lf 7896017197248293535772) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 1130493676355878932) (lf 7046832165) (lf 7046832165)) (node (lf 7449731143) (lf 8191291194421656813580) (lf 7449731143) (lf 7449731143)) (lf 132507192074449)) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1130511269750145062) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1071939182068629526) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 84022336846697872777953286) (lf 12482986042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998078634) (lf 5460866824533992112136) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018385) (lf 999913472794427424) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 120956816359564) (lf 9150666042126304673878) (lf 120956816359564) (lf 120956816359564)) (node (lf 963883583311200390) (lf 8191246156226359771144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016103) (lf 7969876249829001691198) (lf 16712016103) (lf 16712016103)) (lf 1117009265149542484))) (node (node (node (lf 11074183301) (lf 10469507100) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1130507970141470742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 7305604288900155785236) (lf 62128917192781) (lf 62128917192781)) (lf 1728691)) (node (node (lf 7600842271574581133446) (lf 8486457135990288580660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517749035156) (lf 1130531061228175402) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882133) (lf 8560226081394077073430) (lf 66526426882133) (lf 66526426882133)) (lf 3490077)) (node (node (lf 13745439023113) (lf 1053958868151468096) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 7010456377123196321800) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859779) (lf 1044926379994775590) (lf 1859779) (lf 1859779)) (lf 3375485)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (node (lf 5436383241) (lf 7453151215494289850380) (lf 5436383241) (lf 5436383241)) (node (lf 9224444023324234498218) (lf 8560262135479863541828) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 6862891440528599253016))) (node (node (node (lf 684626317392527492) (lf 131951865233436) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 1130512368456482842) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 972858889278455828) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164312)) (node (node (lf 1543675923) (lf 837769592289312822) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 1130514569895690302) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043033) (lf 7969885237237047148570) (lf 136903762043033) (lf 136903762043033)) (lf 3244351)) (node (node (lf 119307280507017) (lf 1080992560946430016) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356162593) (lf 7231871349203642138632) (lf 35738356162593) (lf 35738356162593)) (node (lf 129757540286628) (lf 891806189405732906) (lf 129757540286628) (lf 129757540286628)) (lf 1116978478823964700)) (node (node (lf 12013854883) (lf 1130496974085505032) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 7231817308207136849932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941709) (lf 8855247886883911794712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150620972045170425880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 76973666074636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 972854491231944716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1076488969238724782)) (node (node (lf 81000834017446539126980612) (lf 9150539918246993887276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1130494776941264932) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 747680004737122326) (lf 972894631594852500) (lf 972894631594852500)) (lf 3252619)) (node (node (lf 86321931657349) (lf 1008908577555349562) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120606745) (lf 1130531063375659082) (lf 8120606745) (lf 8120606745)) (node (lf 52232909938719) (lf 1044939574134423584) (lf 52232909938719) (lf 52232909938719)) (lf 3490133)) (node (node (lf 18143888236565) (lf 8634040113371674230868) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 7231979435594699227144) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394310) (lf 972886377069330480) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 12483387450))) (node (node (node (lf 1409359877) (lf 6863008536317934354460) (lf 1409359877) (lf 1409359877)) (node (lf 860209) (lf 1130507970007253012) (lf 860209) (lf 860209)) (node (lf 14966989007) (lf 8781623033578455236620) (lf 14966989007) (lf 14966989007)) (lf 132506990739664)) (node (node (lf 1302673) (lf 954862082686713908) (lf 1302673) (lf 1302673)) (node (lf 12148170899) (lf 1130522264866586662) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 7969849206241004863510) (lf 135804250415255) (lf 135804250415255)) (lf 3293455)) (node (node (lf 100615582834835) (lf 8855491099955487916090) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227823600260169882) (lf 7010393326728413020168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 1071975465952673824) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3482023)) (node (node (lf 4228128799) (lf 15033172058) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 8781587002582412951560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8781587032269226901566) (lf 1925227) (lf 1925227)) (lf 1117010364661170262))) (node (node (node (lf 73735) (lf 954848888949997596) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 1130517865746268182) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353743) (lf 882786895388737556) (lf 132506252353743) (lf 132506252353743)) (lf 958517)) (node (node (lf 3288473613) (lf 8265105214304626065460) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 138001997414448) (lf 4228309015) (lf 4228309015)) (node (lf 5973401625) (lf 747682203089240090) (lf 5973401625) (lf 5973401625)) (lf 3277089)) (node (node (lf 48930482233367) (lf 117653784674368) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732412989545260630046) (lf 882780298318970888) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 7305793449980110340134) (lf 15504007331) (lf 15504007331)) (lf 3473789)) (node (node (lf 53328528777241) (lf 136355146301546) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159889) (lf 8559955859918876213260) (lf 7047159889) (lf 7047159889)) (node (lf 7584194667) (lf 8191291226307494019142) (lf 7584194667) (lf 7584194667)) (lf 7527046284777389129752))) (node (node (node (lf 83572548509830) (lf 837764092986343468) (lf 83572548509830) (lf 83572548509830)) (node (lf 129753983303844) (lf 1130525562596212762) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916739) (lf 8191237155624174780436) (lf 14295916739) (lf 14295916739)) (lf 16712122584)) (node (node (lf 10403094675) (lf 12214337590) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 1130531062570352702) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905638552) (lf 747687700647411744) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3547567)) (node (node (lf 118757524684948) (lf 16107044928) (lf 118757524684948) (lf 118757524684948)) (node (lf 5033730115) (lf 7969741112153366380552) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 7674737340853250474026) (lf 61029942616103) (lf 61029942616103)) (lf 94567328645164)) (node (node (lf 1351717) (lf 1130512367248523272) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 747674506507845644) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856929895) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (node (lf 401447) (lf 891789699885613068) (lf 401447) (lf 401447)) (node (lf 5436465227) (lf 7674728317161321299980) (lf 5436465227) (lf 5436465227)) (lf 62129856913489)) (node (node (lf 95118293049477) (lf 1053936877918961708) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1130512369127571492) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 7305676347593705472022) (lf 52232775720983) (lf 52232775720983)) (lf 3482023)) (node (node (lf 117108257235077) (lf 918836584605384762) (lf 117108257235077) (lf 117108257235077)) (node (lf 991257) (lf 1044949471014486096) (lf 991257) (lf 991257)) (node (lf 123710025162911) (lf 999906875724562464) (lf 123710025162911) (lf 123710025162911)) (lf 3277151)) (node (node (lf 10478020867438799912972) (lf 9150621005030519259220) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14295801989) (lf 7969849198544423469064) (lf 14295801989) (lf 14295801989)) (node (lf 7584161895) (lf 972891874627551280) (lf 7584161895) (lf 7584161895)) (lf 123151745286155))) (node (node (node (lf 4630618117) (lf 7527109337371195686940) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1130517865612050452) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 7674521155976508391444) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 1433739) (lf 1080962874132135988) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 138000118186026) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7674728322658879438870) (lf 135804116066455) (lf 135804116066455)) (lf 3227927)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 675614713043927048) (lf 4094124061) (lf 4094124061)) (node (lf 1013431976714764496) (lf 8560054952304818077732) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375481)) (node (node (lf 6375596059) (lf 15704342618) (lf 6375596059) (lf 6375596059)) (node (lf 4765294601) (lf 666609712812425228) (lf 4765294601) (lf 4765294601)) (node (lf 61030076801099) (lf 7969885260326791331908) (lf 61030076801099) (lf 61030076801099)) (lf 1117019160754192486))) (node (node (node (lf 1122439) (lf 117658213859356) (lf 1122439) (lf 1122439)) (node (lf 8633913991695816810634) (lf 1130534358420930582) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353681) (lf 8560036929110215540756) (lf 132506252353681) (lf 132506252353681)) (lf 16712130791)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 118755510911024) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 8560036932408750424090) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 18143619751945) (lf 14362001472) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015844192430) (lf 6125057697579801018376) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638225061) (lf 7674737338654227218470) (lf 15638225061) (lf 15638225061)) (lf 810731505138958360)) (node (node (lf 87046200935750735069642768) (lf 138002266234954) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 7305586270103599759372) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 8781650087062056714310) (lf 7584194605) (lf 7584194605)) (lf 8633850929201975492632))) (node (node (node (lf 352267) (lf 8633913990591875072044) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 137999849668640) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 8781541973183208931348) (lf 963886882651390098) (lf 963886882651390098)) (lf 1007707)) (node (node (lf 12013723795) (lf 8265105215404137693238) (lf 12013723795) (lf 12013723795)) (node (lf 4362526773) (lf 1130522266879852612) (lf 4362526773) (lf 4362526773)) (node (lf 52232909840411) (lf 104457765781536) (lf 52232909840411) (lf 52232909840411)) (lf 3260743)) (node (node (lf 50031738724379) (lf 963882476483821644) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 765686706665242632) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 8781587021274110623786) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 98965375156276)) (node (node (lf 11611185285) (lf 1130525561388253192) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 972854491231813644) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090855) (lf 1008889885857677336)))) (node (node (node (node (lf 1204363) (lf 8633850931400998748188) (lf 1204363) (lf 1204363)) (node (lf 860199) (lf 1130534357749841932) (lf 860199) (lf 860199)) (node (lf 5302214727) (lf 7969885229540465754124) (lf 5302214727) (lf 5302214727)) (lf 62129454063665)) (node (node (lf 7526974222789667537028) (lf 9150638997438796218412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 1130534359360454692) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 891795194289455126) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 117110136283269) (lf 117660227125306) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1130534362850115672) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 999907975236206624) (lf 123160269275294) (lf 123160269275294)) (lf 3490145)) (node (node (lf 86321998758028) (lf 9150593984532266614870) (lf 86321998758028) (lf 86321998758028)) (node (lf 6912925767) (lf 8191237149027105013768) (lf 6912925767) (lf 6912925767)) (node (lf 8121098345) (lf 1071975465952673840) (lf 8121098345) (lf 8121098345)) (lf 1035940073810214988))) (node (node (node (lf 13221568645) (lf 85767947288604) (lf 13221568645) (lf 13221568645)) (node (lf 58827831861283) (lf 1130493676490096662) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 6125012668180596998164) (lf 1712209) (lf 1712209)) (lf 2056403)) (node (node (lf 1695879) (lf 9150503893848021368884) (lf 1695879) (lf 1695879)) (node (lf 93091568025196665124454420) (lf 1130514568553513002) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 7969885235038023893014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162395)) (node (node (lf 7896026205551489900678) (lf 13690830912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 7453160220494521352200) (lf 4094074925) (lf 4094074925)) (node (lf 123709823844560) (lf 765703199339659302) (lf 123709823844560) (lf 123709823844560)) (lf 3473785)) (node (node (lf 10671579287) (lf 128657893703776) (lf 10671579287) (lf 10671579287)) (node (lf 7047159879) (lf 666609713886167052) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962059) (lf 7969930296323065118788) (lf 131407411962059) (lf 131407411962059)) (lf 1117024657037197323))) (node (node (node (lf 1122313) (lf 8855491083462813499420) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 1130496975293464602) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966672) (lf 855765297221992468) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577781943)) (node (node (lf 9731940489) (lf 131953475846196) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 130849736343600) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 891797393312710682) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 5972959257) (lf 1117015860944044096) (lf 5972959257) (lf 5972959257)) (node (lf 860289795624386718) (lf 8191093033839028895752) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906414757) (lf 8781587019075087368230) (lf 15906414757) (lf 15906414757)) (lf 1053925885017407512)) (node (node (lf 2886000675) (lf 1130488177992351752) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 8559964867118130970636) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 8781623070961850581072) (lf 15906726093) (lf 15906726093)) (lf 7896017195049270280216))) (node (node (node (lf 1400971) (lf 1053936877918748716) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 138001863180320) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486509076) (lf 8781623037976501747732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1711434936395595836)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705079) (lf 1130517868967493702) (lf 8120705079) (lf 8120705079)) (node (lf 15101305037) (lf 118753161773088) (lf 15101305037) (lf 15101305037)) (lf 3260747)) (node (node (lf 85232590957989897477251082) (lf 9150593979034708475980) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 855758700152225800) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 936853181466918960) (lf 131407277777063) (lf 131407277777063)) (lf 1035927979182309430)) (node (node (lf 6912663591) (lf 1130485979237498892) (lf 6912663591) (lf 6912663591)) (node (lf 12249124497688531386380) (lf 7305676342096147333132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 132507192058031) (lf 10201071640))))))
set_option maxRecDepth 524288 in
private def p23319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa731c05114b2278407580d502a2398673080aa9cbf1cd435b4e5d86d22a22728c05b00d5391635b87350d55242e03d8e4503c2010c02d82091cba397c2c1806b0c7e18d425f867d1ca2014411689e113be27bc4f389f706d2109c24f814d1216253c0bb8e369cc31ab470b81269cbf01ac116822f13f139767258a7b14c22adc5228adb050a0144075814d0852049c35b868f0d5602ac0698e5b80d627a272cc27f1c8e27cc72bc0ab0c36395635786e3854a1a4634886e29ca708b44ef4e51845a2772727ce4f14de06ec51d4e4f836606dc5294e4b80ea01dc52f4e4781ba03544f94897912e393253aca6103662912513c7430d69225e340829300f63914137805b022602bc0d481c9038a070444b8077050a289c4528e4a944f2a4c51f8a5b14ea2a7406c8429144e053444c4a2780f606340c7809d0082289a44cc0511131225e0e081c5039206a433e8ab714be290c5628a7904fe01d407580510852036405586ab0d1e1adc72383568d8b1c94362468d850a01dc33d84230b76225c12186d90d1a1aa405580d914b213dc5444e4d852638f2725c223045227a2724c67d015e0d6a722c67d0cf6079412d4dfd8ad60e82089ce451c7e016c54f81130d1208a46fe4e3f9c8a38fa723c2cb029a049a722cae11c8a08b44fd4e458226010c02b83d49c87015c03341139136044a720c7450d8138fe55a8213153d226e340867d0cf609c413a807f051e1bfa3eec2750dff078c12d46898cfa1bea1b7c67b1c3610142018b0715f60ec458d42398d8208de3a286a88227044c4468ac900ee2a343ee889b015e02d40e481c503822c8c52b8a730e7e05343e880eb046e033406980db143e27ec58d803901420fcc201840716222bec27b836f02fa0f8c36287250dfd08de02880770cfa19ec34480ab046e08e4498468981d601443444e3780ee09e41b480d91c75226e44d8e3705c62ad410b8ae09c7b19f41ad4e3b83aa02ac3e9c7d30d9138e60d0816300d138de44d867d0c8218d41788e3585260d6a6fec9fb114b00e403548a18cfa061e03e81868fa31f440c8807b143d226e33e83568e5b190431a805900b60bc4396489981d602ac344c6a70d521aac344868d0d1e1b2436086b703ae05f42868128912b070471948918d721c9436a488d8cfa19ec40ec07f103921ce20183ec8fab19f43ea481d851e095a3eec1a90cfa06ac0d68a7314ae15de03e87d48227044c39685768fab03d40c547d38e861a9a3e8c18d031e064451c8a1f0eeb010404e473f8cf61094210873b960e386c588472d8cfa02ec05e835e8aef044c39d85770e5a27ea2bbc57700d51cee33e80af0e6f02c41af472d8452087454f8ab50e57016c149869b83c2081a089c11313f6015c34d4113822618d433681130b4e08741148ab5153e1a5e02d829303c20822311c62306b31a5c396411386b2044c453469b8aee0f5633e872a8227044c33e877507aa1944329889b112a169434d89fb0aee1cae03586fb815e02c41ad469b914a18fc31a80650fba1394099889908922c6c6fe84bf0b061a5610e8ab48aef1a0431e803d007e159a1eac1130982165433d88a10eea1a0433387370e7e1a6c34b87230df61a5445285a5113615042bb872b07aa10fc31643d593f61a0431e8b1b07aa038c1c3806b007a159a395c21915c11a562ca81130982199c39d86950e5619ec45085cf0c460a8c442435986b2168c59243598c7a1a042b1856100962c941ac8df9046627ea1accb250d022c6c31488a30c3e2b82089c3590226229a3e7c03f1bf1199606f806a822719940e287cf163e0c5c3e8812f1c6629cc341867d0c7e133426a889110e622340bb848d022620723e8c4cd0fa51f3e58f867b0c7e18d409981351c6a2c1c25c87cf1622020421a83f106ea0ecc57d47cf963e1f5433d83170fae0f7426a83b30f9e1f441c88afa9c6b38cc5398b1f0cf6386c25a8b11164613dc3eac4dd0fa938ce33e874180fa062a332c741163e18fc31a82e30526295c3328b251c6612f45838499112938ce02d85831c6600a41044e338c7e18d41d483ab087212ea3a0c6410c6a0bc21acc6350cdd0d5e1ac80c106ad118e33e867b052e183c061835a83d31364224859d08c5079e0f381e90c911a6634c87409c6304cc1784e2f822238b2250c655073e1282716c2a9058938ae32d866e9c531964273866e9c4f044439ec2ab05891c3639e870c8b5316a4712c6570cd91c4e3a987129c470a3c129471d851a0952231c6670a5e1cec39e871c88b3116405984629c43004c01383989c3f0ca4196807f03c60a3c12a4e1d80ae01b270dc08108660dec1f8432d8cfa0cb270cc6f71c2f1c9435c4581875215e42c086489c2b0aac1614e13817202fc0154e1180ba10cc1d34e0f887a031a706c0f308ed382e27f840e9c13195c3384e07882e112a702c0ed0241380e27f84129c0319ec33e89309bff015c0354dfd885e1184057851e9be727c427b89f68a3b02041ba8df28a33147406185189bf710b42304df980ae37de071806a9beb015c07180689be7100421583ea9be310b41d34def83f207cc0154ded8a0e1a1a3a3c7530e8d1cbe0f282528dc319fc370872f0e9d37ae27f86869bd3191c31c81bf03820bba6f3c0fd030911c62378471005513ee33b850d08d613ea333c64b0ccd25fe222844912fd) (ReplayFast.packedGroup 6 0x160c1158b24952f162c7708a9704562c12524c1fd02ea05643ea8a411446290c5248a4d0b76295c7708a5504622912524c0c3016a19ec70d83f114960dd41db8a489dc3030c060867b0afe183a0fec7d503fa3b5610c8a4483fb017c0fe85f181a63a1c53d41fd9daa1f540e086410c6a07f417a817502b2070c0d480c30182013c10c821515b629ec37f85f10e4a3b6c47d4edf88521cfa76eca831c362a0276dc6cf0d7206a405a804f0cfa052c093812b01ca14340c4818d03ad3b6635687250dd13b4e0d480b5009e19f40a5812703aa03947694ed784322b2a3e9c0ab0fa6076a76ac1c10faa08645494ed3831a0622767c1c114fa052c06981c315da06a4027867b1d9e28bc0738129093e2b9470d8ae700f23b4621080aa9d9f070453e80d303862bb40d480c3016a013c33e819901de284c0c48073031a02ac210841b084a3a7c5734a9395960b5c52245f18502077c03b867b0d5a1b5405582010ad617c4307873f164508de00780ab046e1a2a36fc7190dbd1bfe33d867d15262adc03f86fe9d973b2c5394ecd80b2071c255813a9d970c7c56446f98dda1be273dce7b01553b2635480aa84730c7c055823902f53ace0698a769ca703a40738a5d0faa290251dcab7063e2b2a511c07f0e9524060ae8900944307840fd49bf81d6049a4a8c077048118a64df80aa8bfb17f431e86350d02163c21686288e9719ec33e874a8fcb013c06981ad03aa049c383ce5f0d99055e71980ef0faa3ad451081571479118e2d3866c82b305643ea88130c8218d433e82ef05e2070471a415994c2394c23181591d5e288a231ca6102b2288c409867b14b2118c3f289df02d2058c7598a3b045e0da4538870712a1118e5308e530266298432086350c7e05a475982ef097a1a342c5846292d30ef453549478c8218d41764861877a299a383c05b14da125424b849914de299c21c8583075905660ac81010d0619ec3838305061a21840d08969108213a4081894690c3040434186350cf618fc246866f1332040c0d088608e0f040432082c50cf6236a349c6930e0d1d2e0f2828d04b50566080874b02b20af452d8ea71d8f277c3f2c22d14c1056633d87e502b229623a5c64105891d2633f87390e961d22543c0130072069c0c449bf8e4a1ab20aec9bf147a05744ee49bf82a6053c4f0490194a22a1c0a589f480cf02bc05d80668d331a643874813902624024d2ceb314c1204e33d88130606273a409c67b0f7a26dc32086350cfa0c0417c866f1026236c27384eb058a269428c89bf020e0444286818914dd3b1635780aa9d87298c3ea8a468e171d2c3854ec182220b12700cebd1c013afe33d867d12223af633d8901068e25aa480c67b12013aee573842315e13ae603e867b0cfa096412b8025018238ca3eac1bf0fa9066603e867d03313ade03e867d005a00bc5098a2f033303bc0cc81889d6b052c0a38a24951719ec14b84310c4e182a396ca5f0b7629a21eaca8b0d1a1cb410b8223045a2a3c4f2803d07a92a2e33e829715160d6a759c21714b937ce6f989de95170a5c33d80c3038a183c735857f110a08bc1b48a8a9d6309e413d8aa09d5f00ec70e4e8f884a10847474ead844a2a3a3bac0af016a1dd2500cead1d5e27f40c78a009d5f06540c88a229d5b289452c8193140d3aae06c8a069d5319ec303860f0c22105472a4e93815608dc36c4e859d263a145064ea7807a3872752c4270846107420a80571d12286c751c0390cc93a8633d8abf1c362af274fc67b07da3a241f98e9d805a023274dc7350da53a665218a2b13ce3a5e0a381269d2b084410c89e29d2709941308a909d2319ec21184271d1f2aac70d8aa89d1b01440558e4502593a2e24a849f0a462ac2723c0d5019e391c43989d89d1319ec0408e1b07da28642018afe9d0f036406a89e09d0b097c5044747955615cc57e47338e8a1a7a319c6330cfe1d1c3994e8395fe242c58a4e819432242c50e474d8e9a19fa71cce391cf139fe3a286d8921710e44854e7d83560644055808d1cf71a9c3a1869c9cf301ec01c809c9c7301643418e39034b1a0c01c803b034921ce21588729cef108c2138afc8d2702ac34986b09ceb1aac0554e7380a601545544e71959e39be2b98371074121ce03d867b10e539b60a180689cd719f4320863505e20d5a731c371093e0e8272ec02504b5242e25a8522913319ec2118427112f2b4470d8ace8fab01f43ea468f9c362c0a346c89711362234089868d141a2adc067807304fe0a4c33e8a7906ae0d6c17181a9039207045218ac51132297a346c113112e226c149805b0d0619f403b828512160d5c1ad82cb05c602bc0d481c90382068c73582611cba10a406782610d1a28f451d83690d1d39765448a6f1cba1a3e0c8881a8d1b0144142807701561aac34786b71cc6049c34680eb14dd398e0a18149029a28940338e628d1b014433d812702560024075849f0d1a299c70d8a689cd7281c4ff8a1d14020364028814d085239a60758e609ccf00f46fc4e59807a37fa72bc0dd083a395a72ace550155393601e806a9c93396420e89f29217044c44b890b1421019e01d806692170a1403b82930cfa29ec1ab835b019a0b8c0d481c90382291456d8a611133053421481911131225e44b8293022619f47248e4d035207240e281c106ae0b2c4854e659c8a)) (q (ReplayFast.packedGroup 6 0x6a406180b5009e19ec05586a90e8a1b6412385bb1d9d127606080b50cf619f412d82d383c6085454e406185020714030849d05a616e453b8aa5155613d455145b9818208642d9c2150dfd13d61b384f712b512760fe822a80c307f4030822b8456297224dc375076e29921b0c21514110b6624e849b0c650b4e06180c1016a19ec33e83d707e200a41ba825b15760edc7504061885217c40d4804f00ea02ac35687250dd21a9c3a1869d0502071406180b50c7a18d433d82d31c360fb41f8859307e60b641ba843f10e60d840308a1903223a7a030c075009e01841db8e7d14290d8654083b714fd0b6633d8281038a10a40d4804f00ea02ac35687250dd20b4c70d82d9150a0ef454042d98f520a04341853b0cf602d406181c5085206a4027807501561ab439286e905a6386c35387430d3a19f416c831f069624b449481d10a563a7c2b98aac85b32ba41de8ae485a706a433d86e705a62b9c27b85bb136d0b4e339867b0cfa0c7c1a58927069e24c41b084f709ea16e42d98aab13ae0b6416986328dcf19ec33e8a7d15060c7c2dd84f712450a0614086e68f530a040e386e79daa2902351c67b0846109c76e469f9db202aa140c21d05011a6e0a889be85030a0453b429b8cfa23ec1a3892685030a040928e6a85030a6c34d828085371a6c09281fd03960a6c0a581a9009e297455280eb137e1a7c3f286b7141606340c7873514521b9c3ba86a315420a0c361c31f06911a6e168869a8d4709a4112469f83fa297403a829b0296034c0d480c1016a013c33d867d0322075434f86cf063e1c9455086a304ae0974016808a8d3f03ac03a86c302f50a6e33e829b05960d5c34f82d70f5204940fe81cb152a2ba45248ae3076e0f2c5728aeb095214cc28c4a95877a0f447298ae509522baa524c1fd14c603ac03a81250396052c06981a9018602bc0278a4902521ad43a1869d0d922a540eb852508b60fcc2038e9d14252a5605780b5031e06445178a130082101c04f4a49818602ec24a85190a662bac24c8a4915c91ea60fe867d05960d5c16b8a6301d604940e5814b01a606a406180bb009e06343d481d70d9a1cd435b8129092a14647298ae90a662bac24c83cb1529394e06180bb077a0f1c54acae515c629261b983a68f531a0c0fe81a30cfa0b2c1ab82d7024a072c06180af0a4a14643d48aeb09522b941db83bd15c62ba4203845a8f53149406180af0a5a2ba41e5845b080e2b8a361c6c30d821cd43a286b70d9604a40eb84950a4a146234fc67d05360b2c1ab869b859e2a9214dc14b01a607f40d4804f0502297403a89bf0d721c94356869b01560a6c551469b8de22ac40e487a915490a060a580d30352013c34d8075137e1ae439286ad0daa086410a81a90186030433d86ff03be0a040558201113215ac3078ae08d3707f4115c21914c107f60d480c3018202d433d867d0382070c0fe8a4904561a6c5528ab114ee2a545508eb904b60974012802903120fc40c68aab00f21a7c3d4c36715451a7e0a58a971d6607543f286cf1ca61c9451486a30332022c505469b9492070c3ea80c3018202d433d8a231d1e1bdc34d869e8def1a0c31a867b0c7e01dc039807914f2283455f8ea11c3621cc24f84bf0a762b0429587a88d3f288c0e081a9009e1a7c55c8a7901a63adc37b80aa9d6f288c512c27d156d1bde5248a2314f2034c0e08ab904561a9c35587430e6a1b2435b8ed306ce2ada34fca4902a217c41158a49038206a4027869f00023adc09382831cc91a7e2f88e8f045629240e081a90186030405d80b5009e19ec33e869f0312009401380e507e2049c35c87250d5a1bdc0558283050a08245738af10ad6162c7318ae48be3017c2f8469f80be17c40e08edb031a3a3c115817502b206a402780ab0d5a2894392869f0dd2098411d834f15953b6e1418279159528961158a4903821f540d4804f0c8218d435586ad0e6a1c9435b812701ce289476d82ef11f52896503819914491a7e0658e8f045629240e081a9018602ec027808b0d421a7c39a87450d6e1aa409580ab092a127c141828515ca2bc42c583ac9d1f288c1158a49038607040d4804f15da2a2456280d300ee0a0c74780ab0d4e1aac3a187350d921adc1b28ed29d1f070c06180b50cf63a3c767cb0d1c360fc45818375076e2be2115ca490386070411582cf15d93a3e06180c10cf6107c2118b0316462a3e2c5860e845707f406080b50cf619f41158a951542096c0f18225951e08945514a9583fa1bc452481c1154a3acc0ba81590352030c060804f0cf601dc14180ab0d561cd437a8a95155616ec55a860f0ad6398c554857d156608c45514a97805a00bc505819914512a560fe80c3016a19ec70d83f115520dd41db8aa68de319ec747422b8186030405a867b04561a6e21084290836109439f860f0b163b8457e8b0515fe0fb420083cd15e508ae5118a4903822a5c37886f50dee1d0c39a87250d3a1aac35c869b152a2ae4767828515e208ac7708aee9dc70a2c5644a95859e292234dca4903821a6c1678a948d370b2c06080bb0d3537f61678ae6952f0b2c52481c1009e2a5c16780c3018202ec05a867b15ce386c1f88ae500520dac24f8dfd041d2a5e5118a4902ea05640e08a970b760b3c55c4a978596292406080bb009e081c10681e10ad6398c54b8b07153e) (q (ReplayFast.packedGroup 6 0x1a9c3a1869d0c6a19ec10a8e1b0c7a164c040867d14ba2a842b9892d02ee0ef45608b05085600b450c808c8063020403a867b0cfa2b2412b825b04ba00a40f183ef153e0fcc1b78031011e287a10ac4f7042a3b3c27b869b157e085413b81791dbe06dc03a804f063e2b4406a80ab0d5a1c94374836306951a6e10a84f71d6d08560bc84f71622085455f82851dbe06dc03a804f0d3602ac0698a828d3705e427b8215157e06dc030804f0cfa1aac39a86b71dea1a6c5734ef58d5a1c943748b11050a06dc18f834b06c62b4210ac4f704293b3e573829314493ade05b8ece842b19ec33e82148d370d7c165821d15560b8c34d8a8e9d3f0b345554b21810210dc33d83f1003a100675b860a82f305e474f8401086205e433d860b0c4e2b6c1188b20880305e42008e9f852a3b82200c179162a100433d860f02f20ef4581800d0afa2ac41108b20880305e458a843b077a2c0a0bcce9f02f20a5406280b709ee19ec7748e1b07da1004779ceef1d1d3bc606a80cb14213bbe1db8aa704322b32776cab71dd708645504ee9852a289274fc179052a13dc33d8a251c363a7a773c3c715e53a7e74f8ee5955a3b5610c8ad29d3f0ef4747caa9161f0864567417989ee018433d8e8f02f126fe33d8b0e82f31a0433d81791dcd1b9e10c8aaa82f305e437384f7087610dc57e8ed5137d1b9e27b80610cf61b9c747c4310c161bfc587c08107e2007475b46ff886219ec30586270dfd1db633d867d00fe096c00d8e9e8dcf1a0433d8ee90dce0a0c3b684f7036e01d4027867b151e2c2406b841b01561aac39a86d31d1e183c2b583bd15fa003455582d703be08023b6c4f702f20184340867b0cfa016458784310c163a7c75b8abf15a23b94063807b143609c4130876c9dcb2b4455f86810cfa03845418edd943609c4769c2610d1d3ade33d80811da60fb274fc6810cf619f403f825704b6031c0f18eb6961f1a0433d8ee909ee19ec5848e9f0c1e0ef457e800d0afa2c3a74fc4f71d1f2c2421d83bd15f91b9e27b86e71cfa3a7c75046e78cf619f455f821580fe1d2c747417982f2085414b8edd15d90856030867d1dba0d6c576417982ee05e403a804f042a3b9421f8eeb04ee0a5c14887a915721b9c56580cb005a098473d808a9dd73b9421880610cf6182c775808107da0fc422a801d018d3bae77284310cf6182c31384f70dff1bfc5684ee5842a1a0c340867b1dca020421b83ed07e20dd420980831dd60a5c3d483bd14c93bae340867b1dca3ba621b8ee78c16183c2d2862e9dcb085427b80610cfa2b9c771c29706b53b8610e8ab09dbb19ec33e831f158a01fc3a5829105a7096c1698ab0961f2c3c1108aaa9db310c431e86350cf619f414b8a8b06be183c17185909dab018433e8ae7052e0d7c1718a249da711540634ecf8e96289610e8aaa842b13dc33d867d063e289452e807f0e960a4412d81e31cfa085275bc0e104e939f633e807f0cf60a4412d8029086e0fc210ac2151555289618f8425073613dc03a804f0cf63a7c21f84311d662afc53c8b0501020fb4069802d07e6289473e4eb3886218f431a867b00fe1d2c148860b0c1e189c2c84e9f89ee1a0c340867b0cfa3a74040843707da0fc401483750826020c1de8b050522096a74ec67b0cfa2afc03f874b05223a3e12d8aab03c6085610a8a989cef00345674e539646127c52b4a13943e21cc58d47a995da2ba450984f70f512c165628a0d158213dc4398abe80c3018c03043e780160f9a57dc67d152b0c7c49346b18d6202aa1f0c31f0cf619f41f04a8f94a613dc5264a739d42108c5644a498c66292239dc67b0e75299633d8ae515da386c27b8ae694bb3a8427b8ac494932ae41428af094330fcc1f64a15944628261de8ac093af051c094414b809e052c09449bf8c7e142c31a839b097e19f4493891f09ee127c526472d82b21cb453943e78b760f9a319c2831dc507f61db8aba80c3018406180c1045a07f456586330d1907f6030822d018603040fe889915c218ce770800d15ba0f0c56743e18b7624c2006c67b151d002e141831f001600340c083e1048d07f60fe80611446392c1168ab7050606a402786330155243e1e18adc8c671ab439286e903fa08b45308061035229ec5118ab705060c7c1b2834a85b708c458242d585b60b5431947e59cee2c1c20f8b108fa31a9c05547a990e62b9a37fc231161d1bc61188aee8d1f0d9c18f886e85033b6c13e8ab880c307f40d480c3018202d402786830cf619f43d48281038a018430586110d1e1bfc52e8a77154a2ac4378807501a62a8c1b38e550462097455982570c4e2a8429d8aad063e14ac487473f95ba15f456746ff84320884061867b01820184305860f15ba15f43138acf077a2b4a373c67b084210945738e1b15c91a3e14081c50d1e0a1c13d8aca8d1f0a040e28aa504fa2a8a030c281038a018427ac4f505120a2c55244f5956a0a1c57840618be20a040e287a9018202d433d867d00c22ad45468af1164613d4564825b03c6085454f44f583fa29cc03a81a9009e1cfc05586a90e8a1b6436080c3015e02d433d831f03be090412e87d102fe13dc5888e1b07e22c1c24ec375076e2bea030c5f1050207143d481fd0cf601845588aed14de1274562831f09ea108c21385b98d1e2c3227ac49d158a077c0fe8a6f00ea) (ReplayFast.packedGroup 6 0x5e4016806100160f8414c851f0d370f041de8b0b0a662c2214cc17900160f84016842f1259002e01686810cf6002c14c8b11087a0a5430586ff0d2b183c2bf862e853300b40308867018a0a5428f83c1077a1a52005ca2502f20a0c03a81b5009e02ac35587350dea1aa43a286d90d8208d41a2802d00c219ec00583bd09721a6c291851f053212541d083c3078215ac3028ee50a66189c58e492d877a2c22433c179050601d40da804f01561aac39a86f50d521d1436c86c1005a002c1de869b80c2013c33d84b90a46147c24a83a1078215ac3078695963614cc58f44b9885e10f458d4179836a00b403a867b02f2020470d84b9042a1d2c73e8e8f084e1a5225cc061086a148c24a80810cf60fc41ba836b1c360d1402782150e9639f427a80ab0d561cd437a86951d1e013c1d083b70ae62a9a10ac43507ae08547504179805a089434d8179084e108c539807f0e963a4410c8ad082f31a6c14581b5005a01d4030804f01561aac39a86b702f2288c25c8abd121610e4521852301d61254254812902a62b0a25cca2309720856030851f07820ef410a44b9885e28220bcc69b005a12e4433802d036a0a2c03a804f01561aac39a86b702f224ae030804f1552242c21c8a410a4603ac24a84a90252054c55741798516013c05586ab0e6a1adc1a2806102f203142918495161e242c2548219123f013c5498ad9148a054c095417980c21a0c58784390a46147c3b6817890cf0a2c0da8a2500ea01843d48aa310ce031428f83c1077a21ce55785331559219e03f867b0cfa096c0f18eac8f530dc402780ab0d561cd437a80610ae60ef41d084950a4610bc76a44b9851601d40da804f01561aac39a86f500c22afc55087a9157a242c21c84b914851ea6030804f06e215cc1d083bd092a2b0421785228d3700b41128ac900fe1d2c34a44b98a4603ac16b84951d19089633d843d044a288c14a800d0c1e2af42bf83c3158d0896030843d069e089420282d31dd910161b78afd157a105c7598afe86df0e6c20f8419157e3acc584434f84fa0a1c551422580c206d403a804f01561aac39a86f5044a3a3c1a5c43d0a4612540da807512160b4c550803114850b4e340867b0522182c307857d0eda18ba112c061087a148c24a851f009e19ec74e8371074215ac1e083bd0c1e0a4410acac10a662b0a0bcc4a90a7d00c607582d71d1900b601680310cf6386c58183b7077a2be428e8b14806300b401880d31511032e2c98573125500c60bc802d16462c34211807502ea0184027867d00622bb40658ac5050a0874558829306be0b2c1718a8902b6393c7348a8e819719ec33e807f0e960a3c169403182f200b4591803114460f8456240319dc200b60bc821500620dbc112802d0196035c34687a8805b00c40bc821506de08940fe828501023b7c0db8075009e19ec05586a70e861a743468acb14ca0ef4574802d0f5108960db8075063e247c040867b044a03141f8837500520a0c11a8e1b1dbe013c340867d0156101435686af0e4a1c64374872709720d3c1a5869b10e609c443d892d0be6219c1508ace925b0b2c02d856b0415219e2f982a1076e2b32112c063050608d433d8e1b1dbe018402786810cfa02ac35687250dd210141a584b90d3621cc28e822504e224d443d82a1159a0edc567469b86c62b4a25cc67b0cfa386c340843f0c5a24d430d83bd159d101676f8283009e02ac35387430d3a19ec70d8b0715c20ef4040867b14262c6c016c26108562864016436f842a0dbc040867b018a0fc41ba8e1b1de50dbe10a891f006205e41b781fd050a19ec10a8e1b1dbe06dc03a804f01561aac39a86d31d1e0ef4202851d1ddd10161428061009e19f45568ae903be15cc1af82cb04010dbe0bc821500620c7c34a867d0cf624c431a8e1b0c7a164c49685ef126a1a04030862d044b10ac4df403180c219f40188225144638d455c422580623bb4112828f06c33b5c55242259dda05e401881fd042a020433d867d10ce096c0f18361051208921b0c67b010219f412d802907de0fcc1f8842b03c6095c12e86351c3618f42c98edf036e01d402780ab0d4e1d0c34e802d06c2101434d41fd82262bc2018c215010219ec01880c507e20dd41b78a2303fa29721b7c215010219ec01880c507e200a413b80bd0cfa0dbc12c84b9123f035406b8ef110e62b4a25cc25d02f218d433d82151c3618f42c9808107e20dd401383ed1dbe06dc03a817500c2013c341867d0c7e02ac35687250dd21a5434d8873142a24c41a7892d059617bc49a84511252143448f84bf097204e40b281a3140220f250ac075009e02ac35387430d3a19ec04083ed07e605dc0488a0b0432284234dc6830d0219ec33e84130c5a026c34d8177126224b42f789348d3719ec34d436f82f2297456483bd06de032c5824031842a219c0188a2314ba285428e81fc90cf0204030867b0cfa032406a80cb01ae2c1412d801b018e10ac569403182f20d1427a86350cf6085470d863d0b26020476f81b700ea013c340867d01561a9c3a1869d00620dbc12b825b0052078c1f883ef0856219c0bb8931125a17bc3168934805b00b4047486787e6097402780ab0d4e1d0c34e86350c7a164c340867b01220d8404d862d0d37219c43185ef10b90d861b08a0a86df05e476f8075036e0d1427a804f0156)))) (q (q (ReplayFast.packedGroup 6 0xfc41ba8ee687cb0bd4526831f05ae239a11ac67b112d05e611683bd07da08d43468e3f1d1e05e421f86810c5a01d40ba8061009e2a8c1f280ab036e29d44858ada87cb1aa43a286fd07ca2adc14785b287cb19ec70d8ad1001601d42dd83e5088a26ca11ac43f0d020fb4316800b046a24ac1f6892f1446292403a804f00160ef421f86810c5a08d449281b501561aa43a286d90d8205d448e49258cf607f45728ab90c36386c492491d95923b2c48e492f846a002c1f6843f0d0218b410c892b156908d621f868107da18b41de800b00ea013c33d8acb159e2b8448d81b5051601fc3a580ab15461aac39a86b7046a247c56d892f1269247e0308523096a1254254891e926b06d403a804f051602ac35787190e4e1ab439287170016144c22485f2846b01fc3a58aa3046a03142d9492f936e17bc4dc43ed877a10fc1f6822d159e10ec006887287db0ef421f800b0cfa24bc51182a108760fb2497c3bd125e24d44d7c219154924d6005867d152a0ef449789351dd601841698e8e926b10ec1a2492f8016018433e8acf0876240616989009257186c4dc415d873618d431e85931546057457042a18d0219ec150492595ce16ec4d9491d801601d433e8181124a002414f8240923719f4480ca3b124d1b7656d849f14891ad657d8aca82f313d40bc8e3e8d2b0874551451d8e0e076a24ec67d124d0fb65728a9515790d8629589ae848b1054030851f0fca2bfc28e853315e60f2c580415d8ae626c20a9c08107d900b633d841b082e16e2005c5f100c219f40168e35005a288c24e8245001619ec5728acb1c3600341408ebb02a500b624e802d00c20574747890b1cd505760ae85ed093a002c33d8ae51202386c75d415d801607f40ae81fd05b70a5c0308e3c82bb00b4005824500c2148c28f82db093a149424a807500be19ec5528ae515961a5453e8e1b12160b4c758815d03562b9c5238ab902a60f7c07581df02961ad435c87430e4a1b2436e81d702ee091a16dc49d048a002c1b082db03fa10743468acb04fe054a1b0c49d005a01841228523092a002c1b081fd083a05e4747890b123624740d982191481247620e8075009e02ac35587350d6e0864495491b80ea05d45518a75148a03ac1688e8c920313d40a9c49d005a01841228523092a002c03a804f15ca242c2548a4715d603ac0d9815310f702ac722812886c3091421f849d06c221ce340867b052e182c30786f18c5e16542be83450e7d0d860058360893b00b403082450a3e002c1de849d0de21a341e086948de30e6c01680610a3e148c00586350d0219ec31f82950c16183c2bf862f0a6612f476c86f1159512761de8245001600b403a804f10e607f4213849d02f21bd439a86ab015606ac53d821914ed21ce1de839b005a0184122851f001618f431a867b07821a5414b860b0c1e16443138ee48d2b2ba42998aea893b018428f849d06d60dc434d866b8cf6166604083f0893b109c0308523092a147c02783a1078215cc439434584322aa2122c061018a19f4005802d08720914572835f059610f40fe841500ea013c54081ab02b6127451182e3157a0d14525449d805a10e4747824580c2031433e800b005a10bc1de8ae906be0b2c21e81fd082a01d40278a850356056c1228a2305c62b045278345850a39a2122c3bd005a10bc772417984fe0a2455140cb8b7623a2019cb09163616ec019400b80c6002a019c39b0c7a18d433d867d01962ab2005c02d0d0219ec33e8179046a0c7c00583d71c3610d40198245068a2b3c1ec8e8901060984138887a87b31a0433d843f083a1cec150c29505410d1633d8e1b1d1d0916019802d00c2002c21a86810cf6109c20c824505320a5459082a18d2a182a14cc0810cf610d41f8837500c2147c772853307820edc57b4245810219ec0168435093a0fc2019c02d00c2002c21a851f010219ec1f8837507da0fcc70d8179050606d403a804f01561a9c3a1869d048a2bcc0198acf078e3a24130808e848b0ef41e083b715ee14cc57a400b836a00b4030804f00161054291851f092a149414c824515fa242c2548a4d161603ac0a981290d6a1d0c3648a8303b60d9c568400d852a0032122c02d02f2002c14c8061082a147c2928523063e0a0c0da807500be19ec33e8423082e0f641ef891b068a16643f2866b1636242c25486b50d7211443a18725151a240449786c90dba076c12282a115c1166614a8598868b0d1403086410c6a247448582f51c01247633d867d159e2a0448cc36712211666340867b0c16183c2288aff0afa18ba14cc39b083e10643f28b091dd21bfa005c179050606d4016807500c2013c05586ab0e6a1adc005829907c22bf44858439149a148c0758495095204a40a98b0a8533002c0bc828300ea06d402780ab0d561cd435b802d00c20a6429184950cd60b6c495859900622bf44858a4c85b719ec14a800d0c1e2b3c2bf82da8cd7018414c8523092a013c5838867095203ac0948153163d166601680610532147c2928523092a05e41418075036a013c05586ab0e6a1adc35487450db21a9c3a18705063e142c31a867b0cfa24ac0ef824707ba00c443382210c0a1844703892d0a66189c228866b123224742cc821915b924b67418a4e84430864110873e90cf2c1c4858a56806306d403a8030853310e421e8b068017) (q (ReplayFast.packedGroup 6 0x55c1de869b0972147a0abc67d00fa01840c580e50faa18cc0058159009e01e411080ab0d561cd435b822b0a4612540ab8128845718cc027807901561a9c3a186c9001605643ea82210cfa01f4030818b01de22840c6842f141216ec75a8a8d06ce07520aec5b30cfa01f4030818b01de03943ea839b0fca002c0ac804f02ba01e405586ab0e6a1adc110822b0b76394c4eb8a388457013c51583e7158908862448a5682bb013c55f8a4d14662c3403b8147093e21ea05fcad1156e16ec570402f81ae1f541ed800f09ea035c33e807d00c2062c07780e5004a18d43ea85f107361f9431f802d005e148c28f84bd0a660ef434d8b1b155a01e43d4402f801e13d406b807d0faa17c433e80610316009407280ef005a0e6c3f2804f02ba02ac35587350d6e00bc00784f501ae1f5433e807d00c2062c07285f107361f9410c80be82bb18fc31a839b097e18f42c98079162229345868747093e1eb205fcad11526291436e80791d1900b633d867d018a096c14c400f8016018433e80bf001e00b402d82a1052a0034533807d1142062c06380ef02b900b606b87d507b602fc00780d700fa1f5403088a10be219f40c5801901de08ac14880e5069e013c0168523092a08845508a4114522aac03b814702521ae439286ad07b202aa110c0bf00c2003c06b807d0cfa062c00c8027044208641d48ace8443003c11045b985ae04b21ecc6410c6a0bd4005815907be0a6a016c0bf001e035c03e80610cfa062c00c8027005a2a8c55483a90afa0f62016c0bf001e035c03e87d500c217c433e818b00320394013834f04322b445678a93148a00b403c8e8d044212541d7422b80c21a0433d860f0c16031c378815d8d0608aa007c0bf00c21a0c33e815d00fa22840c5801901de003c1508295018e08ae07081a6801f02fc0ae87d507b617c41158291001e28921edc1b9035e28f2007c371083e01e41a7867d00fa01840c580ef01ca1f5402780ab0d521aac3a287350d161adc776800f005f29045148e8b13ad003e33e807d00c2062c07780e5009e077c007802f043228b2115c39b0c7a18d433d860f0c1616942c8415d817e002c33d8a6101ae0a54307857f046229c206bc00b045502fe0058061009e19ec33e80b9017e031420a8431087a10ec06b815d0b721f540c5802501ca03bc12d828107b62b3c57e8a4b146201e40a380ab0d561cd435b8219024e2aa42f9c2cb040d0f6e33e80c5017201842dc818b004a1f5421880bf0be60f6c2bf861085033b6c1408ab68c230ef458c823115a517ce21883bd1dc916e60058431087621845354515809e295c5648ab5160e06e416b81df0a2a1ae439286d5040215ac1d440d38cfa01f4030818b01de03943ea800b02b2013c03c84230b762a845158a43028e0b5c09386b90e4a1ab405580d314f116ce005872c8973031405c800b02b2018433d867d085e12e421a8a6b1612062c2dd802504b62b0214cc41500160564027829900ee02ac35587350d6e14542dd8aab149a11545194515809e295c51c845515690a6620a80c50172013c02f82991542290c03c82d70156391474c45138372295c52684898b76290a22ac2d71d2d0f9e24f89d687b7190431a82ef041d035e06980d715090b6e24f89d7146d085600580610cf619f45318ab900fa085214cc00b00c219ec33e8a69157e085672e818a82bb06e40de8a530faa29ba031ce410de5002e031815d00160854089868d044a0864748421585b6002a016cad108422b6a005c00b0cfa085454a802c848b0d9c486402d82ba0a6476f802d0cf63aec0fe8aed1c36109c1224299842a057420a806105320f9c02d800d052a2c841ed8ae5083e2b9a1edc67b082a182c0308b21001619f418f86ff12461e241ed80c708aa245a1f3c3e7135e002c1f6c94705350a6610a815d082a00b400580610c8218d433d867d15d20a8418f8aad05322bfc70d8b09084224b474182d705ea239a14cc15d082a0a84016841f084a2c2414c8b1487cf057420a802d00c22b4c1f382951cee2c8420f8ad087cf2b2c0ae800b00c2190431a83e7159e08d42108adb12160bd414dc29b12b50f9e0ae802d083e1094568829915b508560ae802d001619ec10a8edf044a0dbc213842307ca09143518e1b05a62b9a1f2c67b0b710dbe0fe8a8d05a70d9c4ad422591322b8210ac15d00c20b4c55c82151d420f5c210822515890856212836f042a2b12169c4151cfa0b4c20243d984622aca0bcc4950a450576116815d02f21a3434a417982ba00b45698a8b04662b720aec02d15a6002c03a804f159606d40bc8ae1051602ac35486ab0d5a1abc3a287350e4a1c6436086d90dfa1adc38b872702ba2b3c11a83d914460f9c55b43d9885a01745658ae1051606d400580611546247c56d86b50a2a2adc24a85130eda14940588dfb0c2217cc2b583ac82bb05e4005815d1446246a0bcc02d15a619ec2188179052a39dc3058627121d05e60168ad308622b2c0da800b00ea0184027867d069e02ac35487450d8205e44808ace82f32b2c0da802d15a6002c03a839b1d6628ec0c0817f07820edc07280e901d6063456c8acd145a29140b2804909120482016c00b00c2190431a867b0cfa10fc0bc84150832107420b802d0e760f6443983ed1c36242c5738aab07ca08921f6c419082e105433d8afd0102) (ReplayFast.packedGroup 6 0x14c1a2851f0a46149424a83d901c20d2c18f83e707da0fbe01c8dfe87db14cc005867b0cfa27844fa8e8706ce244448683dd07be241c018840713ba27b448583b313dd0f9e06b8053068a0d3c21885230a3e14941ec834b063e14cc53d8ad907da0d94218867b0cfa24441ee8907080e1144566860507920ecc39f434b8862147c2998525069e19ec33e8ab714f22b0c1b380d907da0f9c48883dd07be241c1a58407157a0ecc55d43e7836a01d4320863502ee076436787250d5a02ac1ef84051d7a242c17a43d9892a014c0da80750d061a0433d867d04e2068c1f3831f03be0fbc1ec8401140e0984067887704820f7c749440187e20c7c1ec8683034619ec33e836701b21a3c488883504c23a141ef8a01007a00c44ff81631be90fc6005867d13c23b4c4ec43ef863e19f453d8a1103220d9441a43e7836a01d433d8ab7141a29e40c880cf06ce0f960ec8841107e1b3c1ef862887371ab4055434580a60d3c0da80750cf619f414c8345063e0f6c1f684f715120d9c06c891107be02ac35687250dd20e6a1edc36f15b50d16041843f160a0fb214cc6830d0219f413881a305320c7c1a283d909ee2a247698a1c87b319f4486887506ce098450343458cfa29ec5088adb032213dc41c4299956e283453c8ac503220d9c27b883e848b002c33e89e713d227846f9831f048905661b78ab081af0d14550831f1546035c02b86830cfa056453b80df00720d9c48684f705322ac21cdc2cd0d850dbe27b83ec868b035c02b834f0d06056406f803902fe0a6621e851f0a4614fc272806882ff037c02981b500ea08d418f81df068a1aa43a286c10db2090412e8e79053206340bf817b01d62a3a1a2c2db15a62a1458a80d91da10b6e20b80ab01ba036c53d429981be38e211ac6830a762adc53c8ac5158208ae1b384f70a5625620acc6830c8218d4340840f0346056421e82158a3e148c29f84ab05ea034a0acc68104e21a0c33e853b042a0c7c0ac84f71072245c490890d10ea02240e88a06842b1a0c29d8ab7141a29e45628ac107ee0d9c295893881af0d3c0da8075001627944f989e713d2014c06e841701561ab439286e9063e06d4005868313c2035c1b3843d0a3e148c361853f05ae12ac4ee415d832220ba0a3c0af0176002c45289e681a71a0c340867d081e068c0ae831f01a6085416b8aad14ee051c50542158cfa28f4527814713fd05765608a791542283452183f703220b5c41841598cfa28745448b15028f06441fb883681af1a0c29d800b0cfa37cc4fb89f313c214ac49040d38cf619f447488e707ba2392065c31f0195018624f8976809f006c00a806a805f39ec047402d95da29f4341867b0a762ba429589ac801f0c7c27b849c8017003c030800b005a00bc346402d80160204030867b0cfa035c0c5802707e20314016400b801e018433e8e3500160564007802d051e0a5c05f81131dda16ec373402d8cfa01841ad800f80160184027867b0cfa003c5318ec300fa1f540c585f1004a009c07280ef005a2b9c70d83f115ca031420a8437085610d410a825b14922bb403b81bb02ba02aa016c00b001e3b0c531867d00fa01840c580ef145e051c0728019004a17c40ac8079005a2a945118ab9050216ec0fe829502ae034c0d68a7c81a7013c06980aa82af105420f800d15c9034e02786ab0e6a1adc2f98126805b3b5c007c00b00c2003c0168a23050200bc06981af07b61f5452c40d38cf6386c04083d70016018402786350d0219f431f80d30e7608d45338ea101aa1f540c58077004e0fc41f78415085610d41f980ab15fe18b41f284bf0d4e186c495874313521c14286844a81a719ec0408061009e19f40ab80d3031617c401380e501de0fc420a842b086a0574055807714861bdc562415d809e1aac39a86b7077a293c16d8b1481a7002c069415780161f54069c0d3093619aa069c00b085625a2017c05b0cf610dc14a8401054100b633d800f1c360f5c0168345046900b6007867b1c36020403086410c6a19f431f80d70faa062c17a802707e20ef42158435149e2ab458a84bf05ae127c47c400f80160564007802d144616cc3ea8513001e00b451185b30cfa01f4030818b01de039401380250be21f540058159017e18cc017804f00be034c39d8afd149a28cc55f814700ee055c05584151dbe2c3429186a309520d9c0b687fe82af016c02786ab0e6a1adc0948127092a0b2c0ab40d3801e00b451185b30cfa01f4030818b01de039401380250be21f540058159017e18cc017804f00be01e411080d3015610543f2842108460f7c51c8b23028e148c2548a8d02da0d9c3fa40d380160564511822100b6013c02f86ab0e6a1adc06985bb157a28ac74c8147059604a424a8157840e03141d340d38d561cd435b805b009e28e45838147025208c424a8b250b060eaa016c0d70faa0f6c017802d0dce08d2016c00f09ea00bc06b807d0faa17c433e80610316009407280ef005a002c0ac80d302ae089421183df06dd055e75c825d00f219f403e8061031603bc07288a1031a17c43ea804f01561a9c35587430e6a1a7435b815704322a5c0458a0b04d23ab20abc04f148a28b422a8aa281a719f403e8061031603bc072802700321f540698514805f003c0058159005e288c2d987d50be202fc28985b300c218cc1cd87e502ba))) (q (ReplayFast.packedGroup 6 0xa540068ae5005a10c4305862715de0ed43e78ae2805b055c53e81ab159603645118281001a2b9402a80ab0d5a1c9438b8ab913aa1a0c339867d15d20a8421e853b15da13dc295802d124214442da85bd063a0c8416c400f8036288c02d800b001e27c45418ea301ad003e00d8031001e00cc18f80cb00d101b609780fe80d3038c728403381c6288c02d8ab714f20d9c4528a790d06068c0ac8a0c801f006c0188a2300d200cc18f80cb001e016c0358683015e02cc291851f0a7e139403640338d0218b455b8ac914f22b041b380d2801f08d4007831f15b62a241b3803280d3006c0188a2300b619ec14a80690862038c3058627017e0c7c6fb80cb8d061a0433d867d007600e40d2803f1402104441c883b07ba20da05fcab7158e089c7268a9080d3006c0188a2300b60a84059843d068900c6511800b0cf619f44f389e913c209141f3831f028e0d9c14a843d001a244448682a10c1627bc1ee8627120e27e420383b513d9003621d800c8037269400d8aa5042e2b2a00dc01b069e190431a803100d22aac5688a8300a60d9c06c80df161a071c17a8299149901a601880af018202d400d86410c6a19ec33e81d9038e0bd405f825704b601a413480cb14ee29ec51e82d706c623ba065c6410c6a0bd414d84f90ce619f40ae83671d7e032c2db85b103be274c52088ef05aa0c6c48a41df842223bc16b8a3e8197089455a40bf8c8218d417a834f0cf619f405f81df14ee29e45468a3d05ae032a0efc29b036a01d41b380d91d7e0f7c110805101561ab439286e903be16ec14c8aa083bf06d455a8ac905ae1b0a05fc0bf1c0107660ef83da806719ec33e890d122213dc2dd8b228063006c1a781b500ea002c01889f115562b445888a8300a60d9c06c803301be2c340ec8083048e147c12086cf0e4a1ab475280aa83b32a0c3418a1b0346056206fc00b13e2015c54181b500ea1a0c33e8edf0156256c48a86a702ee1d0c42386c9034a068c0ea80df1cd900ce5688a8306ce19f455f831f122900c600d803303b2077c10a803106c629dc32086350456242c17a8a3d05330b5c477422b951a29dc31e86350b262a042b9896480630d3c0da807500160d9c06c8031156a2794748822b0a3e090436787250d5a02ac0288e7312162902115cab50d0210bc31680d3155900c606c8367036a01d4029822b084602ac35387430d9200c412382410a3d091e029807f0cf619f4062842f04ae09741348e5704222a6a018c1b500ea0364029842301561aac39a86f506ce002c1238523092a00c44ee890b1cde27ba123c07f001619ec33e80c5085e095c12e8e488457014c06c8367036a01d400589fb0456147c291849504821b3436787350e4a1adc35680ab083e219c07585b88483149406f803900ae39b40ed422b80fe19ec33e80c504ae09a4112c211153d0856285834f036a01d434181a300d2031428f85230a4a125410a8a77151a1a8c5038053019e02ac01886ab147a1cd448586f51cde2a0210ac1b500ea0d9c06c8225141606443b18214844b06d403a8053042a064450f8423006202ac4ff86ab1d021cd41b885730dea0e8210ac67b07c9077e0ef817f001627846f982d283bf1a0c0d181df06de2a220efc36706de056450e41d9869e002c4f48aa314f60894570805706de2b6c7518053036a01d450880cd01561aac39a86f500d203142918495006229144858e7080d301fc340867b0cfa1f7412b4033803601a40a3803302ff037c1f740d38c3625ba019c01b00d21a0c340867d04e2068c0bf83f101a60d3c019842f0a3e148c29283d88067006c0348683034605fc06986410c6a08540ef8053063e0d3c0da8075087207643a286a905b600cc57f41d9863e01d436c83e10482098450f417f94f228341b381598322211a0a3c00b0cf619f44fd89e713c216ec18f891881a707640ac8299048a0d3c0bf800f156101a633d867d017e28ec498401b80d219f4148867b00fe096c0f1801b15562b441088a98803719ec034807f052219f412d81e30036005406980af02ba01ac0a3415d803600540058e5a81a71a0433d807f052219f412b825b03c609d400d800b01a610f406380df028e27a2069c68301a6051c06f80c7086214ec0ae8aad14ee08ac558415d86de084454e414780163a544f240d380161a0c4f48a7b15b6037c27b80c7086214ec1b08ad280d301a4069800b13e202bc05d8a83114a035a069c069015e02ec32086350696071c17a80d3028e0c7c452800b0cfa27944f489e113ba0d9c16b88e281a7190431a8069017602bc061867b0182183c305834b038e0bd414d856b069e06d403a86830d0219f413881a301a6189c1f6831f02ba091c1f8ca771da6282a123c05303be091c100821b05ae2952123c1df00a61b5c36987190e6a1abc36d824704820f7c1308eab01550576320863505ea19f45518a7b1526057450843ed956e2a8410d8ac687cf1a04138800b13ce0fc44f4434b848a0d16452829882b30d140ac41d995420d1411a40698c8218d433e806915a22afc18f82ed1d3e0d8c47140d7957e2b44340867d1db901a606b8431069e06d403a800b0cf619f41a589e515422a8c53b805701c60c7c1b380d90f0a244448683df09ee02ac55886a70a3e1d0c29286c903b2076c0c78191028628a4505804100d10d2e06b8431069e) (q (ReplayFast.packedGroup 6 0x1bbc00f80b5027205041ac8e290dd90d6600f80b502720504714878085b70b6c1ac86208c47188c16d46f180f609c2377c30306261df217bc2f70ef51bb617e879a8d331a641d346eb82ca067a2dac5b50e991ba6195836e8dcf064c5fb46e5851a079410446dd83c2082236dc0eb0d7d108603c8421069d1b6636c85270a5a345a36ccdc50a56345236bc1c1064a060a36ac43b03491b4e01386b708e20482367c6cf171608746a346cf845e085c1168b728d871b0c063807d06591b362c5820e8d8f0d1417a46c380fe0a3c06346c181ce03ac5da46bf80a221ea35cc04b00551ade2a686b58cbe1922359c0c50166013e02782088d5f06fc07a81408d5b12a421c81a48d2b10cc34a46ab835a399409546a99bfe05c2353c2cf19211a8e31d82c489fb13f434345818cb6160234dc0ef03091a561bd822a8d1f17a4343468b8bc618ba33fc2db06b21892339c37507310cae19582f48ccb1964337463385560cb2314c67b0d0d184609985f38cc212fa2e3c2a90b8d17c633082ee8b9b190c2b1856100960ddc1cc45cb88da1232163c2a9058d17261c885668b8f198409982ee8b8b19f434345bd8a8a0882193c32705e916e6330813309c212ea2dbc549005516d638683a68b670a3c1ad43ff888e17541ff447b8a9211ea2d8c5e30d0d16062d5866c8ae71d243334553855607f2045c1d507da022a29fc045013d14ee13f828b180d14566cc827d1b5d144e028849f07b238640964511806a014406684f5003613e6513869c89eb065404544b98a9608821a4c27d06ce3b140198348895714040d3449d893a363c1e58d86893b0edc1e08d8a893706fc07a818289130b3c093447f81160fb40eb447d807e37fa23dc54700550dfe068803707f6023a0bdc5dd02f501ae2a9806a86fb0dfc1be8648847301dc141823888f30de41cc4455887608aa211c2a9058502ae28380aa882f106c1a7440780b2071406344058bbe08d2200c0111bfd0fc62a2856086c307241b043ef8bf2031a1f6c7330d950fae0098e4285cf0b9c16f864886c30a5c7074105811604141b086a087cf0fec04643e58a5a075a1f1c49f02590d5614b860c82f7151411a40e181da04e2007c0eb03561a8434e8e5f001e049c0bd82cb06320d52050c0e1080e02821f0c5e104e10de61bc83770c910f7e17a83450a5d0f6e01e8e4285e704ec33082ec85d70bac31d82f2805f01cc017405d80ba16021ecc4211cc50ebe33e8e1e803706b400d414b835a052a0bdc07502f5023e039808e848701dc121417d80ea05f20c0c0750301022e039808a874301541d0420180a60802096c051025904ae028812a824f014409343ad80f20f8a046c073011902460398090857f193c15f43ab8c9a11fa1d4c64d08f90e9e326847a86df193423c43618e6a1aca1a7c7430fa10d2e37786e4868b1c8438f432f8e421c52195c7210e1d0ca63908702864f1c8436343218ea61c8a18ec7190e4d0c6e39286ce85eb1d4433f42db8e9e19fa16cc31f036a0a0c1a442d580fe1c72169c07f1c450a6e02e8df0853302041f540a380f6028a050c07b0141081e02d820684b719ec2e3420f80b6083a105c05b0415082602d8208841b016c106425980fe096a129c07f04a5095603f825484af01fc12b424780fe1cba122c07f04b1090633e8328846b19ec2e5422b80ba0ea209cc059027104fe02c813e828301640a0406f80ae01ba04fc07b013d027603d809c827b016409e413b80b204ea113c67b0b91089633d85cc844319ec2e242158cfa0cba108c67d065507f633e832683bf01f46f3418580fa06120c1c07d0305062603e818883b301741d541a580ba0eb20ccc05d074d062e1bd8e108017002c4fd415d801627da0acc00b13e9055e00589ee828f002c4f441458016279a094c00b13c5037e00589e081af002c4ed40d380162762065c00b13d502fe00589f88157179c343406b8aa200aa034c70703a900e602e83ae80671c643754031842e08745c2402d8dda1c02007c7430d7d003600586410c6a1a0433e800d02ea1f541778813001e27c45738ad1149a37f402b836311c600b45118abf047621b47518270805b003c56882171555003e006802d001a003c02b8031015e01aa018c00d001e015c03e86830cfa22840c580ef0cca069a016c07d001627ac4f4827d005a1d2c10b89e4805b01e43ea800b13d23a1c4ee89e100a206e41b3802d13b6039c0a28031038627dc21080ab0d4e1aac3a187350d921adc0ed812702520b2c286829a8063002c3ea89dd00a201e4450818d03aa1b3436787350e4a1adc35681290156125420a84210a4627da016c00b13ce27a4340819913b209c413088848037039c0a28126801f00ec03e86830cfa2a1a006c01b1446003c534872d001a299c20f83711446392c5318a59035e0034533805514be0a0c53080d901561aac39a86f50d4e1d0c3648367052a002c4ef805b0c8218d4016803d03c23874103820902860bbc2b581db02ce0e842648a6c805b29840068a6700aa0a545118a5f1c96296c12f8ea9044e15fc538400f8036288c725805b00161a0433d800f13d62b9c5658ab9005a07f42dd803101c601ac01d803d007206941378e851402207a018c00f15ce006c5118ab91c9600b40fe85bb14fa2b2c340867b0c5a2ba430d836912cd00b600589eb0cf6) (ReplayFast.packedGroup 6 0x178413880830e02117c2ae81f50b2a151411a83d7042219ec34385050a2e0ccc182896f065224fa223c305106d0ffe46a831311650ca622385d506520ffa199c9c30c9e24a44b089810cf20ccc15184450c510d5622183548a2f235c46088bb11be233422482a30712362205dc05901760d6c17543e7818e02541f344bf8a2e04dc25f46298baa19fa19cc9bb0cee0ce21a8c65113410bfe17f889c84231fd42a285e1049e096c11a8437053220bc1ba85670ac207d41a882110b5622721aac38909a236fa108c5450bc2093c12d8235086e1fd414c837506a2159c0fa882f0c4608441e9889c84230d5445c82108c471784314433993a2266c470898b12e219342ea83390546188a417c5450bc2093c12d8235086e0a641ba856703ea0d4417f46c391da25321a8c01d049e1784158882f03fa0d44361809504e122e60cd827089af178433d88b8899f133c26b890a9007135426e8802921f1354266898e921b13344a044cf9322133c403490b898a202245cc5010d0d1fa645c83110fd10d7605880af06b9204e40988e0920f0dcc0ec444f889e115c361490188d2119c4a745758bde15d2455c0b30a451d2e275866e88a711a42358990889b114c22680c68a9b1974324854d0e9512461c5849085ff0bfc17d830911dd0cfe19f88aa91db0c24466489d913a238228dc6611c6110d621a851a8e6310dc1c185988a5f11cc6f74345868a14ba394c4730c910d161a2873086430c8439448e9860a25822b2c5430ac921ee00a802907311ad62a186b48ceb19d443d48e789ae202a44ec2f91139202e40584d1100d238e23380a291b3238c26884d911b123966ee8d2d0a563782471c8e509aa238a472c98d099a2652471c4c5133d2366264899091a704ec175459d8b3a165c46c48d191a6143446848ab91760cec43548a591c20ae618988ba856f0adc15c802a914315240f6489f8cee19d44da489d860a23b2444c5951c490cfe19c833f110921d643a85d10ba6173c444489980a239a243bc8770ba6173c4514897912e17442e9888a912f227c2ec89869123169c70448878b4e19c2194c3290c4121ee33b89b690ef27342eb889e90eb21d44c285d9113921d62ea85d7110d1fd62f387f48083010404e41859b82373c1db8bac81df0ac40c280ef0659192e1968241051e095217fc2ff117515ce325857290e7178c2a185a50ac1219e32e864890c319f4158865b0c912106234883f88ce26720c2c2b1065a20bc0c2483b8cb219222dbc5690ac60e542db48398cbe0bc2374c4e70cb219c2051c64d0dd1010e02180a287070e041c1409f8086027a41bc30d12bd1f4621587d087570cac1d548318cfa0ac435b44fb92b613ec4ab482f85620d4c0fe482581860d72411c30512d9207e18b87ea902725c418388168feb141c2e247e58c6a1a1a30ec1bf01ea0612193c5a70a8618720cbc327032d0f4e2d383d28caf169c712461d8cae163a30ac61d0c2a31f23eec4750c911f5607682f08fa310dc3164575873e15d23d6c3950f5307dc2b347898c96193446546ab80a21aaa23fc47f11560cdc412470983ca0a3412c451386660d0419c883488ff0cf4198882285ff0bfc45443e78a021c221e6c0cd08fd08e60da8238878706ec28941b787860f320c0c1b70301034606883e689eb00d427a43d980aa0f623a4c1c30e911b360e181848d2700d434944138a0e104a125c5e10495062614a86cc8037014400d41878cfa0624013867b030e030c2cc81c1001916f62ee85bc848f0a34123478585620bb2194c3290e611df60f0820a8edb191c1784763807a2882155c2ab04811d4e0e4851e8e7f011c09146e78e7e1b9c66a47518caa194c4e5474f8cc2197c0ec474d8cbe150c2c74069829a03ac0c880cd00d11d2e2a7802a86bf0cb41af44898afa115216ac1e505a901a60d6836500d212223a4c4350a3d181e2ef855107d20882302c605018a181a3a3c01703311d1628184908d8f0ec45d6436f88d20dba298c6c70a6114ce299851a8a6b14d4343408b819a022a3a1c4770c911cfe0ca818f17d91a4e0ca80cd0119112e5a78b5307622d421e9c5430ac10f26349844a877f0efc1e48b98879b0f346db83d31b750f361e583cd1ba50f0e1db83c30782371a39dcba907662e8239ac3b317051cbe0a781ad03b51cb668883bd1a251c9e2a185628e4b190c31b84bc8e4716b42a185668e43001c1d0471f8e3e334c0c98bf28e3f06540c78be8882717ac04d84128db706cc36d471d824605aa38dc71b16662c9c0c88b308e371c6c595819316851c6e0ca818f165105560aa8b36825b0804448812c8e27196c33645918a861642250c467094214bc389871a8e3300fc70e448f802e0074011802908e2123a38bce1304551c562c186dc8e2302cc058860e8e1f06bc1b28e3a8e1b079c103418189ee06020a4c1b901ce0524244438387061922384c1a3095603bc3a0470780b204ec00f80c68e0b016c1048021018d1c0e33086488ce7158c2b0804b0ce5092e2a2824b04b51c062f5809b04e11bfe03d807f0bd207d413946fd89d219ba37bc5bb1a91128e384871309450fe61fc8bdb07ea2f521fcc3f707f232da271c4e30cc9103e27f840e8deb08d411285db0c191bce040807f02f51bbe32282c2881f1794040807b08a2103a376c469074d0d2e1a5871086b3))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc5c98b7f167a08f411d823f019e107c1b881b301d600b41cd823707ba1b14043817c84731e6c3c0818105ed021610a85951c4a1ee405b86f30172183c010820f0ade18cc042422580fe01f45be8987169102162b88084842b02b42004085816e008410780b9016a01fc03e8b61168a021430786f50c8a0d7c5b28215063e1e3a042c0b70042083c0408b6b083e01ec596807d168a01fc5b08055016a16543bf8b750ada1edc3da8227044a17842ef86450ce21dc43cf835f0f7a0224042823916c91ef603e8b45016a007c07480eb166a2ce40b281388c6718dc31d80b7016a01fc03e835f0c661ef437ac0b9016e020403f86f48c670d6405b8021041e02e403f85af0c1e18cc3bf85710f711dfe5b085bb16e918ce05b8021041e02045c98b3f16d624fc16b877e87b306440eb418180fe01f4319406387b2018c0c04987863e2e422b7cbab0ade2da22dbc5e70b6d26162f385608f5317a41cb87a88b9315240f885c892ef17842a5825a924f249c315470d8b261c3416e86488e1b0a4c3864969839600aa4b0c2ad0585245e1e38d8a8aeb245c01540dd8b2e15d206ac0d501b203745a9495f88da198409984bc92b31a14138466b8cd60dd400645b988da16e24a8c195031e2f8a22fc63908bd253e0f082e30526081a4a3c42d034924fe49f8d550ada357249fc5710ade372a49cc9390326063c5f8493997ce0654668493192622f12349c693177524d6071829b8536005c6ff493198a206446234693987e064462643ed819a065434981dd87da0772497c14d02b6057c5a0439d80aa0e741a741e583ca15fc104492d830e3b1a495c0f9028124a620e8427183914760d6851c907f06b40a6851d8a3a049a406c03d03f617a42b043e581b60f923e5c1e5051a081a1f5c0ed00ce04e21bdc0f5107d04fe09f813d015e0faa0e9c43306f600e20e8c2a9008e0b120e6c1cd12c21ffc0e78846839b074442c81cd101907460e981d10f9524962ee8924924f0a5410648ab838a04fa3e8c13302e11ac6157802b020e0b121d6c2a91156202a08ec11d1c590b4e238848a81231f442fc8220805b0dc420f805500f206cc3588ec9005a39fc39983ad12a205dc048425783f61cf416941eb84ae094c0f5822087c706ec1f144f98d2613e400d49258a8a096a491c05b00b2191431b82f08d331a6433347ad8bd61eb22e4c5e70b9113d606684f48bff17a42ff49218cb61d2a089c67b160e044c70d800c8da700a4369440d80a239821a4c1af0691102e206868508151b6e03a86da923f0124710812080cb0e7c0328ba4923b07d413a491b8182030c305441180f6020420843b5836e2e741da8bb0923304d41784917817a145a488c4ed02dd1d8609782f08eaf18e431d80fe860f1d843cd83070ef50c5618a83090ead24362a3838f0ac1242e4d584c5133522fe45f894a87a70f4c6c083691a1523b601a81af011516262c4864891cf07241ad45f78bee09c2367c65f08e21b3a470c20905d517fe2a481f10ac517de2fb85ff04b1235615a87408fd71fac4b8475188e60e12394c6610e510d463a883509197157410848c18a0a230446583291c5e0c4440b48cb918225c2313c1f90c4d23061898505062e0c0c3ff8e2f11dd22fe262895491730c1445f48ad861a22b2455c1e10a352276189894e8347069c0d1810b11391ade15486b687ab135448640d3828e0f5406948a58cee19e449347dd8cba1f7244ec07d0055043e087804c905f0204417488d8cf616c241fc1bf02750f5644683d504c20512068c03701a120de0df80f5027120be1ba802a851f0a3c12c42438b76090a335c66b0019207e1c082988e070bc417681c5027500762a2801c8a5f1c0c28b852e83370cb40cd85c4902702bc45547898c9e1e22405c1330a3617c43fac293041113ce27981588fe310e411547eb926e0d1c48241e38a8a178c2de823503c612ba381c2a90e050bce17982ea8fd32e1c6c483b71b190ed61da8ba488a7114c41f89928c4f37bc15786268ddf197c367c0bd0c91194648a823b12d518a617880f90c91189e08582c48a2f19843ee45078dde158a257c2350bf6094a157c2ad055e00aa05ec2b30a0d02ee02d80bd0175028602280a0894f12bc2538648803b007412d4507856a00aa26dc2950411111e473880b09b626521ffc44707fd1416452830d060a25c215cc2b91295135e09982ea88bf191c176441388be104c409445f8ffe25c418788ba88270c2440f440789e6184427643d386c60d9467f4339868e1fc2041c3390622020c3f54339810622ea199c33306c60da468643339b060d94680432992e20bf448242b9860a232a108c6cf046608bc10f8b6282db196c0b641cb81e203cc324416d856a0bb2041c30506161ffa00ec5450bc208d421b801d0ac20dd414c85e10cf637b200ec5e104de165426b85e10bda19ec0fa855d003a0f4c43986870a0a141c04181f50cf6178434385070a0a0c3419c408388b2145a00ec55d03e207d426b85450bc208d421b8081042219ec041860d041216ac31386950d0e104c13885050336067404a817f053200741c080c703960d5c0e484070be613b40b682b88397072c0e382eb05fd072e0e582ff026e04c427682b98572111c186830506510ae615c87e8865324f41aa894a8107135c2a285e1046a10dc2f680b10bf6) (ReplayFast.packedGroup 6 0x3e61a48bb680c72f040ba8005178a03d400c801f009e16540a8829501f2105420c8063018d03e607a800502ea16540a8829501f22ecc0d9807500a200e4072839b1c2e069c09341518eae05f42c7864301fd001600280f5176605440e48b270352160c5e78231177d072600282cb01ea2ecc00980251bfe02c410381508353009c1158005059603d45d98025018a083c0a8c2d1177500160028439179a03d45d98415037610b45e487ab01ca00e42198bc700f210340a180b30026390c0a84005802600145e481a91bf22c9a0d4cbbf004e08ac10c8bbb0b0608c45e74005804e066407a8bb3000a2f342548bcb03520f4459341a980a6053c5db40058f56009c115856b033211d424a80f5176600e407289fd0376106c7468075000a2ed45dd80fb038d069e3bd80f5977e134c07a80b1002637fa096c219164d03e600c801f009e03243d580c708622f2207ac6b901ea2ed403a80f901ee00e44fe81a705960ba409782e30c922f040da81c9178a01540c4812d0a962f440d48709084e2ef41008ec500660b641b28bb68403004c0648e430c662c9a0e4c1a701ee03e44fe82e90c9200942c38208838f161c2c68648834f0094103403984ee00943d28039040d049e3b8812680c72f2407182328073071c5e88039178a018c3d280e5009e27f416582b5039215ac2c28601025a145c07c8bb30a462f341e18bc70b82069a0e4c7a504ee062601282088073018c3d289fd03922f1c01c820117a100e601380250312162c2df82b50071080613b87a5004a081c0e48bc70866018c1428bbd0b86009c4fe82b50f2100e628b803883931e941eb802703922f442c584548393018c2f685bc80c7018c5e881c784fe2efa031c063086210ec21e843717922f145e68bc7077a15b459341a9856a03d4171824080c709dc012806304b2069e3c68bbc80c7007c13b80190f4a009c00989fd056e018c307812d8b0a1622031c02706321e9413b80e5009e03e407e8475176616645da8bc70c1e15ac2c58bc500c6080202ec2850485014e0278053002e1e2c5e7815b01c637d402e812d02dd056e5df837317862f240ad83c51795056e356858309a904b625a829a80bb10e4254853280a710e43f8819909522f2c0298bbb0b062f3c1e78bc901c61f3c72c856480a710e40cc84b5176612c424a87f10ad6015c02789fd0ede2f240ad87ab00a62f3c2bc857d00ba2f4414486db025a2ed45e0876500fa0c8c6ff86ef0e6d056e3b78bc9083a2f442448bcf00a7086c5df404f8352013c5dd875517921eac5db8053179a071c0e481c317662f045da86c1050e0b5c03a815b081a11043da40538d8a2c9c0278bbb015e014c0a183db034d014e3aa8bc9176e14ac20d87ab009e2eec02981a904f62ecc0e281bf17822ed4143807507360c6c1b281da84f71d545e4841b0d8a2c9c5db87ab0e8e2f140278bbb018609ec0e08bc1050e0b5c38a856b034a1a5424a8bc700f21aaa13dc04f177609ec5da80750d821d545e4841b0f56013c5dd81a905a210323dac3650a391c560278bbb0eaa2f243d582870e8e2f1409684950e291eae06d8bb68f4b2eec13dc27b177d1d1e3aa8bc9077a2c9c05787468eab1b145938e671772013c3aa46c5809e1b123ccc6850c5d1e0606180af08c1036606c8bb682a305445934771829a2eda3a3c7810ee11c5606180af0e8e37fa0adc0af0286056c5938e43007a1e62027c715009e1e4c2c18bc5015e11f45e183b10f472f243cfce670f331e045dc4793979e1e2e1178bbe809f02bc060804e82b7056c5db4715964e1e2c1198bcf164e030438a8bc5076e15745e1423384662c9a3c8c517033100e621d80388f1f07140a0478d84f22efa3c5c22917711e1e02d82e10c920de407c847108ed1e061118bbe8ef70b3c5d947719cb22ee2100c523179904b60dc805105ae001473a8e8d1d360024100400580060014096476f81c639640d34765807a069a3aac21317751c7e2c186b304550a0e03b82831ce91b1610e8bba8d732eec336c217177d18ce1168bbe8bbf0de435c457187622f0c5df82230aba2ee22b7cbcb02ce3b322b6c07907762f3c5df81e5176e036c20c805503620d3c2b641e584ee09e413d827f177a2eec0f28bd08adb2edc29581b107622f0c5df803f01b61b2470e84fd828613761b481da89b302cc6ff44cb8766132a26ac2171775134e1168b2689971f3c5e141a784262ee204ac095034d111e22384d509ba13644024339858638b4023812082c31fbc19c87fe82ab05545aa8151191105560b08154898f02f42f84411835a12640954401802e08aa1eec0e708190e46024812286bf0cb40e081fc86b303ec0c1431589d6139c28c402d8b4600b2187c46d10cd05de0bb876e85ef0bdc26384d30f550bde3d184cb0f4908fe23384c7074d08e62f3823882ef1d943cc87930f221e1c11d8176847b178c27e4177810201ec03f807d011230045f283dd02ee1e2a11cc5030722104211bc3150eb20c3c3bb422582760bba016c7c3005a008c00f80110042222438b42158bd637b20bec63b0c8a163a016c233005a165438987c2810f064c5f740858ef60c143cd402d816e02d403f807d0b2a00b41af863b0cda1f0a038c71f126100b6379808100f601c403f807d042a02143aa87810f761e6c11c83590f1a08941a38b4716f2)) (q (ReplayFast.packedGroup 6 0x3372110c221084112166f4869a87eb02d40c0835a80c3363c6c58d9b1b2a365c67083f500c111d61b4883e889b198425e87250c7e191c21d44419b9a186c6c7443f892e149c467830d133d10f614e82a3114510ee3948574886f303c67f851118cd044e08983b9163510d60c9816e8867197c217c2a905dd10b6235894288570634366442581020fe412244218e1209c220fc54310190fe61c086b683cb0fe40f28bd907f6330a20bc51118c50eb61d6882a882b22e449e40cd9b1e33ec66f8c0b0a5a0332208c85f0ba2212a201c3b91b250d9e201849906ce3632129c12d04a5100e65684991b51100665085111819019e0b180ed00ce04ea1a3c1950e1d08d62a2834704690fc62428e0c87231cfc1c8856687df196c37e43eb88ae18b21f0c679126d093e12783e087c7091c40e82ec800b1c7c2c18029000a02c4104431b863620f2027c04f1bfd0f6e1688cb08327015c01d8968820b1cf4716835681d3377c30c8d96819f00d4067826101d2064c08243d9837e067a1e7c649058a03cc2ef43c380ee01cc5ff43ad860a2112036c2b500d90eae23680f909c20a6c08b837309150e6e6218c4106ce30f21b2c313054621921a8c6e504d90d36013801702450d2e30a8c650c2631aa1a4c30311dd0d1e30184b88647167c4214293825a0a4c141431b8636211a18ece2107210c6e1a388328633193432788ae8613208c46e4307860e22dc18587fa860f0c1418887e685d302c437d88e085cb0c4c45642bf88a218ba143c8bd13120c2449d41ab86960afa08bc109022e00aa066c1ab019906f60de8286829f053c20840918bb6024216bc5030921034e44d80d2856f058c1f5429b89c2257a14cc66306a10a562ee83f0837f06fc2bb429180461b4a146c2b50c510a262ed84ae846f08dc18342338cc212fa0edc233099d05360d6814d03b5033606683d8850f0a2c1a642838c721db213dc6370c8a18f40d441ed840607b2133c64d0b69099621e860a84c7166c0ff8d5a84bf169c3894259939627442f789ce84a7197425e42458d6204547164243868602243708266846b08d411082910c1908ce266880280730bbc1788293007108c6154852e8033177400c421b875a108a10cc4c90a1a0f7a103c20710360cc440c420786760cd441a42018c9a0eaa0f2c3f9196907461be81988393005401281208387009401485b710f506ce212849f074106a61be81d8834f00a412982450522181a0cbc5e51bd506262fd83ee82fb0e4c3a2417983a2108a0afc2a90a35056e2f5827482a710ac201815281b303646088bfb04be300a0aac50d135105460e1843482970ac446a412d8c72191c17741278182082207fca03140a065a07dc92f02a903e627085ca81eb1784127823481b7191431b82ec80c313dc03040d981b235b41318d3a81b309941308d36818f036c20b40639c36102a029c3250e81013e058820680072efc00184d28073079c10440059bfe1acc20040038f261e7c5e487ab176e00145d981ad00a22efc0f2800317a200e45e2857d09121a5400b815b178e38745e684210a561b2427e400380062f1401cc79f0ae22f22001c79f179210745df81e50f562edc0028bb3035a01440a6836900a62f3429580390d920d3c03b8003042e2ef428e8bbb05961f2a002c0050f4500e606c84dc800b00145db803903622f3425a80f4800b0014027813b018e2f2403180f58ae22f12063c063178a059c2658bca80c7050c5db8053179a06c401c8935179100e65df803903ca2edc3d5843f0ae22f141b480630286059c0298bcd0a7a106c5db83690286076c36481e50f2e1e541a74063976e1eac21f8005009e04ec25684b517962f3429e815f08361d743ad87d280732edc002852b0a5a15bc5e640198a8a159a003c45d09fe1182002c04f003e00640138005178a018c5da8007082a109c212841f08322f445e68bc717920a643a4844d052a2eec5df879f0259001e35c8bb7018e001c5e6828d177a01dc01c8bbf01b203d45d9805105262f040dc8e751cbe03140728013009e05e435f814b0286387459340c780c62ed407e80270026006400f802513fa081c10486ef0af61e4a003c0250cda2eec07c8293000e0b2c10340078cda2eec07c829301ea2ecc0dd8005178a127c0318bb501fa03ec01c80e5004a27f41f186bd0df2031c746807700f2001c5de8bc707420c942b58709041e170c1728648818f009406340f981f203fa063c0c70ad6082207fcbc1000a2f1407280f51766069c1f186bd0df2397c3368bbb0376127c0318bb501f6014401c80251d1a0a0c0038bbd07420a342b5820f0be21ec2031c0630d71031e0028bc501ea2ecc0728019003e013c06487ab018e2f24217842b179a0f0c5e3406381f205d403180ff01ea2ecc0a8828d05262ef45e08bbf059e049a0a8c063031103fe0028bc501ea006400f8025009e1054213842517a22f3414a820f018e0ad407f84751025018e0ba8005178a03d400c801f004a013c031829301f2081c16582b501fe11d40a88415084a031c4098bcc82a303d45d981b300ea00e407287710819018e03180f981b22efa031cbbf01ea2ecc2b58bc100c62f3c2bf8bd1034e01440028bc5084e06cc01c80751d8a0c740938bbd01f20c6438485af0be903e607a8bb300ea014407c412781ea2ecc03a8051063e) (q (ReplayFast.packedGroup 6 0x4ac66483b1197504ae02b803d1bfe02c436e8ea7015a0784027874d001e029c09581690ab6169c2ae80cf00aa15ec32f814301c60324059817f084e060c5278c8717b630dc039819506d21c3c65682dd0e1a10ec23884ed0a4a380c1f6881f03c9060e0538427007a37fc05886dd1d4e0784027874d001e04ac0b4855d019e01540a180c902fe186c0c183b117aa01cc6418bd519520d1c619418380ae00f46ff80b10dba02b40f0804f0e9a156c2ae88730b4e003c05380cf00aa15ec32f80e3019202cc0bf82dd0d121c3421d846508e213b42928e03103e07944c4897312fa1e841e489790ca60ec41b7850f094504ae0678055007a37fc05886dd0af60784027865f01c603240568ea702fe29445ee8ccd198a322403984270c3605bc0c9836902560b741bc83b1197104ae2198caf03f606bc12e8e54819f015401e8dff01621b740f0804f1d4e050c07180c9016602bc0bf894f02c6059c09983d30aba21cc291853d019e08841238183184a04ac61742478a7a31fc0958c78844314f4692812b1a5d060e0398055032a060c6f18db51bbe106c38741838a7a0154213812b0e1e36b2095c61b12ba0ec436c40cf9b3e33fc6078d971b02319c20e8073068d029e75380a7193e059c6c740a7807a37fc05886dd1d4e0784027874d0af6050c0bf80a704ba1d8c05282bb1c5e04ac0b181670c3a31d460f8d71019e339a095cbd704c2325a053c00f007a37fc07180c91d4e05fc0538cbf198232145eb8cbd02d2186c61a84f506d21b8c35240a79d4e050c0bf894f02c6059c1e98c75183e36ac68e819511d9003e01e8dff01621b7475381e1009e1d342bd82cb02fe003c25880a504ba029c0c1812b129e059c6d5827d1b1d060e068827f18423754690851102d231da068cd8f19f6302c0b48416814f003c258803d1bfe02c436e8057015a0784027874d0af602941358a230cbe038c05980af02fe13040688125089a169c0fa80a7044202a4291853d03060a2c13f8d7c8307374421f8dd681a300f46ff80b10dba0784027874d0b4e0342095ccc104fe327a068c4c1001e12c401e8dff01621b7402b80ad03c2013c3a6857b014a09ac511865f01c602cc057817f014e088405480d105c233041458caa81a31304324843b096902a60f0803d009e37fc05886dd0cbe3a9c4a782dd070205ba053c4c1015a0ac4324843b012b11c446c88130a79003e01e8dff01621b740f0804f0e9a15ec04a800f014a249409580a6814b00f40f0804f1bfe02c436e865f0ec60aa47538e2f015e288c12380a50c92077c12040a79d4e0dac1408167014d003e01e81e11bfe02c436e8ea7009e1d342bd865f012a1d8c717855d0286038c057817f024a10cc344870d03be0294492812b01520a1413f8cd917fa35a46798d650322003c06840a9814e05a471640a79b3e09e46bd40a5807a37fc0f0804f0ec61a2415480b10dba197c12b82d5070216f204ac03d1bfe02c436e8ea703c2013c3a682cb01c605fc12e80951446029405380a904fa060c1e684370aba0ec468c443782fe3a9c01e8dff01c6078402782cb04ba0f3405886dd0af6197c0568057086e05a40e58db505ba177c1d88dc8886f0b2c2ae84370a220ec460d4437876231c21e6cddf1a5630ac0b4851118f9060e1d983b90aba370a054cd99077212f2053c03d1bfe02c436e81e1009e1d34071827f014e0ee41d9855d1b11029e13f80a500ae00f46ff80b10dba3a9c05681e1009e1d3404a826b144609742bd865f0596038c05980af02fe029c16e870d087602a421b819307020ddc110840b064a148c03040a9807a37fc0f080b10dba3a9c027874d05ba05a416285a70a09029e13f828b0a7633dc6c0851102d2317a052c03d1bfe02c436e8ea703c2013c3a680951446097405380a5051609fc0548183129e059c6c04183807a37fc05886dd00ae3a9c05681e1009e1d342bd865f028605fc6518c9b19022f4c0b482dd0e1a30c421d84710b4e00d40ca84ed0a4a0f32054c0a504fe00f46ff825d01c602a41dc8ca0815309fc14580a71d4e050c01e8dff01c605fc4a781630a7635fc67b8c5f0a5a00d40ca83cc814b00f46ff8ea701c602946538d9902ce0ee46cf40a5807a37fc753825d014e038c0bf827d015202940c1894f077214520c1c0a5007a37fc07183b9199102a60a1816702d232345f08c3b006a06541b4808a814b33344a78db4812b097405480a7014a00f46ff80b10dba3a9c0a181e1009e0b2c057817f12ee256409584bf06d60a044a7816302ce0b8409781fd18fe02546978d9f1af6060c3738e36897f12fc142827f19e62ff46b5851102d2316225fc4bd04f235ec6028cf502d2144462e44bd9b3e304c68181690a2231aa140c36b097904ae01e8dff01621b740f0804f0ad63a9c0a180e3016604ac1b58281097b326413c8ca68503130401e8dff01621b742bd81e1009e197c07180b3015e02b47538057129e0b8409982810c92169c25ac52308e20dc629e88d886d70a2c142827f192a253c6b1412b8152029c165849902561af437c83a106d60dc41dc85991bb20a146ba44b18962364c1428d66896309e413f8d72895f2254242870c895306b40dc8d0880eb01d444c4381810219241c08192892f12441dc8dc907f630ba248cdbd07f63082244c14b03fa1d02210c07700ea) (ReplayFast.packedGroup 6 0x8bc6ee405d828605bc61b8c5318ca13b407583690a4a1472028c1e1007a37fc07180b10dba00242bf841f00ae013c75380ad0cbe161405982a1005e02bc226843b09ca191c28f8406806f067c1dd807118c60eb41b283228003078401e8dff01c602c436e80090afe107c0278ea7015a197c2c280b3054200bc00d80af006e191c16e800104a6139428f85f2806f015c1bc85df0c92064c07e8050800300f40fd82b5007a37fc37d8ea702860b2c07180c9016602bc0bf803700ba05bc39f818d0002149429088e5029601cc675400184ba0004039822f1b2d01ce1dd822f1b1d00066658db31a5a30b428e81b9000101760b484ed09560d64028cc4718960eec624403787a605a4276839b09560d62000c0010115006e02b803d03c2013c6ff80ad09823a9c05886dd0cbe00242c280e301660a842bf801b083e00bc226855f03f602bc01b8379086900de26082b1017a0ad4704816f121a1cfc1f388d8805f04cc3c3401b8982197c07180ad00ae0aa421d86491c120252007c1631c5900260f0803d009e37fc05886dd1d4e038c3a6800f0aba006c0178009077200dc1d98d12806f15ac0a182cb019200dc24c814f0d7a1be402884270e421aaa028c3b31b8500de1d98cb68013015c01e81e1009e37fc056801b098202c436e874d005e113407180b3015e002468d80370a4a14a42908dce806f00f46ff80e30012374402b80b10dba02b40f0804f0e9a006c01784c1089a02cc05780370852148c6e74037807a37fc05886dd1d4e0784027874d003600bc0718009197a346c0d6817f183a01cc028800f0af6197c0a182cb01921aac1a7840d00ea1b2407280e719ca075c3978c73031a12bc1b34009807a37fc05886dd03c2013c3a6801b02fe157400483c51829002601e8dff01621b740f0804f0e9a006c017855d00120f14659402f898200f40f0804f1d4e37fc05886dd0aba038c05980af015a015c0b1812f026600ac2d38523091e0dc2004c01b007a07840278dff01621b743a6855d00120f14688400980a201cc00d84c1007a05fc0f0804f1d4e37fc05886dd0cbe1d342bd855d001e050c16580e3019206b4296812b0012125c2018dbd022631dc01b81cb06d211d439780eb0d961b246748733018e02342158dd6801305fc01e8dff0192078402782cb1d4e050c00780b10dba1d342ae812b003614b40d6812500a201cc20e840d00ea0d3c76280e500121a7436486df07ca1cbc0c6802f078a31b2017c03d03c2013c6ff80b10dba1d342bd855d005e029412e837f06d2361a017c01b098200f40bf81e1009e37fc05886dd00ae02b43a6855d005e07ec39f895905a500be753801b098200f46ff80b10dba0784027874d0af6197c0a1817f086612bc34480a919b60334671826100b9006e007803d1bfe02c436e8ea703c2013c3a6857b01c603240bf80a700a201e4067801b02d2307c6c78d1d1baa01cc0d683690882107472a825d04c202946b8401b819e01e4053803d02fe07840278ea71bfe02c436e874d0af6157400781430596038c06485a710e600bc5f98c211816000c0d689290c36039c00d840d0f7e1aec1e183130d22029412e82a4805f033c03c80a7001e00f46ff80b10dba015c75380ad03c2013c3a6857b02860b2c0648073005e31446908a8101ce107420681b90376341c0c18d1e805f033c03c80a700a200f40bf81e1009e3a9c6ff80b10dba1d342bd855d001e050c16580c9035a04ac63b8c6d18c610741fd8037005e097413080a518b504ae0d6807301ce13e4206841d0921033e03c80a7007a37fc05886dd1d4e0784027874d0af60b2c071817f1b1a30746e68d1b02d231cc288825d04c202946b74079807a37fc05886dd1d4e0784027874d02fe032407182cb0cbe15ec007855d014e033c0a6856b028601e40958a85035d01e66068c1717ea30ac001836d035a109c1b480e7003601d4206851d0d7a2fac03c85250df2308c1d081b3092a054461341af807a37fc05886dd00ae3a9c05681e1009e1d340bf80c901c60b2c32f857b001e157405380cf029a050c039812b18a634ac0738427081a06ec2548d2703070b7421d8812825701cc753814303c200f402782cb1bfe038c06481ad02563664632842707b904ae0398ea70286078401e804f059637fc07180c9016602bc0bf812b084e0f3412e8261014a35da095c1ad00a21aac1a7840d092a127c36480e7025631ea0a6c051028605a46cb8b131bbe349461281cb084e0da40d68073069e01d435586c919d6127c0ea842b1bb5033e1d8814d03c205fc01e804f1d4e37fc06480b10dba003c05380cf0e9a050c16580b3015e306460d8bf102d2186c2d3887303061efc1868e2d0ef105360f0817f007a013c7538dff019202c436e800f014e033c20c80ad0e9a15ec32f8143059602cc0578073076205340b4818314fe313c073840d037206ec6828d170e1a12944094183883201440d686ab069e103424a849f0d92039c0958c6e829b1064092805102860b2c02b844d1a2a06b4355834f093e1b246e2812b8a4214941b4814c819f033c0b483b11b15033e0a182cb019e0ec460440cf883201cc1d88cf918c206b41ee40a7801e00f46ff80b10dba0784027874d01c6029c067812b194215741d88c9c825700f46ff80b10dba0784027874d001e029c06780e30aba)))) (q (q (ReplayFast.packedGroup 6 0xa02090c8110bae1f5a00bc027002e0482145cd53076e3562143c3370f990a161be8e1303a10a0e1168229043a34c2140cb6d16ce0ec45b4403180622e342dd8b7684ff087403ac075078e0ef46a7407580ea355a136cd3f0dee350a135cb8107622e0a130c77f16d5012e5bd8ba30b762e6a024c04900960b2212ec1b70e75006e00d8de51b3a186c6ee415582aa270a12dc6450709073e40b89c5039e21a20aac1551371095e1a2862484730b0c16280471c09032611c81190191094e1ab800c846305fc13a40bb920208c2052c1e5014a02ea064c0c90589093e39185688497174c2e78880806b112401a40bb83ca02ea045c451011508661bb83f083cb151c0f241c18cee0862029c1c100a5046e1548338803b178400e40738caa01ca067c0cf0235091e2a1830e848b091443e83351211091619d833110e1090e05b83f482fb3b8c2c940c98c8e0b5c156814b02fa0322118c42d128103a6237814a8037006c074417182e603b40b8422f8862182a113c51308fd088608188da810f1a4c4a88087199d083e3e780d2840f1944442411b85860b2408d80c883d70c4c1a441a3834609ba0f3c0c902960b12095c341025506ae2ac81aa83cb0e344c241dd8dca09ba0ebc1cb024100e63228038838f025424541c39022174c3ec41bb8bd22472051c0a3119906e637284db04b504d609a80388367136c31541af8412136c12541ad82620d4c17541ab890219220d1c09f04e100be322802e832f121c343402f8c6e0bc4177802f0fe9065633e819683270d04081826682a3081c0a88337068621ba0c4c1eb044d060e09882ea8153005c0544175855204ec07682c48297047c0a5415b8a06056c246848b071603e20adc50308de025407c83930925054619e8206829f115c3cc8538829b1764121414b821a00aa0a4c2b50ec104fe14687028257119c08181ab074d049605e864881d711cc07541178bca0afa07fc08901fd044e08c82c682130464716405780ae113207ec057075503e602b811681d7015c2a640e780ae0622072c0570bbd038e02b84c681c3015c37740dd80ae11ea06cc057105d034602b81a2819f015c31340cd80ae08c2064c057055d031e02b844e817b015c05e40bb80ae16da054c0570521029e02b8360814b015c6f7402b80ae00aa04ac05708e1023e15481d0811b1924035c05700d5022e2f28e0280f303b409d4075876e3542039c54101b901a60fa85e90a0d01862f38dea80bb08a410e8d3480a308b4028405b876e346a02cc09b02b5015e3ce805706261f0202bc05b00b2015c141892310c202ea02bc78305fa1e72028c21716d9013e10b8b58807b0b3c1668c92806f0f6c6a640358b9e17bc310402f8a9207842b1402d857a003a00dc6170c3e367a007c8d111ad0026346800c800b0dcc01f8057001200bc00282031bfe3874056812f005500160008005007e0dcc004802f001e006c09f819902c6059c061814101ee24ac2468683038d006e004802f06e600fc002800100ae0e94256802d0036390c05780e0805f00fc1b980050002015c483822b096e12cc05c80c50166390c0b18133041e070c0f3868301f100261b980050002015c0048719005e241c3f8822b0172031410781c308da138425d8659006a046417f403589c205ba017c719001200fc002800100ae1364016c373001e16342c5819908da1384704801b0232042401781e7005601fc03d802d04da03643b4877305f61daa017c68d0cd5006e00785cb0d0a1c9a007c3990bce1c9a004c03f1bfe0dcc3a7803f00ae02b405980bd0456066417782030b0e1a2421d400180ae00f40f08dff009e3a9c05680b101661b7400080050b0e00241b980bd00560664097843b0d12131a004c65f015a015c20f8e2d0552058c21982450d120df2000c1e1007a013c6ff80b10dba197c75380e3016602bc056817f00ae00242bf85850542006c00082a91c5e10ec32481df001e204c01b873d079e10940b4840b005e08bc01a4037807a37fc37d8432806b371c6e983b11bb900be0308ca2801f00f40f0804f0002003c7534001807a37fc00480b10dba15fc0f0804f0e26015c01e81e1009e37fc05680b10dba00242c280e301660a842bf841f006a3a9c32f802f0abe07ec0bf80010562093c1bc843b08f21cc40c98e0b122100d61c786ce800307840bf803d1bfe038c05886dd001207ec2bf841f0abe17dc0278ea7015a197c2c280b3054200bc12e801b0596000401a80371852331c2888d28806f09741658037045e100201bc22f19f900d601e855f03f6097475382cb1bfe032405780b102fe00dc0288c8b17f200d402e808f0d42397c0a4835b1a1d01761f983f70ce6348a01bcea7020205bc01e81fb04ba3a9c0a182cb1bfe0324056817f00ae00dc028c3bb045e034464f4037859600dc2928449088613b421d80bd071a0a1a01bc03701ce144423a8c10806f32945ef8369032a077427a400183c205fc01e8dff01c602c436e800903f615fc20f855f0bee013c75380ad0cbe161405982a1005e006c16580c9000205d4028805d00d205a427680370a4a315461c8c6901d611d2034c03d03c2013c7538dff015a02c436e865f0012161407180b3054215fc20f802f003605fc0b780730326332c6968c2d06f201a416e8db280bb00f46ff80e301923a9c02e81691b2e) (q (ReplayFast.packedGroup 6 0x9c414b8235081206141d8839b017a025401889c6830f16540d782090fea136c05880c508c203e607c818582aa04a6152818481f30ec41cd80bd012a0b4c1998964817b0b1c4234095812a064c141800f054902562e782210695013605e8128805701b42a380390aae04bc0b38165009a00aa036c38d071e0e54094402f8bd202541f785ad049e243401580f900da04bc0c3802f02de065c2b0435380020cfe37d82ea81d7190c31e85470269038e2f485430ac204cc3d680bd01c6146c075857f0d1903f62f480fc806b215c01a886285df02f41cc8319025300ac09781490fea0bba016c0d702ba00b409441358cc202f409a802a849f17a40fb8397049d0a9615283bd078e36e2197c23102e50c860ae8686863317a42a481f10acd025632187a901290a4e302851902ba002c0aa850d05a617bc4db412d852604b2186c66106410bd61c488e285c70e0418583050fe507060e082db8106248428242ad86fe0c141c242a3914621940a6898884bb21440a689748477228c4d389c9126627341cf823a84af0c3446f41c18382141201ac597006907060e08581071507061d080831c52097412b81c10bae2214182886a84af134426483928383070422485a1060a0a8c007825683830c64224833f12ae07044ad423b847635ca13dc27b120e1582141c2f50a6219fc16d832f06d217b42f784fb06b225aa12ec3ef010507860f081b88497092c43f85d712cd084e3fa82e3002a009438e405d8426097402e852b06a60552109c283042608a45a6405d86fa017415643b18c9a193c46188db118a232401a88c6871f0e341ca80bc824b196c1cb8481071e04921d6c8070622252a1d5c801062224f21d4c88306221f6a1d3c96d062220521d2c60507490dc632f8370874b09646d04103932e040c42d436f8cde0594154836f085d0e8647488d687372334182894c8727230c18289408717237c182896e870b0dfc18887e287031f7c18888b086ff1fe418588b482771c0c34b86dd05de030409d41c983920c4418287e0839322cc18587f6824f072403cc0790fea1f54381407985de0bb4093807886fb01745af404f86fa013a141ccef043a2d2a027c283009e2d5a1bec223042608a45b14321856a24620b6c16d11a504fe28c82c31bc101ce32d86430c8e04fa01ac035064201ca15dc97b073e260a143c2bb050e1f121b8c83901da1c0a14dc2030a3508fe11f835a842b190410a42258b720a6c21c84e10ea6135c00087d082370aa400f80b504860892079c65f0552046c11c80f310720bbc2bf85830af61a34386436f8d2e0bc21b6c6530626255a11fc0af02621aa20e2c6ed047e2272096c35b025905d60e28174846b177411a41ed8a9e07b2017c543005d05d60ba88aa846b031411a42e585ca10521afc35f0821043e04b810e84ff0c4c18687768073190c31e803881fb159c0ee80da81c3150c14d846d09c203f41d1827f0d060e5c070436b89da0a420f6c2b303d90d9e017856286cb1c2414782ec86c314242e2435f8b9e1754424435987ae16f21a9c44513010d3e10181ed1072117c09885b28693108c0f5434786260c5c3ff41c392ea0224447408d8cf60232090c1c30b9e04820d3c5e7034d0d1600f802308ed0d0621e896d087a0d021a1c107022a00aa1a0c29f11050cee19d884d08d6213a19ec20b0efa258219dc46908ce214a131c39f04c50c3e187888b0baa228a163c26b06d2016a135c7e9058e09aa0d3c1a70acd0cd642083a8866326441cf8996861f17642eb898885f70e3c0a541a786f21d0a0c1c08b013b0bec04e406b80d6069c01540a79026148c053818285f71c441f542898cee26ea12ac2fb04aa220a04cc64b01321a6a12ac2fb061d016e225872d078e016a04cc0c104aa0d7a026c0990099062619a833080531a540c480290511071e08f81c685ef0cf419d82f6867b368c5c783c11b4d0cee1e583b317210cd619a833b12250ce60628824866f11cc41d433190f20cc4441425b8c763b020e7c64704b5069e0d381ce864702c4059860c8513154414442d385a626f2187c33d10410bee1a1833b108908ae0f587ea831308ac22a8695018a062206cc0d905130a242de42f7972e0edc6d542dd9082099a16bc2f70f4e1ecc26187ae839f0fa420240ff90d2073c4c5834301fd0b4e4d8850d13410b0e4e289bb0a1a26aa15dc343066a1f1a130c5ad042105ee1f4817a806300c4130425d84ba08a410e8d32810f1c6c10e808684db25fc4c48443138109765ad821316d9079e28485b0836f06dc10b82ba836f06dc0f383cb07a236220f3cb87078a2e020dbc26d171106461da81b7077e0972038c07103ce0edc1e38da880e336945c783bd1b45000e038871b076e24e400182c303223112075c7dd01d600aa163c3c7077a361a161cc4f076e31420f3cb9107622e52024c04901020dd40f3418b83161b542de42bf8a861ad4340856084ff122c342856680eb01d410b827f17061fa41d88b80857b2da41d98b6685770aec5b683cb1aa10aee1e883c516cd0abe10f8d60855b084c5b842a5973e1b1c5d342a1803e046a136c9171b2d00c610b821d00610986130822d04d9012e260849d0e6a012a148c291042e08745c4429196de08b46a2428b85162dba146c28d05a20b34657428d8d4e352a140c90f134613144cc407580ea) (ReplayFast.packedGroup 6 0x166001801d00ae003c0f9802502320bec1a381f30552046403c8635004e016411e85ad06820e9c14a85a10749016608c80430202016202ec31702420a1c2b940578bce003c001801d03f207cc012802700ae0d1c0838343014a0e342d6805d09fe022c446809c80bb000c00e81f3001e009402e805706da168c08088d900c7199c39c870b038a0c4c4a6405780060094007801d03e607e402e85e70202009c02b8107068602941c685ad00c6065445384ed11b225c414e85190586366a031c06b08a6060c1f08255114e23644e7899b0ba6099a02bc2a9047213c4753805680bb179c15481190a061f9403c405b80b60c44404880f0f920e7c0448c1e80b71ff44b1806512a901661d483ab0bb203fa02bc0fb102d014e2b986791229013618983d48067193402684c510aa00cc449404d898a25ea022c3e102a226ac17a898a8073251c36a862c806b18142d6834104b20e942d0823a80670a740a6402f8a320b0c6bc8ced1b620c7c49b402d86da15ca013c1f508450096001800f0cb60094154812706de108a012c65b05520424716807903e6108a00ec4230005003e7168002800b18dc01c400385b6000c46080051c52020a002c50504be000c46087130006230432d866f0382000c041865b004a003c18c87f5029217a4002817f02d209c4029819e800b196c04181c10632000c3fa8149004e17a4016802f04d200740cd81c10632020c0028002803b190416f801d0d1d00162c084590cb61fd417880050d0606a403a402f8b02116432d83190fea17a4138802f051e062c03a402f85620c9437582f0805b026c06980aa804f17a42b3803901ba059c08740258382000c04184e9001e17a42aa855d0462196c02c827504de21ec04b804d06ee2184147867b0c460b9c00ec19d02d5003e00188c101060704001865b001e0c6407e81f7009a19bc01380fd0b02196c0a1818d059600b417582ed0f0a059c0b281bf042a0f6418a8269003a00940e986050062236c1828184804b181422c826b00e209f4012402d81fa0c642c0818d05961b9410484db00021c0406080c504ee148c22c8489034a00961358129058e016c03880d505a606c40ea86d10d9200cc0de822d08420e745d5400f8cb6020c0e085e90aba077411882ed071e38ac2c084590bd2077418a805c800b05940df81a08007000c2c085048007000c15981c10bfe00140078413053616b2007c661056617fc0f885e90b4e077445082f105da0934124813706b500160e08003056607c401280050cbe080c0f6870305e20bb4126824902620d6a002c003038217fc2d6865b0cde070400185ff0b5a196c18c82b30a92009400a800510f612041f78125011a072470e829305c500160e080030bfe0acc0f88549004a00542e481230b5a196c27785e904620c5401681a68007000c32f80830382003c0998035110e0ffc0028459008a0b94017831d02dd011611280e0800b04cc2a185e902b61eb40b78057069a0e44071830d000a05c201ac00f0106139c282402f86aa1b0c15c400f8006197c00788870a09003e007800304be13b2015c60b064d003e04183ef0a09000e04181c10bd200bc00186610266202c01c86470c820ad41588391044e00ac1ff85ad0f12003c1b3856102de11240fb806d098204d4172845906e61754308850b07be18c458b8a3503d2165c081859c805704cc273816e8007000c282401b88fa1f3c191801a801f095c18440038cb619bc00781c1010600bc00185e906c1006637287f503f9003e041865b0056070401785e9001e00e42b381f7009a0d340b583531cb1003e041802b0382000c22c8167001e00d400c809f016600fe0d280748033070404180030056003c097865b0bd2159c00c864501ba0d9404981a2806b17a437282090162068a007c49b010605940b381c1005e000c2f48509062a00d44238321001e216201ac5e914021a1a015c0030cb60704041802f0bd20c7401586710aba0cba015c1c1010600bc0018e210cb617a4015867d0562039423c81dd008a00fc3c282730dae00d2015c1c1010600bc001831d005605ac174847c806b0c740438847060a20b2015c49b0106059c11384c1038200bc0018e21063a0e1c22c865b062a22940158375006a181404a80630a7e02c410488cb00b9018e0318086812b211c19d835f060a028a031c2e106a2002407240358382000c0d788cb08b20172015c1c1010600bc00184590cb60bbc0fb804506a20172001ce2b00061c4a007c305104e143441440038106196c03681c1005e17a401587ad0ace01341a6800302d6000472c82f105d60ac437d40038106196c0e0802f00561eb4026834d004e17a403685670262059c007867d05622184142838303be03d4120832d042609a400180630715003e0b381310cb60d3426085e9062a025400780d7125a057406f818f02aa00d442c400f801e0e82001c00310b102562b3817b03c202f42d982ec801f126c09885e90ace165404a82df05c2003a031c0870069003e05e82a7069a07bc031800f128e073c0a98003006b00d442e406382aa0ccc4a98847116e04ac4a4400f914a089c031800f0175018e30280f903a6018c1348185001f0ccc182800e830b00c44b540bd83160fa40e740958f5a009c4528227069a17a42ca865b050a0e0c32484650d1e061c176835b0b66))) (q (ReplayFast.packedGroup 6 0xc4c3b34009800a00240018e290015002600180090b02002a004c003017202dc01186f3001606640158003015a00446ff807f001217a4378400b84fe0212002c0030046001400d807b0022008405a800b001e090c154865f0236091c2a186b5030204b4253801700321404068401b8006001400582a90cbe046c12382a08033111c1e940178eb20c5c3cd400f84be002e1548003017202dc05a80ad003e1c1412182f2800b000c11b865b08c6000c11b85810de602e405b80b5015a004430487051c860ab4183800509c607242308449001617bc3af830b11b5002e6af821d175d00160018237015a02e405a80b70e0a1c1c0b68073000a21841ad4009815a02e405b80b50e0a004401081fb009d000e00182a90012198400780170c7e19f434182c50846007423181f30036009400588730b4a230408b891e8017000c00480170d0618fc33082a90c7a0b14007867d003a108c0f9801b004a011c23180270032051c1a085a3017e03cc06783a30466002c0be82ec8017000c15480090cc2005c211863f0c7a0b14023800f0cfa007400c868303e6006c0128463004e051c1a085a3017e03cc08580cf074608cc7198ec70aba1d44723815700aa19ec1f1814504f201dc16582050afe0d6c00580cb084e0d8c0da869f05b1009617d84df038d006e0018009001e005c31f866105520b1421180470cfa007423180190036111c279401b8006002400780170c7e198415482c50846011c33e801d0032047400d401d8b8e057c102820311ce0d0c1d18610802f003c00480030a860334211400f8012000c10d8003004e0024716800f0552198433e867b07c6108c0238019002d006e0e680de8033390c000868905d9005e0a28147002e0da406f40178cf619f4103400f80060024211817903e603ac06640098006005c004802710e6169400785fd0cd61a2c050820e801f005c00182a9001221cc35a8219058900260078003004e005c32f80091c5e00642318423003a00040a383410b46006c05f401d8cfa197c154883905da019c37d804101a5006e21181190afe0004346814708660d040b2804d02b1006600b865f00060aa4004800f0d6a00941a18379022a38bc2428119020e04040138463050a00640f285910e9a108c2e6829510ea081448d822f04ca1a1433a82d5075e04b41ad815102ca14dc46c801d0b46006a012c543055207cc70a834e8033000c00b865f001e0024083811905521ad423181151c5e0d0c242828506f20fe400c883902ca019c012804d0521009648582908033108c2ad81ef0b2a0aa435a8119022a38bc0808027040a15fc2de82d500020ebc0a88019047e00941b6804d07a6092c029402582a219d41a088770036012c140401b87a60b744a540199c5e054433a8119020213040b284ed025a14d43ba8e0b10ea00b41a0801a8013005c001800f004e3abc12f8009003202fc0a385a30681006600b865f0a86000c154800f06e2080c0048423008e009475786b503960a1410c81908013009400180170552003c1b8820304be3abc2bf80190c7e1a0c0ac800903b60124245401980060aa400b800f06e215fc2ca80250406097c75780270d6a119407480f30846033c2ad83f909720064325837b01f60d1c40b40198cea076c7578101004e00a40ba80fb02420062014c67503b6040401383d30496006600c836d005a1a64122401983120062012c003002e0aa400783710406097c75780270cbe1304278811d023e04340a582fb090602a4418808d057e22940a3859506820db402e401d914a2364016802e802f000c00b8e2f08460aa4716810b0276196c460401b861e095414482dd10a2223c12e81c3141d006614482dd0759005e007810100b2005c2d18299009a018a00bc0590006009c00e8057008607bc01280190036178c01c8289002e22fc019888f053a00d200bc003004e009402b8059003a003c0f982a9002e225c04c80451335005e0018027004a015c02c8029003a07bc00c801b0bc6003c0fc8017020e037415481e100b601940d680ef0d36094415580c70122148c29e40658522058c19f8e5880b707e408380dd0bc6078433d803902d214d403a403592ea214444783310386285c0a6401b8b5a0d0414a83a50c0a096444f8adf0b420a8a00cc029000600740fc800f004e009402b8059002e041c06e81f302020aa42ae855f0ce600640d9801b0982016c12a8289070e266c06c864d066a225c195401b800600740f9855f0aba009c012800f03f2015c02c8017020e037400c8029036619cc08082a9003600d402dc1ad013216f42fc80e7014e053a01ac25505120e1c4cd80d900c9006e00b816904210066483801703de0aa41a08019042205a4485801b15ae2b5415140198dca00640dc80348053000c00e81f9001e009c012805700b2005c08380dd0086040427688d900d6016c014867d03cd00a627688d900b6229c12a83e1133625c414e8029112e0b72014c5e30052303c6c78d8b008a0ff415d405b8682016a035c101004e229c46c84ed002e09540f982a9070e1574483855f0ce625c414e805b00d600640d6806d112e227c10089970662166c6e9406d89da2364453829d00b616f42fc8521027e0b0c157406b84aa0f844cd81e300cb225c100405b88b209b46cb40178086005c0ed84f11d4e0ea40ec805b0755) (q (ReplayFast.packedGroup 5 0x4e0028009059a085c10f8d848013002402f82108013001417e80271176004c5b980050006002400b801316e600141818003056e20dc357873d0dd20d5c3f58d4c802f004c5b9800506060c040018cd7002e0adc678873d18ae0d5c0c78d4d02c21fac18d816704b619c200bc01316e600140018009801200561ab835d002d004e007800505fa16844b7401180420b3417b400f800a0c0c17e8971001a178c00282fd000616a42d586e9124e00e44b2826312ad0036002830105fa1ffa002c00d0006004400787ef000a0ca4271874b09d600a447c863b11ea131400082c48023000c01388a8801b000c01388a900220034001800f120623bc3f785a911fe166c2f185ab0dd201a413d88f910da0e7c14e8d90801b0034008c005002900360018027001a004c01488a8801b000c0088003004a130400684d1098a199447b400d804a1304001800d0992199447840298dfa046435140259c52195c00188f9000623d4012800311fd009600188fd089212842868024804f0c1400182f911dd009600188fb05fa256a011c67d04a5008614582bd07960f046a7401f80ea013c16081d0803b0074180831111d500763f682fd0ff5006e00d8217043a2cea00dcb39045a323a005c0f10015006626081b6802f396470a401580062412009c003002323bc18880030fdd003e001831111dd000600082910026003c00080108027003c1e94011856e0a34477400f80020d741ab800f1c2a3964148400f86ba141400786651bfe01bc009803b0f1e05ba007c29100031f2c00882ff001e154c00a80190446005c000822b172d005e17f80171a7900663e582ff001e154c5c48d810002005e1a487ea802b1f2c00882ff001e154c116822b1b01004600a822d0452004469c4015802e2244105820d002a02c46ff40179712088c5ae801191221df2007c3570e563852006c003128a0bf4479400b85821cfa004c03d006d00160f580038006020405a80b7000a19f41ad800c800b000c00280090016090c2e3400b80060024154800f00160d1435a400b8012000c00880ad1bfe06040028e2f0016248437f86f3017202dc05a87050c1e005c20781770626020403f80310f75005e05c80b5015a02dc38280111bfe0982007c0090006001400589210dfe1bcc7178181019205dc18987c280170024154800b00061ad432f80b9011e0d140048003002202b46ff86ff0de600147178181055202e40898119019205cc22d817703560b1a005c003017202d40048243000a38bc15480b7015a1c1417680db0cb61bd405c80b7016a02b438280111bfe002c16b836a80171bfc0c0807b00fa0464064808702ee) (ReplayFast.packedGroup 4 0x506060bf44b880010006004c32b833c8003000400485a700410006009800b00060d5c004800f001a389c2d68013000a0c0417e800100521ffa000c0110026002c00183571c2a1cf4023835d0cfa0ce4004800f000219a42ab855d0ab6075c34384e7000e007a000c0130016000c1ab873d0002005400880130006002c1ae83571c2a19f419c8009001e1574030845d00310056009800b00060d5c39e800100220d7470a83390012003c2ae846100310046009800b00060052005c00505fa0c0c4b88013001e001417e896f0012169c008817f0376001417e896503fe002c00282fd110a0a7c64782cf1a810046005800500360b441678010801700840098017001e001418082fd0006002c00e8837027204f415584e302c21fdc057800f00de1e0422480511afd00465b2822d1a81002e009800b0592004c0058021058a18ec3a58021002e00242d3855d1c52003c0018141015e030c3c08e59007d002e01080090b4e004c0148017000a000c15b811502ca0444000804f001615742ab81f30022006434a8717128e008c19b4021800a0c0c17e8970802f03b407b82c50027001401382fd1175002600282fd004e22ec002800905a2085c10f80030026041410882b71949))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23319 : (runProg 6 (evenMask 217) (s23319,get4 s23319 0) p23319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h88 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s23319 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z6040,Z943,Z943⟩,⟨Z1951,Z6976,Z1951,Z1951⟩,Z2863⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5244 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6324 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R (R Z7191 u80 80) u88 88),Z2164,Z2164⟩,(R u126 Z3197 126)⟩,⟨⟨Z440,(R (R Z5505 u63 63) u127 127),Z440,Z440⟩,⟨(R u28 (R u20 Z1402 20) 28),Z6640,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u126 Z2390 126),(R (R Z7441 u80 80) u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3670⟩,⟨⟨Z625,(R (R Z5737 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z6831 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z7701 u88 88),Z2647,Z2647⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4935,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),Z6104,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1992 7),Z7021,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2899 u64 64)⟩,⟨⟨Z296,(R (R Z5309 u63 63) u127 127),Z296,Z296⟩,⟨Z1197,Z6404,Z1197,Z1197⟩,⟨Z2210,(R Z7243 u88 88),Z2210,Z2210⟩,Z3375⟩,⟨⟨Z488,(R Z5559 u109 109),Z488,Z488⟩,⟨Z1464,Z6704,Z1464,Z1464⟩,⟨(R Z2452 u127 127),(R Z7473 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3763⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1791,Z6861,Z1791,Z1791⟩,⟨(R u36 (R u20 Z2685 20) 36),(R Z7732 u88 88),(R u36 (R u20 Z2685 20) 36),(R u36 (R u20 Z2685 20) 36)⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4987 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z6184,Z1044,Z1044⟩,⟨(R u36 Z2035 36),(R Z7057 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5372 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1322,Z6476,Z1322,Z1322⟩,⟨Z2242,Z7277,Z2242,Z2242⟩,Z3443⟩,⟨⟨Z545,(R Z5608 u96 96),Z545,Z545⟩,⟨(R u62 Z1519 62),Z6760,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2518 57),(R Z7579 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863⟩,⟨⟨(R u71 Z745 71),Z5850,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1827 36),Z6892,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2761,Z7809,Z2761,Z2761⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z5052,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨Z1079,(R Z6252 u88 88),Z1079,Z1079⟩,⟨(R Z2081 u100 100),(R Z7120 u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5417 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,(R Z6532 u88 88),Z1381,Z1381⟩,⟨Z2272,(R Z7349 u88 88),Z2272,Z2272⟩,Z3531⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5637 u63 63) u96 96) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1609,Z6806,Z1609,Z1609⟩,⟨(R (R u114 Z2607 114) u122 122),Z7627,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z4044⟩,⟨⟨(R u65 Z840 65),(R Z5972 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6916,Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z7849,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z6048,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,(R Z6984 u88 88),Z1965,Z1965⟩,Z2874⟩,⟨⟨Z267,Z5265,Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z6340 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z7198 u80 80),Z2177,Z2177⟩,Z3318⟩,⟨⟨Z470,(R Z5511 u96 96),Z470,Z470⟩,⟨(R u28 Z1407 28),Z6656,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2396 u109 109),(R Z7456 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3707⟩,⟨⟨(R Z650 u109 109),Z5750,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u36 Z1723 36),(R Z6835 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2657,(R Z7707 u88 88),Z2657,Z2657⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4944 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z6120,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1997 7),Z7029,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z316 7),(R (R Z5326 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),Z6424,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z7257,Z2220,Z2220⟩,Z3384⟩,⟨⟨Z515,(R (R Z5571 u63 63) u127 127),Z515,Z515⟩,⟨(R Z1496 u94 94),Z6715,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2461,(R Z7481 u80 80),Z2461,Z2461⟩,Z3826⟩,⟨⟨Z705,(R (R Z5815 u63 63) u127 127),Z705,Z705⟩,⟨(R Z1814 u100 100),Z6867,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2697,Z7777,Z2697,Z2697⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1050,Z6204,Z1050,Z1050⟩,⟨(R u36 Z2047 36),Z7063,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z334,Z5379,Z334,Z334⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6492,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),Z7286,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3469⟩,⟨⟨(R u28 Z549 28),(R Z5614 u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1574,Z6772,Z1574,Z1574⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7587 u88 88),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3874⟩,⟨⟨(R u71 Z751 71),Z5866,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1832 36),Z6896,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2769,Z7814,Z2769,Z2769⟩,Z4749⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5056 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1108,Z6272,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z7126 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3105⟩,⟨⟨(R u1 Z392 1),Z5427,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z6584,Z1387,Z1387⟩,⟨Z2284,Z7382,Z2284,Z2284⟩,Z3610⟩,⟨⟨Z587,(R Z5648 u96 96),Z587,Z587⟩,⟨(R u28 Z1623 28),Z6811,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7638 u88 88),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z4192⟩,⟨⟨(R u65 Z853 65),(R Z5988 u88 88),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6925,Z1903,Z1903⟩,(R u126 (R u114 Z2816 114) 126),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4898,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z6060 u88 88),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1975,(R Z6990 u88 88),Z1975,Z1975⟩,Z2878⟩,⟨⟨Z271,(R Z5277 u109 109),Z271,Z271⟩,⟨(R u71 Z1171 71),Z6356,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),Z7223,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3326⟩,⟨⟨Z478,(R Z5517 u96 96),Z478,Z478⟩,⟨(R u28 (R u20 Z1411 20) 28),Z6672,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2423,(R Z7461 u80 80),Z2423,Z2423⟩,Z3715⟩,⟨⟨Z654,Z5759,Z654,Z654⟩,⟨(R u114 Z1755 114),Z6849,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2663,(R Z7716 u88 88),Z2663,Z2663⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z989 20),Z6144,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2013 71),(R Z7042 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z321 71),(R Z5343 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),Z6440,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z7263,Z2226,Z2226⟩,Z3390⟩,⟨⟨Z525,(R (R Z5583 u63 63) u127 127),Z525,Z525⟩,⟨(R u62 Z1504 62),Z6732,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7490 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3831⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1819 36),Z6879,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2722,Z7791,Z2722,Z2722⟩,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,Z6220,Z1064,Z1064⟩,⟨Z2070,(R Z7075 u80 80),Z2070,Z2070⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5389 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),(R Z6512 u88 88),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2253 36),(R Z7299 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3473⟩,⟨⟨(R u28 Z554 28),(R Z5621 u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1590,(R Z6786 u80 80),Z1590,Z1590⟩,⟨(R u121 Z2550 121),Z7607,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3878⟩,⟨⟨Z774,(R (R Z5872 u63 63) u127 127),Z774,Z774⟩,⟨(R u36 Z1836 36),Z6900,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2780 62),Z7826,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4774⟩⟩,⟨⟨⟨Z194,Z5225,Z194,Z194⟩,⟨(R (R Z1126 u88 88) u94 94),Z6288,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z7151,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u65 Z421 65),Z5464,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1391 u92 92),Z6600,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2292 u100 100),(R Z7421 u80 80),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3642⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R (R Z5652 u63 63) u96 96) u127 127),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z6815,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z7669,Z2623,Z2623⟩,Z4236⟩,⟨⟨(R u114 Z897 114),Z6008,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1923 u109 109),(R Z6938 u80 80),(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z2837,(R (R Z4825 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z6076,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1984 7),Z7012,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2885⟩,⟨⟨Z292,(R (R Z5297 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1177 u88 88),Z6380,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,Z7237,Z2198,Z2198⟩,Z3337⟩,⟨⟨Z482,Z5537,Z482,Z482⟩,⟨Z1447,Z6684,Z1447,Z1447⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7467 u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z683,Z5784,Z683,Z683⟩,⟨(R Z1760 u100 100),Z6856,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2674 36),(R Z7726 u88 88),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4971 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z6168,Z1027,Z1027⟩,⟨(R u71 Z2021 71),Z7051,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),(R Z5350 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),Z6460,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7268,Z2236,Z2236⟩,Z3427⟩,⟨⟨Z540,(R Z5601 u96 96),Z540,Z540⟩,⟨(R u62 Z1513 62),Z6751,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7518 u88 88),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1823 36),Z6887,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2732,Z7800,Z2732,Z2732⟩,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5041 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1074,(R Z6236 u80 80),Z1074,Z1074⟩,⟨(R Z2077 u100 100),(R Z7107 u88 88),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z342 7),Z5410,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R Z6520 u88 88),Z1359,Z1359⟩,⟨(R u36 Z2259 36),(R Z7332 u88 88),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3519⟩,⟨⟨(R u28 Z558 28),(R (R Z5625 u96 96) u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6795 u88 88),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u114 Z2596 114),Z7614,(R u114 Z2596 114),(R u114 Z2596 114)⟩,(R Z4000 u96 96)⟩,⟨⟨Z782,Z5956,Z782,Z782⟩,⟨Z1873,Z6911,Z1873,Z1873⟩,⟨(R u62 Z2792 62),Z7836,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4781⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5233,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6304 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z7163,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z5480 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6620,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2313,(R (R Z7436 u80 80) u88 88),Z2313,Z2313⟩,Z3651⟩,⟨⟨Z615,Z5722,Z615,Z615⟩,⟨(R u65 Z1695 65),Z6820,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,Z7682,Z2642,Z2642⟩,Z4303⟩,⟨⟨(R u114 Z910 114),Z6024,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1931,(R Z6944 u80 80),Z1931,Z1931⟩,Z2854,(R Z4833 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z6041 u80 80),Z958,Z958⟩,⟨Z1954,Z6980,Z1954,Z1954⟩,Z2864⟩,⟨⟨Z247,(R Z5245 u96 96),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z6328 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z7194 u80 80),Z2166,Z2166⟩,(R u126 Z3198 126)⟩,⟨⟨Z459,(R (R Z5507 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6644,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u126 Z2391 126),(R (R Z7443 u80 80) u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677⟩,⟨⟨Z646,Z5745,Z646,Z646⟩,⟨(R u65 Z1704 65),(R Z6832 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z7702 u88 88),Z2649,Z2649⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4938,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6108,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1993 7),Z7022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2900 u64 64)⟩,⟨⟨Z298,Z5310,Z298,Z298⟩,⟨(R u20 Z1200 20),(R Z6408 u88 88),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2212,(R Z7244 u88 88),Z2212,Z2212⟩,Z3376⟩,⟨⟨Z491,(R Z5562 u109 109),Z491,Z491⟩,⟨Z1485,Z6708,Z1485,Z1485⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7477 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3784⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5812,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,Z6862,Z1805,Z1805⟩,⟨(R u36 (R u20 Z2686 20) 36),Z7769,(R u36 (R u20 Z2686 20) 36),(R u36 (R u20 Z2686 20) 36)⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4988 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z6188,Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z7059,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),Z5373,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6480,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2243,Z7278,Z2243,Z2243⟩,Z3445⟩,⟨⟨Z546,(R (R Z5609 u96 96) u109 109),Z546,Z546⟩,⟨(R u62 Z1520 62),(R Z6764 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7582 u88 88),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3866⟩,⟨⟨(R u71 Z746 71),(R (R Z5851 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1828 36),Z6893,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,Z7811,Z2764,Z2764⟩,(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z5053 u63 63) u127 127),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨Z1082,Z6260,Z1082,Z1082⟩,⟨(R Z2082 u100 100),(R Z7121 u88 88),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3071⟩,⟨⟨(R u71 Z367 71),(R Z5418 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,Z6572,Z1384,Z1384⟩,⟨Z2274,Z7377,Z2274,Z2274⟩,Z3550⟩,⟨⟨Z574,(R Z5645 u96 96),Z574,Z574⟩,⟨(R u28 Z1611 28),(R Z6807 u88 88),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7634 u88 88),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,(R Z4069 u96 96)⟩,⟨⟨(R u65 Z843 65),Z5976,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6919,Z1893,Z1893⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7850,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4887,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z6052,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1972,(R Z6985 u88 88),Z1972,Z1972⟩,(R Z2875 u127 127)⟩,⟨⟨Z268,Z5266,Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z6344 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u122 122),(R Z7200 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3319⟩,⟨⟨Z472,(R Z5512 u96 96),Z472,Z472⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6660,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2401,(R Z7457 u80 80),Z2401,Z2401⟩,Z3708⟩,⟨⟨(R Z651 u109 109),(R (R Z5752 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1743,(R Z6837 u88 88),Z1743,Z1743⟩,⟨Z2658,(R Z7708 u88 88),Z2658,Z2658⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4950,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),Z6124,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2007 71),Z7030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2926 u88 88) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5327 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z6428,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z7258,Z2222,Z2222⟩,Z3385⟩,⟨⟨Z518,Z5577,Z518,Z518⟩,⟨(R Z1497 u94 94),(R Z6716 u80 80),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2463,(R Z7482 u80 80),Z2463,Z2463⟩,Z3828⟩,⟨⟨(R u7 Z707 7),(R (R Z5816 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u100 100),Z6868,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u114 Z2703 114),Z7778,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5009,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,Z6208,Z1053,Z1053⟩,⟨Z2054,Z7066,Z2054,Z2054⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z335 7),Z5380,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z6500 u88 88),Z1341,Z1341⟩,⟨Z2248,Z7288,Z2248,Z2248⟩,Z3470⟩,⟨⟨Z551,(R Z5615 u96 96),Z551,Z551⟩,⟨(R Z1577 u63 63),(R Z6779 u80 80),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2544 121),Z7601,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3875⟩,⟨⟨(R Z754 u80 80),(R (R Z5868 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1833 36),Z6897,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2770,Z7822,Z2770,Z2770⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5207 u63 63) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1109,Z6276,Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R Z7127 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5440 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1388 u92 92),Z6588,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,Z7388,Z2287,Z2287⟩,Z3611⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R (R Z5649 u63 63) u96 96) u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1659,Z6812,Z1659,Z1659⟩,⟨Z2613,(R Z7639 u88 88),Z2613,Z2613⟩,Z4196⟩,⟨⟨(R u65 Z856 65),Z5996,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z6927,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z2818 126),(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4900 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6068,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1976,(R Z6991 u88 88),Z1976,Z1976⟩,Z2881⟩,⟨⟨Z285,Z5283,Z285,Z285⟩,⟨(R u71 Z1172 71),(R Z6360 u88 88),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),Z7225,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3328⟩,⟨⟨Z479,(R Z5519 u96 96),Z479,Z479⟩,⟨(R u28 (R u20 Z1412 20) 28),Z6676,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R Z2425 u63 63),(R Z7463 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3716⟩,⟨⟨Z657,(R Z5766 u109 109),Z657,Z657⟩,⟨Z1756,Z6850,Z1756,Z1756⟩,⟨Z2665,(R Z7717 u88 88),Z2665,Z2665⟩,(R (R Z4440 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4965 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6148,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u71 Z2016 71),Z7045,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z322 71),(R Z5345 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z6444,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,Z7265,Z2230,Z2230⟩,Z3415⟩,⟨⟨Z529,Z5584,Z529,Z529⟩,⟨(R u62 Z1507 62),(R Z6733 u80 80),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2485,Z7496,Z2485,Z2485⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R Z5832 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1820 36),Z6884,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2723,Z7792,Z2723,Z2723⟩,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,Z6224,Z1070,Z1070⟩,⟨Z2071,(R Z7077 u80 80),Z2071,Z2071⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,(R Z6516 u88 88),Z1352,Z1352⟩,⟨Z2254,(R Z7300 u80 80),Z2254,Z2254⟩,Z3501⟩,⟨⟨Z555,(R Z5622 u96 96),Z555,Z555⟩,⟨Z1591,(R Z6788 u80 80),Z1591,Z1591⟩,⟨(R u121 Z2551 121),Z7608,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3881⟩,⟨⟨Z777,Z5902,Z777,Z777⟩,⟨(R u36 Z1838 36),(R Z6906 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2781 62),Z7828,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4775⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5226,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z6292,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2123 121),Z7153,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3124⟩,⟨⟨(R u65 Z422 65),Z5466,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u92 92),Z6604,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2294 u100 100),(R (R Z7423 u80 80) u88 88),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3644⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5714,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),Z6816,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7672,Z2632,Z2632⟩,Z4248⟩,⟨⟨(R u114 Z899 114),Z6012,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1924,(R Z6939 u80 80),Z1924,Z1924⟩,(R Z2850 u63 63),(R Z4829 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4924 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),Z6080,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1986 7),Z7015,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2888⟩,⟨⟨Z293,(R (R Z5306 u63 63) u127 127),Z293,Z293⟩,⟨(R u20 Z1187 20),Z6384,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2200,(R Z7239 u88 88),Z2200,Z2200⟩,Z3341⟩,⟨⟨Z483,Z5538,Z483,Z483⟩,⟨Z1450,Z6688,Z1450,Z1450⟩,⟨(R Z2449 u109 109),(R Z7469 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3758⟩,⟨⟨Z687,(R (R Z5788 u63 63) u127 127),Z687,Z687⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,⟨(R u36 (R u20 Z2676 20) 36),(R Z7727 u88 88),(R u36 (R u20 Z2676 20) 36),(R u36 (R u20 Z2676 20) 36)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4975,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z6172,Z1032,Z1032⟩,⟨(R u71 Z2022 71),Z7052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5351 u63 63) u96 96) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,Z6464,Z1288,Z1288⟩,⟨Z2238,Z7271,Z2238,Z2238⟩,Z3428⟩,⟨⟨Z541,(R Z5605 u96 96),Z541,Z541⟩,⟨(R u62 Z1515 62),(R Z6753 u88 88),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7520 u88 88),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3860⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1824 36),Z6888,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2735,Z7801,Z2735,Z2735⟩,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5049,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z6240,Z1075,Z1075⟩,⟨(R Z2078 u100 100),Z7111,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5414 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1360,(R Z6524 u88 88),Z1360,Z1360⟩,⟨(R u36 Z2260 36),Z7336,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3521⟩,⟨⟨(R u28 Z563 28),(R (R (R (R Z5631 u63 63) u96 96) u109 109) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6801,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u114 Z2599 114),Z7616,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z4021⟩,⟨⟨Z783,Z5960,Z783,Z783⟩,⟨Z1874,Z6912,Z1874,Z1874⟩,⟨(R u126 Z2800 126),Z7843,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4782⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5234 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z6308 u80 80) u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z7164,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1398 28),Z6628,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2316 u46 46),(R (R Z7437 u80 80) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3656⟩,⟨⟨Z620,Z5723,Z620,Z620⟩,⟨(R u65 Z1698 65),Z6821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2643,Z7684,Z2643,Z2643⟩,Z4308⟩,⟨⟨(R Z911 u84 84),Z6028,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1937,Z6957,Z1937,Z1937⟩,Z2855,(R Z4835 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z6043 u80 80),Z961,Z961⟩,⟨Z1957,Z6981,Z1957,Z1957⟩,(R Z2872 u127 127)⟩,⟨⟨Z263,(R (R (R Z5246 u63 63) u96 96) u127 127),Z263,Z263⟩,⟨(R u7 Z1145 7),(R Z6332 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z7195 u80 80),Z2171,Z2171⟩,(R u126 Z3207 126)⟩,⟨⟨Z461,(R (R Z5508 u63 63) u127 127),Z461,Z461⟩,⟨(R u28 (R u20 Z1405 20) 28),Z6648,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u126 Z2393 126),(R Z7453 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R Z647 u109 109),Z5747,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1706,(R Z6833 u88 88),Z1706,Z1706⟩,⟨Z2652,(R Z7703 u88 88),Z2652,Z2652⟩,(R Z4369 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4939 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z982 20),(R Z6112 u80 80),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),Z7027,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z312 7),(R (R Z5311 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1206,Z6416,Z1206,Z1206⟩,⟨Z2216,(R Z7246 u88 88),Z2216,Z2216⟩,Z3378⟩,⟨⟨Z493,(R Z5563 u109 109),Z493,Z493⟩,⟨Z1487,Z6712,Z1487,Z1487⟩,⟨Z2454,(R Z7479 u80 80),Z2454,Z2454⟩,Z3823⟩,⟨⟨(R Z703 u94 94),(R (R Z5813 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1808,Z6865,Z1808,Z1808⟩,⟨(R u114 Z2693 114),Z7771,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4989 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,(R Z6192 u88 88),Z1047,Z1047⟩,⟨(R u36 Z2042 36),Z7060,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),Z5375,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6484,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2244 36),Z7283,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3446⟩,⟨⟨Z547,(R Z5610 u96 96),Z547,Z547⟩,⟨Z1553,Z6766,Z1553,Z1553⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7584 u88 88),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3868⟩,⟨⟨(R u71 Z748 71),(R (R Z5852 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1829 36),Z6894,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2766,Z7812,Z2766,Z2766⟩,Z4734⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z5054,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1088,Z6264,Z1088,Z1088⟩,⟨Z2083,(R Z7123 u88 88),Z2083,Z2083⟩,(R u28 Z3091 28)⟩,⟨⟨Z387,Z5420,Z387,Z387⟩,⟨Z1385,Z6576,Z1385,Z1385⟩,⟨Z2275,Z7378,Z2275,Z2275⟩,Z3570⟩,⟨⟨Z576,(R (R (R Z5646 u63 63) u96 96) u127 127),Z576,Z576⟩,⟨(R u28 Z1612 28),Z6809,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7635 u88 88),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,(R Z4072 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z6920,Z1895,Z1895⟩,⟨(R u126 Z2812 126),Z7851,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4888 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z6056,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1973,(R Z6987 u88 88),Z1973,Z1973⟩,(R Z2876 u127 127)⟩,⟨⟨Z269,Z5268,Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z6348 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),(R Z7201 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3320⟩,⟨⟨Z476,(R (R Z5513 u96 96) u109 109),Z476,Z476⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6664,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2402,(R Z7458 u80 80),Z2402,Z2402⟩,Z3710⟩,⟨⟨Z652,Z5754,Z652,Z652⟩,⟨(R u114 Z1744 114),(R Z6838 u88 88),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2659,(R Z7713 u88 88),Z2659,Z2659⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4951 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z6128 u88 88),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u71 Z2010 71),Z7032,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2928 u88 88) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z5341 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z6432,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z7260,Z2224,Z2224⟩,Z3386⟩,⟨⟨Z519,(R (R Z5580 u63 63) u127 127),Z519,Z519⟩,⟨(R Z1498 u94 94),Z6718,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2472,(R Z7484 u80 80),Z2472,Z2472⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5819 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u100 100),Z6875,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7787,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4603⟩⟩,⟨⟨⟨Z87,Z5012,Z87,Z87⟩,⟨Z1054,Z6212,Z1054,Z1054⟩,⟨Z2058,(R Z7069 u80 80),Z2058,Z2058⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z5381 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),(R Z6504 u88 88),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2250 36),Z7289,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3471⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1578 u63 63),(R Z6780 u80 80),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2547 121),Z7603,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3876⟩,⟨⟨Z770,Z5869,Z770,Z770⟩,⟨(R u36 Z1834 36),Z6898,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2771,Z7823,Z2771,Z2771⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5221 u63 63) u127 127),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6280,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2112 121),Z7145,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z5441 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u92 92),Z6592,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u100 100),Z7392,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3613⟩,⟨⟨(R Z594 u80 80),(R Z5650 u96 96),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1663 1),Z6813,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R Z7641 u88 88),Z2619,Z2619⟩,Z4200⟩,⟨⟨Z859,Z6000,Z859,Z859⟩,⟨(R Z1921 u109 109),Z6928,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z2825,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4901,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),Z6072,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1977,Z7009,Z1977,Z1977⟩,Z2882⟩,⟨⟨Z287,(R (R Z5284 u63 63) u127 127),Z287,Z287⟩,⟨(R u71 Z1174 71),Z6368,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z7227 u88 88),Z2189,Z2189⟩,Z3333⟩,⟨⟨Z480,(R (R (R Z5520 u63 63) u96 96) u127 127),Z480,Z480⟩,⟨(R u28 Z1413 28),Z6680,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2427 u63 63),(R Z7464 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3739⟩,⟨⟨Z663,Z5772,Z663,Z663⟩,⟨(R u114 Z1757 114),Z6851,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2666,(R Z7719 u88 88),Z2666,Z2666⟩,(R Z4441 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4966 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z6151,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z7046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z324 71),(R Z5347 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z6448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z7266,Z2233,Z2233⟩,Z3422⟩,⟨⟨Z535,(R (R Z5585 u63 63) u127 127),Z535,Z535⟩,⟨(R u62 Z1509 62),Z6735,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2491,Z7498,Z2491,Z2491⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5833 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1821 36),Z6885,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2729,Z7793,Z2729,Z2729⟩,Z4696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,Z6228,Z1072,Z1072⟩,⟨Z2072,(R Z7080 u80 80),Z2072,Z2072⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z340 7),Z5401,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,(R Z6517 u88 88),Z1353,Z1353⟩,⟨(R u36 Z2256 36),(R Z7303 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3503⟩,⟨⟨(R u28 Z556 28),(R Z5623 u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1600 u96 96),(R Z6789 u80 80),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u114 Z2589 114),Z7612,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3966⟩,⟨⟨Z779,Z5918,Z779,Z779⟩,⟨(R u36 Z1844 36),Z6909,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u62 Z2786 62),Z7829,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5227 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6296 u80 80),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z7154,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z5472 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z6612,Z1393,Z1393⟩,⟨Z2308,(R Z7433 u80 80),Z2308,Z2308⟩,Z3645⟩,⟨⟨Z599,Z5715,Z599,Z599⟩,⟨(R u65 Z1692 65),Z6817,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z7673,Z2634,Z2634⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u114 Z908 114),Z6016,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1925,(R Z6941 u80 80),Z1925,Z1925⟩,(R Z2851 u63 63),(R (R Z4830 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4928,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6092,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u7 Z1987 7),Z7017,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2894⟩,⟨⟨Z294,Z5307,Z294,Z294⟩,⟨(R u20 Z1193 20),Z6392,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2206,(R Z7240 u88 88),Z2206,Z2206⟩,Z3372⟩,⟨⟨Z485,Z5540,Z485,Z485⟩,⟨Z1455,Z6696,Z1455,Z1455⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7470 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3760⟩,⟨⟨Z696,(R Z5794 u109 109),Z696,Z696⟩,⟨(R u36 Z1771 36),Z6859,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2683 36),(R Z7728 u88 88),(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4978 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z6176 u80 80),Z1038,Z1038⟩,⟨(R u71 Z2023 71),(R Z7053 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z328 71),Z5370,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1302 28),Z6468,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,Z7273,Z2239,Z2239⟩,Z3430⟩,⟨⟨Z543,(R Z5606 u96 96),Z543,Z543⟩,⟨(R u62 Z1516 62),Z6755,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7535,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3861⟩,⟨⟨(R u7 Z725 7),(R (R Z5846 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1825 36),Z6889,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2738,Z7802,Z2738,Z2738⟩,(R (R Z4720 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z6244,Z1076,Z1076⟩,⟨(R Z2079 u100 100),Z7117,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z344 7),Z5415,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R Z6528 u88 88),Z1378,Z1378⟩,⟨(R u36 Z2262 36),Z7342,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3522⟩,⟨⟨Z564,(R Z5635 u96 96),Z564,Z564⟩,⟨(R (R Z1604 u96 96) u127 127),Z6802,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u114 Z2602 114),Z7622,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z4023⟩,⟨⟨Z784,Z5964,Z784,Z784⟩,⟨Z1879,Z6913,Z1879,Z1879⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7844,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z6316 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),Z7166,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5493 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z6632,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R u126 Z2386 126),(R (R Z7439 u80 80) u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨Z621,(R Z5729 u109 109),Z621,Z621⟩,⟨(R u65 Z1700 65),Z6822,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z7698 u88 88),Z2645,Z2645⟩,(R Z4320 u96 96)⟩,⟨⟨Z917,Z6032,Z917,Z917⟩,⟨Z1943,(R Z6971 u88 88),Z1943,Z1943⟩,Z2857,(R Z4836 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z6044 u80 80),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,(R Z6983 u88 88),Z1963,Z1963⟩,(R Z2873 u127 127)⟩,⟨⟨Z265,Z5264,Z265,Z265⟩,⟨(R u7 Z1146 7),(R Z6336 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,(R Z7197 u80 80),Z2173,Z2173⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z469,(R Z5510 u96 96),Z469,Z469⟩,⟨(R u28 Z1406 28),Z6652,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2394 126),(R Z7454 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3696⟩,⟨⟨(R Z649 u109 109),Z5748,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1712,(R Z6834 u88 88),Z1712,Z1712⟩,⟨Z2655,(R Z7705 u88 88),Z2655,Z2655⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),Z6116,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1996 7),Z7028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2910⟩,⟨⟨(R u7 Z314 7),(R (R Z5312 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z6420,Z1235,Z1235⟩,⟨Z2219,(R Z7247 u88 88),Z2219,Z2219⟩,Z3382⟩,⟨⟨Z514,(R (R (R Z5565 u63 63) u109 109) u127 127),Z514,Z514⟩,⟨(R Z1495 u94 94),Z6713,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2459,(R Z7480 u80 80),Z2459,Z2459⟩,Z3824⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5814,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1813 u100 100),Z6866,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u114 Z2694 114),Z7772,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,Z6200,Z1049,Z1049⟩,⟨Z2044,Z7061,Z2044,Z2044⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z333 71),Z5377,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6488,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2245,Z7285,Z2245,Z2245⟩,Z3456⟩,⟨⟨Z548,(R Z5613 u96 96),Z548,Z548⟩,⟨Z1554,Z6770,Z1554,Z1554⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7586 u88 88),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3873⟩,⟨⟨(R u71 Z749 71),(R (R Z5865 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1831 36),Z6895,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2767,Z7813,Z2767,Z2767⟩,Z4737⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5055 u63 63) u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1102,Z6268,Z1102,Z1102⟩,⟨(R u57 Z2086 57),(R Z7124 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5423 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z6580,Z1386,Z1386⟩,⟨Z2278,Z7379,Z2278,Z2278⟩,Z3609⟩,⟨⟨Z581,(R Z5647 u96 96),Z581,Z581⟩,⟨Z1614,Z6810,Z1614,Z1614⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7636 u88 88),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z4116⟩,⟨⟨(R u65 Z851 65),Z5984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z6924,Z1897,Z1897⟩,(R u126 (R u114 Z2815 114) 126),Z4796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4896,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z6057 u88 88),Z969,Z969⟩,⟨Z1974,(R Z6988 u88 88),Z1974,Z1974⟩,(R Z2877 u127 127)⟩,⟨⟨Z270,Z5275,Z270,Z270⟩,⟨(R u71 Z1169 71),Z6352,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),(R Z7216 u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3322⟩,⟨⟨Z477,(R Z5514 u96 96),Z477,Z477⟩,⟨(R u28 Z1410 28),Z6668,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2414,(R Z7459 u80 80),Z2414,Z2414⟩,Z3713⟩,⟨⟨Z653,Z5757,Z653,Z653⟩,⟨(R u114 Z1746 114),Z6848,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2660,(R Z7714 u88 88),Z2660,Z2660⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6136,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u71 Z2012 71),Z7033,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2930 u88 88) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z5342 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1271 121),Z6436,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z7261,Z2225,Z2225⟩,Z3388⟩,⟨⟨Z522,Z5581,Z522,Z522⟩,⟨Z1499,Z6722,Z1499,Z1499⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7485 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1817,Z6877,Z1817,Z1817⟩,⟨Z2719,Z7790,Z2719,Z2719⟩,Z4616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5013 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z6216,Z1058,Z1058⟩,⟨Z2064,(R Z7074 u80 80),Z2064,Z2064⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z337 7),Z5383,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1347 28),(R Z6508 u88 88),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2251 36),(R Z7294 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3472⟩,⟨⟨Z553,(R (R Z5617 u96 96) u109 109),Z553,Z553⟩,⟨(R Z1579 u63 63),(R Z6785 u80 80),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z7605,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3877⟩,⟨⟨Z771,(R (R Z5871 u63 63) u127 127),Z771,Z771⟩,⟨(R u36 Z1835 36),Z6899,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2774 62),Z7824,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5222 u96 96),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6284,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),Z7149,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u92 92),Z6596,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2290 u100 100),(R Z7398 u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3620⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),Z6814,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,Z7668,Z2620,Z2620⟩,(R Z4204 u96 96)⟩,⟨⟨Z864,Z6004,Z864,Z864⟩,⟨(R Z1922 u109 109),(R Z6933 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,Z2826,(R (R Z4812 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4903 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6073,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u7 Z1981 7),Z7011,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2884⟩,⟨⟨Z290,(R Z5288 u109 109),Z290,Z290⟩,⟨(R u71 Z1175 71),Z6376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z7231,Z2196,Z2196⟩,Z3335⟩,⟨⟨Z481,(R Z5534 u109 109),Z481,Z481⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6683,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2434,(R Z7465 u80 80),Z2434,Z2434⟩,Z3754⟩,⟨⟨(R Z678 u46 46),Z5781,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u114 Z1758 114),Z6852,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u36 Z2672 36),(R Z7723 u88 88),(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4968,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z6152,Z1025,Z1025⟩,⟨(R u71 Z2019 71),Z7048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),(R Z5349 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),(R Z6452 u88 88),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7267,Z2235,Z2235⟩,Z3425⟩,⟨⟨Z538,(R (R Z5586 u63 63) u127 127),Z538,Z538⟩,⟨(R u62 Z1510 62),(R Z6749 u80 80),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2501 u128 128),Z7510,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1822 36),(R Z6886 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2731,Z7799,Z2731,Z2731⟩,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5028 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1073,Z6232,Z1073,Z1073⟩,⟨Z2076,Z7105,Z2076,Z2076⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5402 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z6519 u88 88),Z1358,Z1358⟩,⟨(R u36 Z2257 36),Z7330,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3505⟩,⟨⟨Z557,(R (R (R Z5624 u63 63) u96 96) u127 127),Z557,Z557⟩,⟨(R (R Z1601 u96 96) u127 127),Z6793,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u114 Z2590 114),Z7613,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3988⟩,⟨⟨Z780,Z5930,Z780,Z780⟩,⟨Z1871,Z6910,Z1871,Z1871⟩,⟨(R u62 Z2787 62),Z7831,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5231,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z6300 u80 80),Z1129,Z1129⟩,⟨(R Z2131 u109 109),Z7157,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u65 Z427 65),Z5474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1395 28),Z6616,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2310,(R (R Z7435 u80 80) u88 88),Z2310,Z2310⟩,Z3647⟩,⟨⟨Z609,(R Z5717 u109 109),Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z6818 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7681,Z2635,Z2635⟩,(R Z4264 u96 96)⟩,⟨⟨(R u114 Z909 114),Z6020,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1928,(R Z6942 u80 80),Z1928,Z1928⟩,Z2852,(R Z4831 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4933,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z6100,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1990 7),Z7018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2897⟩,⟨⟨Z295,Z5308,Z295,Z295⟩,⟨(R u20 Z1195 20),Z6400,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2207,(R Z7241 u88 88),Z2207,Z2207⟩,Z3373⟩,⟨⟨Z486,(R (R Z5558 u63 63) u127 127),Z486,Z486⟩,⟨Z1461,Z6700,Z1461,Z1461⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7471 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3762⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5800,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1773 36),Z6860,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u20 Z2684 20),(R Z7729 u88 88),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4983 u96 96) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z6180,Z1041,Z1041⟩,⟨Z2030,Z7055,Z2030,Z2030⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z329 71),Z5371,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1313,Z6472,Z1313,Z1313⟩,⟨Z2241,Z7274,Z2241,Z2241⟩,Z3441⟩,⟨⟨Z544,(R (R (R Z5607 u63 63) u96 96) u127 127),Z544,Z544⟩,⟨(R u62 Z1518 62),Z6758,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7567 u88 88),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3862⟩,⟨⟨(R u71 Z742 71),(R (R Z5849 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1826 36),(R Z6890 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2757,Z7808,Z2757,Z2757⟩,Z4723⟩⟩,⟨⟨⟨Z141,Z5051,Z141,Z141⟩,⟨Z1077,Z6248,Z1077,Z1077⟩,⟨Z2080,(R Z7119 u88 88),Z2080,Z2080⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5416 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z6529 u88 88),Z1379,Z1379⟩,⟨Z2269,(R Z7346 u88 88),Z2269,Z2269⟩,Z3524⟩,⟨⟨(R u28 Z565 28),(R Z5636 u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1605 u127 127),Z6803,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u114 Z2605 114),Z7626,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z4036⟩,⟨⟨(R u1 Z823 1),Z5968,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6915,Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z7845,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4790⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5243 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6320 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u46 46),Z7169,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z436,(R (R Z5502 u63 63) u127 127),Z436,Z436⟩,⟨(R u28 Z1401 28),Z6636,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2388 126),(R (R Z7440 u80 80) u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3666⟩,⟨⟨Z623,Z5736,Z623,Z623⟩,⟨(R u65 Z1701 65),(R Z6830 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z7700 u88 88),Z2646,Z2646⟩,Z4352⟩,⟨⟨(R u20 Z926 20),Z6036,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1948 u46 46),Z6975,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2858,(R (R (R Z4837 u63 63) u96 96) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23319 ok23319)
