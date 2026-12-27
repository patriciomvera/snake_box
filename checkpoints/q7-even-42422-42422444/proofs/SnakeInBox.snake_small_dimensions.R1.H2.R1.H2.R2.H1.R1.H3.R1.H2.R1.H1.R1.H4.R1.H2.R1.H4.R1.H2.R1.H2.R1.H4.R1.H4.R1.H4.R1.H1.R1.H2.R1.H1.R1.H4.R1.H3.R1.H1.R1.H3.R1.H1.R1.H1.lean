import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822257240352062128152) (lf 155653) (lf 155653)) (node (lf 15369347205) (lf 1080962874669400116) (lf 15369347205) (lf 15369347205)) (node (lf 66526426882073) (lf 7969876238833885413418) (lf 66526426882073) (lf 66526426882073)) (lf 3457357)) (node (node (lf 1187979) (lf 8264961085922410414108) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 983126) (lf 3288719403) (lf 3288719403)) (lf 15101272273) (lf 3408255)) (node (node (lf 7822230218758660702340) (lf 119858042454056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414164371814629402) (lf 1053965465221333078) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407411962059) (lf 12080734260)) (node (node (lf 88521223397517) (lf 8412535051706494795828) (lf 88521223397517) (lf 88521223397517)) (node (lf 114362968260748) (lf 6272613637970259607564) (lf 114362968260748) (lf 114362968260748)) (lf 974935) (lf 123154631229526))) (node (node (node (lf 1122437) (lf 8486457120597125791768) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 8412670160794827784246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12765570287955624935450) (lf 8191327255104513048646) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3318163)) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 3288703017) (lf 16107110512) (lf 3288703017) (lf 3288703017)) (lf 13134604255219359170628) (lf 837755301926486044)) (node (node (lf 1677893641) (lf 1026913080728797224) (lf 1677893641) (lf 1677893641)) (node (lf 105015911309471) (lf 8634103167064992415834) (lf 105015911309471) (lf 105015911309471)) (lf 132507192090855) (lf 98965107179572)) (node (node (lf 10805829787) (lf 126455917625396) (lf 10805829787) (lf 10805829787)) (node (lf 8781650092566125297862) (lf 7453205263087864905748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1966304) (lf 123154362990688))) (node (node (node (lf 79790579942186610048679940) (lf 8486529178191163850776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 8043735281518988918842) (lf 15637749897) (lf 15637749897)) (lf 6510321693) (lf 3457387)) (node (node (lf 1812127763) (lf 981870488727535644) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328744) (lf 1080976068808933452) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9076870068535266394278) (lf 85770967646236)) (node (node (lf 972865490711134356) (lf 7527082324569524437036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377182341) (lf 1053968764695822438) (lf 125908377182341) (lf 125908377182341)) (lf 1657386792259289136) (lf 1106006)) (node (node (lf 88521357631641) (lf 8412670159695316156468) (lf 88521357631641) (lf 88521357631641)) (node (lf 6107619411) (lf 8191327228716233981974) (lf 6107619411) (lf 6107619411)) (lf 3391773) (lf 6715317487938654404632))) (node (node (node (lf 42334217805837) (lf 6862963500321660567580) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 116561923440716) (lf 129205167022243) (lf 129205167022243)) (lf 1008928926708908190) (lf 3408249)) (node (node (lf 117108257235091) (lf 810740297675210792) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252212498582) (lf 8634085149367948017748) (lf 135252212498582) (lf 135252212498582)) (lf 132506789404901) (lf 92368037412904)) (node (node (lf 120409073868947) (lf 8486457131592242069548) (lf 120409073868947) (lf 120409073868947)) (node (lf 129207314800843) (lf 6494001586253917896712) (lf 129207314800843) (lf 129207314800843)) (lf 811059) (lf 1026932874555457612)) (node (node (lf 15235080355) (lf 8855419039062914973748) (lf 15235080355) (lf 15235080355)) (node (lf 119311307530437) (lf 7969876233336327274528) (lf 119311307530437) (lf 119311307530437)) (lf 3522861) (lf 6715389545532692463640)))) (node (node (node (node (lf 1138821) (lf 10201251864) (lf 1138821) (lf 1138821)) (node (lf 1026915284316078212) (lf 116560447045686) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 66526963769369) (lf 7969849220534656024624) (lf 66526963769369) (lf 66526963769369)) (lf 3391829)) (node (node (lf 1695889) (lf 8412553052910864777244) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 1859683) (lf 3539327)) (node (node (lf 87421443301523) (lf 128654135607336) (lf 87421443301523) (lf 87421443301523)) (node (lf 12752216234) (lf 1080989262411497558) (lf 12752216234) (lf 12752216234)) (lf 130857656139978) (lf 98961818288135)) (node (node (lf 87971467575444) (lf 7822257255745224917044) (lf 87971467575444) (lf 87971467575444)) (node (lf 7449731147) (lf 7453250294686092181516) (lf 7449731147) (lf 7449731147)) (lf 16577773750) (lf 126453166162006))) (node (node (node (lf 13221601413) (lf 981868287690981400) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 100063611895862) (lf 26940786663433) (lf 26940786663433)) (node (lf 122610245001371) (lf 8781650096957661364312) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 9731940489) (lf 918820093944234012) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 8486457149184428113996) (lf 62125695672337) (lf 62125695672337)) (lf 15369789637) (lf 954848891969896476)) (node (node (lf 5972893705) (lf 8412724196293774934056) (lf 5972893705) (lf 5972893705)) (node (lf 105015575691422) (lf 1053962167626055770) (lf 105015575691422) (lf 105015575691422)) (lf 132507192058031) (lf 954863185621057590)) (node (node (lf 10671579287) (lf 7822338320538517733428) (lf 10671579287) (lf 10671579287)) (node (lf 12396716465226540220432) (lf 8560009907512451268628) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449) (lf 1080989264223535204))) (node (node (node (lf 684626317392527492) (lf 1035911485232824344) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831877675) (lf 8855392020763685584954) (lf 58827831877675) (lf 58827831877675)) (lf 105180088500219139439820828) (lf 3309935)) (node (node (lf 10403111059) (lf 8486529180390187106332) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1035944469373567060) (lf 3691421747) (lf 3691421747)) (lf 9076870067985174806694) (lf 810740301231980584)) (node (node (lf 1269787) (lf 8412526040109193527340) (lf 1269787) (lf 1269787)) (node (lf 125358554259588) (lf 999892583617118250) (lf 125358554259588) (lf 125358554259588)) (lf 16175194289) (lf 15033491552)) (node (node (lf 123705863938193) (lf 954862085102796852) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698569875) (lf 8191075029336124031002) (lf 14698569875) (lf 14698569875)) (lf 3522845) (lf 8412417942723020161048))) (node (node (node (lf 95118293082253) (lf 7527082315773431414812) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 14227783764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53332690018385) (lf 3506553)) (node (node (lf 86321931657349) (lf 8633886966795087544360) (lf 86321931657349) (lf 86321931657349)) (node (lf 450601) (lf 1026937271326900308) (lf 450601) (lf 450601)) (lf 131957033582820) (lf 810742500255236140)) (node (node (lf 8043618171440365453450) (lf 981879284820557868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1053962173263995018) (lf 6494019600652427411464) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 2023635) (lf 116557561380948)) (node (node (lf 15369314467) (lf 8634085131775761973300) (lf 15369314467) (lf 15369314467)) (node (lf 118761551708356) (lf 8781650066171335786528) (lf 118761551708356) (lf 118761551708356)) (lf 3391797) (lf 6715425574329711493144)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 14564360344) (lf 8560262124484747264048) (lf 14564360344) (lf 14564360344)) (lf 3359063)) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 128658162139236) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 810731505138958360)) (node (node (lf 711652314142883974) (lf 8043735271623384268840) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 104466155389082) (lf 1080992560946430038) (lf 104466155389082) (lf 104466155389082)) (lf 1071985919098699946) (lf 1008905281906409524)) (node (node (lf 2214846491) (lf 8633913994989921583156) (lf 2214846491) (lf 2214846491)) (node (lf 14966989007) (lf 5903633724897170210836) (lf 14966989007) (lf 14966989007)) (lf 958557) (lf 9060679766))) (node (node (node (lf 73735) (lf 1080947480969527320) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 1008906380142968886) (lf 3288670217) (lf 3288670217)) (lf 122060489179290) (lf 3424613)) (node (node (lf 10805715081) (lf 8486457122796149047324) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526761) (lf 8265123241897275113548) (lf 97318524526761) (lf 97318524526761)) (lf 61029942616103) (lf 1008892087766876188)) (node (node (lf 119307817394327) (lf 8855464068462118993960) (lf 119307817394327) (lf 119307817394327)) (node (lf 175926021586976) (lf 8855464099248444571744) (lf 175926021586976) (lf 175926021586976)) (lf 1080995317913796782) (lf 981886982677020730)) (node (node (lf 14966579351) (lf 8412634130898297126964) (lf 14966579351) (lf 14966579351)) (node (lf 123709085556881) (lf 8191327227616722354196) (lf 123709085556881) (lf 123709085556881)) (lf 3162383) (lf 126453166309478))) (node (node (node (lf 221195) (lf 7527028272577902870556) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 981886981401952314) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6510338135) (lf 3441009)) (node (node (lf 1220629) (lf 1035913684256079900) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 8265123246295321624660) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 57731273498665) (lf 918826692289069096)) (node (node (lf 102815008792731) (lf 7822239236948668891180) (lf 102815008792731) (lf 102815008792731)) (node (lf 13826056326) (lf 7969660047360073564168) (lf 13826056326) (lf 13826056326)) (lf 1085498367650955440) (lf 15436144742)) (node (node (lf 1008894837821505680) (lf 1035926877187522612) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734814781461) (lf 8191327230915257237530) (lf 46734814781461) (lf 46734814781461)) (lf 3195179) (lf 6715371531134182948888))) (node (node (node (lf 112710479093893) (lf 8264952078723155656732) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 128657088397396) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12986944728738600517712) (lf 3391869)) (node (node (lf 117108257235077) (lf 819747499211669544) (lf 117108257235077) (lf 117108257235077)) (node (lf 434201) (lf 8855491114249139077204) (lf 434201) (lf 434201)) (lf 131957033566376) (lf 981879286095626284)) (node (node (lf 18143888236557) (lf 1053936878858616876) (lf 18143888236557) (lf 18143888236557)) (node (lf 12249052440094493458444) (lf 8781442887394336833544) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 958565) (lf 1026937272601968724)) (node (node (lf 12148121769) (lf 8634103146174271488052) (lf 12148121769) (lf 12148121769)) (node (lf 103367511432038939215151174) (lf 8560081975002093977638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3506491) (lf 8855247886883911794712)))) (node (node (node (node (lf 729663413244969092) (lf 918817894920978456) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 100617059377319) (lf 12214796342) (lf 100617059377319) (lf 100617059377319)) (node (lf 51133398212635) (lf 8560262132181328658494) (lf 51133398212635) (lf 51133398212635)) (lf 3391835)) (node (node (lf 1695903) (lf 128653330300956) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 15504007331) (lf 83571944390680)) (node (node (lf 2214797335) (lf 8634031081983163662376) (lf 2214797335) (lf 2214797335)) (node (lf 516151) (lf 8486511200076538052698) (lf 516151) (lf 516151)) (lf 7584211047) (lf 1053941277911760948)) (node (node (lf 6375596059) (lf 12080300084) (lf 6375596059) (lf 6375596059)) (node (lf 16040714443) (lf 6125039689778361270292) (lf 16040714443) (lf 16040714443)) (lf 210014640652350) (lf 1053962168901124186))) (node (node (node (lf 1122439) (lf 8855419023669752184856) (lf 1122439) (lf 1122439)) (node (lf 11342766217) (lf 125356808634426) (lf 11342766217) (lf 11342766217)) (lf 6241869901) (lf 3359079)) (node (node (lf 14027071633) (lf 1053928081825906716) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 1008918474770874444) (lf 132503030833321) (lf 132503030833321)) (lf 128108608643239) (lf 1053928083772227612)) (node (node (lf 119307280490633) (lf 1053934679835361320) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 102263910498362)) (node (node (lf 2214830105) (lf 918833288083767348) (lf 2214830105) (lf 2214830105)) (node (lf 1080987069898670224) (lf 7969714098252183502870) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277079) (lf 131950456012912))) (node (node (node (lf 1269899) (lf 8412471988117571960860) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 1026922977675739194) (lf 129204227498147) (lf 129204227498147)) (lf 123710025195727) (lf 3391859)) (node (node (lf 46731190509573) (lf 94569274638376) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322647) (lf 8855419056655101018196) (lf 135802505322647) (lf 135802505322647)) (lf 66528037642341) (lf 1026913083346157608)) (node (node (lf 120409073885339) (lf 11543707692) (lf 120409073885339) (lf 120409073885339)) (node (lf 99740291179273090748661770) (lf 7969687068957837836296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974947) (lf 1106040)) (node (node (lf 1368227) (lf 8265123228703135580212) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632852) (lf 8191147090228696973344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375405) (lf 8264898033328603856920))) (node (node (node (lf 7526974222789667537028) (lf 8855247889082935050268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234445) (lf 15033172054) (lf 11611234445) (lf 11611234445)) (lf 15101321433) (lf 3506557)) (node (node (lf 117110136348821) (lf 837761897721184296) (lf 117110136348821) (lf 117110136348821)) (node (lf 991257) (lf 1035947767908483158) (lf 991257) (lf 991257)) (lf 1630363545429098538) (lf 819754097288069172)) (node (node (lf 10478164982626875817996) (lf 7822239241346715402292) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 112713566560397) (lf 7453151215494289850380) (lf 112713566560397) (lf 112713566560397)) (lf 991351) (lf 1080980467862077524)) (node (node (lf 15369412777) (lf 8855473082258443518004) (lf 15369412777) (lf 15369412777)) (node (lf 66526426882133) (lf 8781695105466144456742) (lf 66526426882133) (lf 66526426882133)) (lf 3522881) (lf 8264961083723387158552))))) (node (node (node (node (node (lf 286725) (lf 837753099346460696) (lf 286725) (lf 286725)) (node (lf 15369412741) (lf 102266795671606) (lf 15369412741) (lf 15369412741)) (node (lf 66526963769429) (lf 8191327239711350259754) (lf 66526963769429) (lf 66526963769429)) (lf 3490125)) (node (node (lf 1187975) (lf 8412535038512355262492) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 15101272225) (lf 3441023)) (node (node (lf 7822230220957683957892) (lf 123156577386536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814563866) (lf 123153356161110) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 131407411962027) (lf 918833285130780679)) (node (node (lf 86322065875085) (lf 8633895980591412068404) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713499443340) (lf 7453205258689818394636) (lf 112713499443340) (lf 112713499443340)) (lf 974903) (lf 125353386082390))) (node (node (node (lf 13221568645) (lf 8634031073187070640152) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 8634031089679745056822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12765561280206010400794) (lf 8191327257303536304202) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3375457)) (node (node (lf 3288473613) (lf 8412634117704157593628) (lf 3288473613) (lf 3288473613)) (node (lf 26941055115281) (lf 8043735291414593568844) (lf 26941055115281) (lf 26941055115281)) (lf 1603345245998456930) (lf 10470088732)) (node (node (lf 5972893717) (lf 1035920280117755944) (lf 5972893717) (lf 5972893717)) (node (lf 105015844192430) (lf 1026940569861783642) (lf 105015844192430) (lf 105015844192430)) (lf 132507192090831) (lf 98965375615028)) (node (node (lf 10805829783) (lf 128654940913716) (lf 10805829783) (lf 10805829783)) (node (lf 1712209) (lf 7674566191972782178324) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 123154631426144))) (node (node (node (lf 92919001325701) (lf 8855464059666025971736) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044931881915957384) (lf 8412670162993851039802) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6241820749) (lf 3506539)) (node (node (lf 10134659219) (lf 8412724189696705167388) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 981901273039814740) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8781695141208057757862) (lf 85771236081692)) (node (node (lf 972861642219094152) (lf 7822230229749414133804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125358554316997) (lf 1080990362460094566) (lf 125358554316997) (lf 125358554316997)) (lf 16175194345) (lf 1138774)) (node (node (lf 123705863954589) (lf 8486457135990288580660) (lf 123705863954589) (lf 123705863954589)) (node (lf 5839151123) (lf 8560262110191096102934) (lf 5839151123) (lf 5839151123)) (lf 3440925) (lf 85772107743256))) (node (node (node (lf 80999653353768227677749252) (lf 774704905868115996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 119860458373196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 123160269275294) (lf 3424633)) (node (node (lf 99516339626131) (lf 8043591156435308150824) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 1008922872817385556) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 128108608659625) (lf 92368305848360)) (node (node (lf 6862900449933387776138) (lf 8855392013067104190508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 981897982156300426) (lf 7453232278088559411208) (lf 981897982156300426) (lf 981897982156300426)) (lf 679987) (lf 1053954472319729740)) (node (node (lf 15235113123) (lf 981883682867068980) (lf 15235113123) (lf 15235113123)) (node (lf 119311307530389) (lf 8191237162221244547104) (lf 119311307530389) (lf 119311307530389)) (lf 3178801) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204357) (lf 119856968712216) (lf 1204357) (lf 1204357)) (node (lf 1026919682362589316) (lf 12214517814) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 123709622493337) (lf 8191210149419573297200) (lf 123709622493337) (lf 123709622493337)) (lf 3424597)) (node (node (lf 1302667) (lf 8486340029205837201436) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 6913040483) (lf 702645113813434392)) (node (node (lf 100615582834835) (lf 131952670539816) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752216218) (lf 125352379449430) (lf 12752216218) (lf 12752216218)) (lf 130857656139946) (lf 98965375336500)) (node (node (lf 87971467575436) (lf 8264979113515059462196) (lf 87971467575436) (lf 87971467575436)) (node (lf 7449731143) (lf 8191327223218675843084) (lf 7449731143) (lf 7449731143)) (lf 8121147481) (lf 128651921014870))) (node (node (node (lf 1220741) (lf 1008889885857857560) (lf 1220741) (lf 1220741)) (node (lf 2751782921) (lf 8412697182392592056374) (lf 2751782921) (lf 2751782921)) (node (lf 120410684874907) (lf 8781695136252470034526) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 10805715085) (lf 8043735265026314502172) (lf 10805715085) (lf 10805715085)) (node (lf 7583703081) (lf 8855392030659290234956) (lf 7583703081) (lf 7583703081)) (lf 15638241477) (lf 954848892238331932)) (node (node (lf 88520954929301) (lf 8634085125178692206632) (lf 88520954929301) (lf 88520954929301)) (node (lf 516145) (lf 1080983765390327898) (lf 516145) (lf 516145)) (lf 131407411994831) (lf 100064618807350)) (node (node (lf 12819095707) (lf 918833285802065972) (lf 12819095707) (lf 12819095707)) (node (lf 123709085573325) (lf 8781370836397368541204) (lf 123709085573325) (lf 123709085573325)) (lf 3178765) (lf 125353654681700))) (node (node (node (lf 756683911430455428) (lf 1053925883742339096) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90067113590792198824411146) (lf 954865383637680186) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1826911) (lf 3342703)) (node (node (lf 14161207443) (lf 8855464061865049227292) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1053958868151484500) (lf 3959857203) (lf 3959857203)) (lf 1908841) (lf 837761898996252712)) (node (node (lf 50031738724379) (lf 8486313016404165951532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839556) (lf 7969624018563054534664) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175145169) (lf 15033524320)) (node (node (lf 123705863905425) (lf 981883680853770292) (lf 123705863905425) (lf 123705863905425)) (node (lf 119860996235410) (lf 7010528444612839030810) (lf 119860996235410) (lf 119860996235410)) (lf 3211559) (lf 702645112806801432))) (node (node (node (lf 112710479126669) (lf 7822230220953321111580) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (lf 53332690018337) (lf 3187075)) (node (node (lf 99516339658901) (lf 8855247895680004816936) (lf 99516339658901) (lf 99516339658901)) (node (lf 450585) (lf 8634112170965712289876) (lf 450585) (lf 450585)) (lf 1080992019110461608) (lf 837764098019508268)) (node (node (lf 8043618172539877081226) (lf 1008900882584829996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1053962173398212746) (lf 7453277314084833198088) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1859795) (lf 1008922873824018516)) (node (node (lf 12148121763) (lf 8855446060660679245876) (lf 12148121763) (lf 12148121763)) (node (lf 118761551708308) (lf 8781695102167609573408) (lf 118761551708308) (lf 118761551708308)) (lf 3424565) (lf 98966247473176)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15034163352) (lf 8560289146082511536176) (lf 15034163352) (lf 15034163352)) (lf 3424599)) (node (node (lf 1433735) (lf 119857237147676) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (lf 15772459235) (lf 10201653272)) (node (node (lf 819742003734659206) (lf 8265096200508301541416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 128650914381910) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 1026919680147488820)) (node (node (lf 4228128799) (lf 837768494790950964) (lf 4228128799) (lf 4228128799)) (node (lf 16040730831) (lf 6272586620770541846548) (lf 16040730831) (lf 16040730831)) (lf 25502318684) (lf 9329115222))) (node (node (node (lf 188423) (lf 83570937479192) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 1026920778652483638) (lf 7046832169) (lf 7046832169)) (lf 120410617757850) (lf 3457381)) (node (node (lf 11879456905) (lf 8634031075386093895708) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 8412697194487219961932) (lf 132503030849709) (lf 132503030849709)) (lf 57731273252903) (lf 1026906486007955484)) (node (node (lf 119307280507017) (lf 1026913082071089192) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 1026943868396666976) (lf 4765294659) (lf 4765294659)) (lf 1080995317913600174) (lf 1026922978950807610)) (node (node (lf 14966841503) (lf 8486421107193269551156) (lf 14966841503) (lf 14966841503)) (node (lf 132505178579089) (lf 8781650059574266019860) (lf 132505178579089) (lf 132505178579089)) (lf 3211535) (lf 1080992562758418538))) (node (node (node (lf 352267) (lf 7822176177757792567324) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 8634085135074296856634) (lf 102816082665643) (lf 102816082665643)) (lf 6510338127) (lf 3457393)) (node (node (lf 29139004497941) (lf 1053928082765594652) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482900) (lf 8412697198885266473044) (lf 1482900) (lf 1482900)) (lf 66528037642343) (lf 954855489308098600)) (node (node (lf 120407194837147) (lf 7822257251347178405932) (lf 120407194837147) (lf 120407194837147)) (node (lf 15436669062) (lf 5903633718300100444168) (lf 15436669062) (lf 15436669062)) (lf 974965) (lf 15436177510)) (node (node (lf 1008894837821472912) (lf 1053941275965440052) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933972254741) (lf 8781695098869074690074) (lf 48933972254741) (lf 48933972254741)) (lf 3260715) (lf 92369177608216))) (node (node (node (lf 112711552835717) (lf 8412526031313100505116) (lf 112711552835717) (lf 112711552835717)) (node (lf 164929764409356) (lf 131955623329876) (lf 164929764409356) (lf 164929764409356)) (lf 12986944728738600517664) (lf 3416479)) (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (node (lf 991285) (lf 1053958869091172436) (lf 991285) (lf 991285)) (lf 1925227) (lf 1053936880133685292)) (node (node (lf 15944730714125) (lf 1080958476622889004) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249052438445024641036) (lf 8191327221019652587528) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 958549) (lf 1035944471856726100)) (node (node (lf 11611218053) (lf 8855464075059188760628) (lf 11611218053) (lf 11611218053)) (node (lf 103367511432038939215151126) (lf 8781442903887011250214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522875) (lf 810731503863889944)))) (node (node (node (node (lf 872488965) (lf 954846689658306584) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 8043699250522946633782) (lf 127005875314855) (lf 127005875314855)) (node (lf 52232909840411) (lf 8191291225207982391364) (lf 52232909840411) (lf 52232909840411)) (lf 3440987)) (node (node (lf 1695919) (lf 131951865233436) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 15436021862) (lf 16040583343) (lf 16040583343)) (lf 15772442787) (lf 83572212826136)) (node (node (lf 1677910025) (lf 8855392010868080934952) (lf 1677910025) (lf 1677910025)) (node (lf 516127) (lf 8634085152666482901082) (lf 516127) (lf 516127)) (lf 7449960551) (lf 1053941278180196404)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (node (lf 14966972615) (lf 6272613642368306118676) (lf 14966972615) (lf 14966972615)) (lf 210014640521278) (lf 1026943869403299936))) (node (node (node (lf 1237127) (lf 981868289704280088) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 126456320278586) (lf 15637749927) (lf 15637749927)) (lf 6241869853) (lf 3359083)) (node (node (lf 14027202705) (lf 8265123215508996046876) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 1026932873280389196) (lf 132503030833297) (lf 132503030833297)) (lf 131407277777063) (lf 1053928084040663068)) (node (node (lf 119307817394313) (lf 1080956277599633448) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 1035953266674679908) (lf 125908377247941) (lf 125908377247941)) (lf 1657386792662138960) (lf 13691347020)) (node (node (lf 53328528777241) (lf 954862082821095476) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728595) (lf 8191075027137100775446) (lf 1728595) (lf 1728595)) (lf 3293463) (lf 131950724448368))) (node (node (node (lf 1400971) (lf 8633832917002489233436) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 1035930176930496570) (lf 129205167038635) (lf 129205167038635)) (lf 123710025195679) (lf 3424627)) (node (node (lf 46732801187861) (lf 774711502937882664) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465886920854) (lf 981901275053113428) (lf 104465886920854) (lf 104465886920854)) (lf 62129454227497) (lf 1035920282600914984)) (node (node (lf 102815008776339) (lf 918828890037256236) (lf 102815008776339) (lf 102815008776339)) (node (lf 120410416455883) (lf 7969714090555602108424) (lf 120410416455883) (lf 120410416455883)) (lf 974931) (lf 1138808)) (node (node (lf 1400995) (lf 8412697181293080428596) (lf 1400995) (lf 1400995)) (node (lf 102762974708232082422267924) (lf 7969849211738563002400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3391789) (lf 8412471985918548705304))) (node (node (node (lf 7527046280383705464964) (lf 810733702887145500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 15301640278) (lf 11879686285) (lf 11879686285)) (lf 123710025179297) (lf 3539325)) (node (node (lf 117110136283269) (lf 112161460944936) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 119854821228630) (lf 1531963) (lf 1531963)) (lf 1630363545428901930) (lf 819754091852234763)) (node (node (lf 10478164980977407000588) (lf 819754093999734836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912724033677) (lf 8781316788803793485836) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495) (lf 1080980468130512980)) (node (node (lf 15369314437) (lf 1035926878395613236) (lf 15369314437) (lf 15369314437)) (node (lf 48934106603545) (lf 7010555475006696325162) (lf 48934106603545) (lf 48934106603545)) (lf 3547567) (lf 8412535036313332006936))))) (node (node (node (node (node (lf 286739) (lf 112160387203096) (lf 286739) (lf 286739)) (node (lf 810742502202294404) (lf 837769594302578742) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 53332287332377) (lf 8560262121186212380714) (lf 53332287332377) (lf 53332287332377)) (lf 3178833)) (node (node (lf 1302673) (lf 7822257242551085383708) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 15101206689) (lf 3473791)) (node (node (lf 1237015) (lf 125355600674856) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1035953265466703958) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131407411765419) (lf 954862086109429812)) (node (node (lf 88521223348365) (lf 819754096281436212) (lf 88521223348365) (lf 88521223348365)) (node (lf 114362968211596) (lf 8191075021639542636556) (lf 114362968211596) (lf 114362968211596)) (lf 7986798679) (lf 125353654517846))) (node (node (node (lf 10000375941) (lf 8855392002071987912728) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 954863184614424630) (lf 1384489) (lf 1384489)) (node (lf 12765570287405265141786) (lf 8781695125257353756746) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408225)) (node (node (lf 5435957261) (lf 8486421093999130017820) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 8265096220299510841420) (lf 62125695672361) (lf 62125695672361)) (lf 1603345245797105732) (lf 10470121500)) (node (node (lf 2214797321) (lf 92367030501416) (lf 2214797321) (lf 2214797321)) (node (lf 105015844192414) (lf 8634112174264247173210) (lf 105015844192414) (lf 105015844192414)) (lf 132507192090799) (lf 12214919222)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (node (lf 62128917192781) (lf 7969714097152671875092) (lf 62128917192781) (lf 62128917192781)) (lf 3482023) (lf 1035953267949748324))) (node (node (node (lf 92919001391241) (lf 1026904285978066968) (lf 92919001391241) (lf 92919001391241)) (node (lf 1400875) (lf 8486457139288823463994) (lf 1400875) (lf 1400875)) (lf 6241820701) (lf 3539307)) (node (node (lf 10403094675) (lf 8634085118581622439964) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026295952) (lf 1008922871206690900) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 9076843046387410583718) (lf 774711504212951080)) (node (node (lf 972865490711134344) (lf 810742496698466348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 116561924366468) (lf 1080992561483350122) (lf 116561924366468) (lf 116561924366468)) (lf 132507192074417) (lf 14630838362)) (node (node (lf 88521223381137) (lf 8634031088580233429044) (lf 88521223381137) (lf 88521223381137)) (node (lf 14698586323) (lf 6272613645666841002010) (lf 14698586323) (lf 14698586323)) (lf 3473693) (lf 7822122132363240767512))) (node (node (node (lf 81000834017446539126980612) (lf 6715425576528734748700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 131955086458956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610177917086) (lf 3449251)) (node (node (lf 117108525670547) (lf 8264952085320225423400) (lf 117108525670547) (lf 117108525670547)) (node (lf 450613) (lf 8486529211176512684116) (lf 450613) (lf 450613)) (lf 132506789404841) (lf 810742494416699399)) (node (node (lf 8043492070650799079562) (lf 954857687056285740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1053955576194228362) (lf 8560036922513145774088) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13651122103079349665842) (lf 112159246712908)) (node (node (lf 11611218083) (lf 8412724202890844700724) (lf 11611218083) (lf 11611218083)) (node (lf 117112149942421) (lf 8191327234213792120864) (lf 117112149942421) (lf 117112149942421)) (lf 3211569) (lf 774702704563159064)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (node (lf 1026919682631024772) (lf 119858981978166) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 15034163412) (lf 8560145030894435418160) (lf 15034163412) (lf 15034163412)) (lf 3473749)) (node (node (lf 1433739) (lf 837755300651417628) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 15033368672) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 756688309341978648)) (node (node (lf 100615985504407) (lf 11275272232) (lf 100615985504407) (lf 100615985504407)) (node (lf 104466155389082) (lf 1053968763756265558) (lf 104466155389082) (lf 104466155389082)) (lf 130857655943338) (lf 981883684142137396)) (node (node (lf 86321998758028) (lf 8412553066105004310580) (lf 86321998758028) (lf 86321998758028)) (node (lf 14027448523) (lf 8560262104693537964044) (lf 14027448523) (lf 14027448523)) (lf 8121032793) (lf 128652189450326))) (node (node (node (lf 13221666949) (lf 1026904284635775000) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 981884782378696758) (lf 7046766631) (lf 7046766631)) (lf 122060489244874) (lf 3375461)) (node (node (lf 11879456909) (lf 8265096193911231774748) (lf 11879456909) (lf 11879456909)) (node (lf 62125695639569) (lf 954875279242330188) (lf 62125695639569) (lf 62125695639569)) (lf 127558718603460) (lf 981870490002604060)) (node (node (lf 84122774184073) (lf 1008898683561574440) (lf 84122774184073) (lf 84122774184073)) (node (lf 516129) (lf 8486529217773582450784) (lf 516129) (lf 516129)) (lf 131407411994799) (lf 12483387450)) (node (node (lf 14966579355) (lf 8043699249423435006004) (lf 14966579355) (lf 14966579355)) (node (lf 132505178595533) (lf 7969930269934786052116) (lf 132505178595533) (lf 132505178595533)) (lf 3260685) (lf 1080990363466727526))) (node (node (node (lf 756688309476966532) (lf 1080947481506611224) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90068884478223274941366282) (lf 102262635151418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332690034775) (lf 3375473)) (node (node (lf 14161240211) (lf 1026906485001322524) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1080980466318360660) (lf 3959873587) (lf 3959873587)) (lf 62129454243941) (lf 11275395112)) (node (node (lf 85231410240267290920763402) (lf 8633886968994110799916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (lf 16175145137) (lf 15301927012)) (node (node (lf 725166411895472272) (lf 1008905279020646452) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1744981) (lf 8560081968405024210970) (lf 1744981) (lf 1744981)) (lf 3309863) (lf 6346436649659320827928))) (node (node (node (lf 112711552868493) (lf 810733700605444124) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (lf 53332689952801) (lf 3219847)) (node (node (lf 117108525703317) (lf 810740299956912168) (lf 117108525703317) (lf 117108525703317)) (node (lf 991287) (lf 8855473099850629562452) (lf 991287) (lf 991287)) (lf 128108541542568) (lf 11543863340)) (node (node (lf 1286173) (lf 1026915281094344748) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 7969786148149640167432) (lf 1679437) (lf 1679437)) (lf 16510632146) (lf 1008922874092453972)) (node (node (lf 15369347235) (lf 1008905280631341108) (lf 15369347235) (lf 15369347235)) (node (lf 117112082825364) (lf 6494019617145101828134) (lf 117112082825364) (lf 117112082825364)) (lf 3359035) (lf 8412526029114077249560)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 128655075131446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794139) (lf 8781695110963702595632) (lf 1794139) (lf 1794139)) (lf 3490135)) (node (node (lf 1695879) (lf 123155772080156) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 15301804132) (lf 16040452267) (lf 16040452267)) (lf 15369789603) (lf 10201686040)) (node (node (lf 1253401) (lf 8412670153098246389800) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 131949449314390) (lf 4228341815) (lf 4228341815)) (lf 62129856929895) (lf 1026919680415924276)) (node (node (lf 2080595991) (lf 112162266251316) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 7453178241490100633620) (lf 13893198023) (lf 13893198023)) (lf 7449862207) (lf 1008926172627337306))) (node (node (node (lf 319495) (lf 8265123213309972791320) (lf 319495) (lf 319495)) (node (lf 7046766601) (lf 1053942376416755766) (lf 7046766601) (lf 7046766601)) (lf 6510321755) (lf 3506533)) (node (node (lf 14026940553) (lf 8855392004271011168284) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 8486484170782192386124) (lf 132503030849705) (lf 132503030849705)) (lf 61029808136231) (lf 1026906486276390940)) (node (node (lf 88520954912905) (lf 8855473075661373751336) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1035951067651424352) (lf 5033746499) (lf 5033746499)) (lf 1080995317645164718) (lf 1035930178205564986)) (node (node (lf 8191210140627843104918) (lf 8633995059783214399540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1008921229322190992) (lf 7010456384819777716246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293455) (lf 128651921129578))) (node (node (node (lf 614411) (lf 8043537106642709839900) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1008908579166224442) (lf 129204361732267) (lf 129204361732267)) (lf 6510338079) (lf 3482023)) (node (node (lf 46731190542357) (lf 1080949680529866780) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 8486484175180238897236) (lf 1499191) (lf 1499191)) (lf 62129454243881) (lf 92368037134376)) (node (node (lf 102814874558611) (lf 8412553061706957799468) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663051) (lf 7969669054559328321544) (lf 1663051) (lf 1663051)) (lf 958563) (lf 15704612970)) (node (node (lf 1008894837687255184) (lf 1080962874132316212) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 51132995510293) (lf 7969741125347505913888) (lf 51132995510293) (lf 51132995510293)) (lf 3309867) (lf 7822176175558769311768))) (node (node (node (lf 112711552966797) (lf 8486313007608072929308) (lf 112711552966797) (lf 112711552966797)) (node (lf 164929965760524) (lf 14228062292) (lf 164929965760524) (lf 164929965760524)) (lf 12986944728738600452128) (lf 3441021)) (node (node (lf 99516339626117) (lf 7822257249148155150376) (lf 99516339626117) (lf 99516339626117)) (node (lf 335897) (lf 1080980466855444564) (lf 335897) (lf 335897)) (lf 61030076604459) (lf 94567329103916)) (node (node (lf 18143888187405) (lf 100067638165556) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724082885) (lf 8560262102494514708488) (lf 114912724082885) (lf 114912724082885)) (lf 958517) (lf 1053958870097805396)) (node (node (lf 15369347241) (lf 1026919679140855860) (lf 15369347241) (lf 15369347241)) (node (lf 1777753) (lf 8191327237512327004198) (lf 1777753) (lf 1777753)) (lf 3350935) (lf 100065759117336)))) (node (node (node (node (lf 9463472261) (lf 8043735262827291246616) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360931) (lf 918834387595395126) (lf 100617059360931) (lf 100617059360931)) (node (lf 12765570287955625001034) (lf 8191327254005001420868) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3490139)) (node (node (lf 7600842271574581133446) (lf 10469965852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053968771944571042) (lf 810733703893778460)) (node (node (lf 5972893719) (lf 954855488033030184) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 1008926171352268890) (lf 4228341815) (lf 4228341815)) (lf 7449960527) (lf 1080962875676033076)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (node (lf 16040714439) (lf 6493974571253223391252) (lf 16040714439) (lf 16040714439)) (lf 210014103650366) (lf 1053965467167572064))) (node (node (node (lf 1368199) (lf 8412724187497681911832) (lf 1368199) (lf 1368199)) (node (lf 11879653513) (lf 12483231802) (lf 11879653513) (lf 11879653513)) (lf 6510321749) (lf 3391851)) (node (node (lf 7674638256168252833928) (lf 8412697168098940895260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 1035940072535146572) (lf 132503030800529) (lf 132503030800529)) (lf 135805324288167) (lf 1080949681536499740)) (node (node (lf 720660063086346376) (lf 6715425585324827770924) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289221) (lf 1053967665184194660) (lf 117111747289221) (lf 117111747289221)) (lf 1657386792662138928) (lf 14228185172)) (node (node (lf 6509830173) (lf 8043735278220454035508) (lf 6509830173) (lf 6509830173)) (node (lf 5839167571) (lf 8560009908611962896406) (lf 5839167571) (lf 5839167571)) (lf 3277083) (lf 6198808653873847435288))) (node (node (node (lf 1663115) (lf 8855193845887406506012) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1053944575440011322) (lf 102816082649251) (lf 102816082649251)) (lf 123160269373646) (lf 3539315)) (node (node (lf 86321931657363) (lf 6715425583125804515368) (lf 86321931657363) (lf 86321931657363)) (node (lf 135252682399910) (lf 8412724220483030745172) (lf 135252682399910) (lf 135252682399910)) (lf 66527500738601) (lf 1053934681110429736)) (node (node (lf 120407194820755) (lf 954857684774584364) (lf 120407194820755) (lf 120407194820755)) (node (lf 129206509478091) (lf 8560009900915381501960) (lf 129206509478091) (lf 129206509478091)) (lf 974899) (lf 954875280517398604)) (node (node (lf 1859747) (lf 8486484157588052852788) (lf 1859747) (lf 1859747)) (node (lf 102762974726246480931749908) (lf 8191210140623480274976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3440941) (lf 8855193843688383250456))) (node (node (node (lf 7527046286980775231620) (lf 100066027552796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470540) (lf 15704342614) (lf 96768634470540) (lf 96768634470540)) (lf 15101321425) (lf 3359103)) (node (node (lf 6641530511650192507012) (lf 116559507521576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 1026943867054456918) (lf 34638576050203) (lf 34638576050203)) (lf 1630361895557480490) (lf 837768496066019380)) (node (node (lf 10478164982626875768844) (lf 8043600170231632674868) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 114362968260804) (lf 6272586616372495335436) (lf 114362968260804) (lf 114362968260804)) (lf 8121147479) (lf 116557293224020)) (node (node (lf 12148121733) (lf 8855491096656953032756) (lf 12148121733) (lf 12148121733)) (node (lf 66526963769431) (lf 8560081977201117233194) (lf 66526963769431) (lf 66526963769431)) (lf 3260743) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (node (lf 1026919682631073954) (lf 112162400469046) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 66526426865689) (lf 8781695107665167712298) (lf 66526426865689) (lf 66526426865689)) (lf 3375445)) (node (node (lf 1433745) (lf 8043618171436002656284) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 14630715482) (lf 7449468971) (lf 7449468971)) (lf 1013431976446263456) (lf 3506559)) (node (node (lf 84022336846697872777953286) (lf 126455112319016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 1053967664244621398) (lf 105015911211163) (lf 105015911211163)) (lf 129207851638955) (lf 954862086377865268)) (node (node (lf 720662262378037388) (lf 102266661453876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7449747535) (lf 6494019602851450667020) (lf 7449747535) (lf 7449747535)) (lf 16577781943) (lf 126452897726550))) (node (node (node (lf 1155205) (lf 954846691940007960) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 1026920777310191670) (lf 3288670247) (lf 3288670247)) (node (lf 122610245066907) (lf 8560289168072744091736) (lf 122610245066907) (lf 122610245066907)) (lf 3440993)) (node (node (lf 3288473609) (lf 8855355975473992138780) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 8412670172889455689804) (lf 7583703085) (lf 7583703085)) (lf 1603345245998456900) (lf 918820095219302428)) (node (node (lf 5972959257) (lf 981877085797302312) (lf 5972959257) (lf 5972959257)) (node (lf 105015844126878) (lf 1035947769116541018) (lf 105015844126878) (lf 105015844126878)) (lf 132507192058063) (lf 12214951990)) (node (node (lf 14966595743) (lf 12080578612) (lf 14966595743) (lf 14966595743)) (node (lf 53331750395921) (lf 8191075026037589147668) (lf 53331750395921) (lf 53331750395921)) (lf 3178761) (lf 1053967666459263076))) (node (node (node (lf 6198790635083801870468) (lf 8634112137980363456536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026571307) (lf 8634031091878768312378) (lf 58827026571307) (lf 58827026571307)) (lf 6241755165) (lf 3285391)) (node (node (lf 14161191059) (lf 1008892086491807772) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 1026937269984608340) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 9076870068535266164902) (lf 810740300963545128)) (node (node (lf 972865490711117960) (lf 8264952087519248678956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125358017388676) (lf 720652914045222924) (lf 125358017388676) (lf 125358017388676)) (lf 16175194321) (lf 14630871130)) (node (node (lf 123705863938201) (lf 8855392017465150701620) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295916691) (lf 7453205266386399789082) (lf 14295916691) (lf 14295916691)) (lf 3490077) (lf 8043483061248158040088))) (node (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 13691191372) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1843297) (lf 3473785)) (node (node (lf 117110136283283) (lf 8412526037910170271784) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623157) (lf 8855464092651374805076) (lf 8120623157) (lf 8120623157)) (lf 132506789388457) (lf 810742499986800684)) (node (node (lf 8043618172539944263818) (lf 94566053756972) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8634058124478226456714) (lf 8781397851398063046664) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2023651) (lf 116557292945492)) (node (node (lf 12148088995) (lf 8486511179185817124916) (lf 12148088995) (lf 12148088995)) (node (lf 119311307415701) (lf 8560262115688654241824) (lf 119311307415701) (lf 119311307415701)) (lf 3375413) (lf 774702706844860440)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (node (lf 1026919682631073924) (lf 123157516910646) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 123159866671256) (lf 8191327243009885143088) (lf 123159866671256) (lf 123159866671256)) (lf 3490133)) (node (node (lf 1695883) (lf 112160655638556) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 810731504870522904)) (node (node (lf 100615985488019) (lf 7822338313941447966760) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550750362) (lf 126451891093590) (lf 12550750362) (lf 12550750362)) (lf 129207784521898) (lf 1008905281637974068)) (node (node (lf 87971467526284) (lf 8486340042399976734772) (lf 87971467526284) (lf 87971467526284)) (node (lf 14027448519) (lf 8781695091172493295628) (lf 14027448519) (lf 14027448519)) (lf 13872496543863466164312) (lf 131950455947350))) (node (node (node (lf 1613957) (lf 1035911484024733720) (lf 1613957) (lf 1613957)) (node (lf 57727112241161) (lf 8412724203990356328502) (lf 57727112241161) (lf 57727112241161)) (lf 122060489244826) (lf 3391845)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 112158239801420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 61029942616135) (lf 1008892087498440732)) (node (node (lf 119307280507029) (lf 8486529186987256873000) (lf 119307280507029) (lf 119307280507029)) (node (lf 401441) (lf 8634103170363527299168) (lf 401441) (lf 401441)) (lf 1080995317913796814) (lf 918836587893719098)) (node (node (lf 12819095703) (lf 8265060178308352278580) (lf 12819095703) (lf 12819095703)) (node (lf 132506252353741) (lf 8191291198819703324692) (lf 132506252353741) (lf 132506252353741)) (lf 3293453) (lf 1080990363735162982))) (node (node (node (lf 106507) (lf 6641584557038233780252) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 8412697184591615311930) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 6510338139) (lf 3408241)) (node (node (lf 945840594210685075) (lf 8634112140179386712092) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1482805) (lf 116556286312532) (lf 1482805) (lf 1482805)) (lf 66527500755045) (lf 11275427880)) (node (node (lf 87421711769747) (lf 810742498980167724) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736546106338197510) (lf 5903624711100845686792) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16174948529) (lf 15301959780)) (node (node (lf 1008894837821505688) (lf 1026919677798563892) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 51132995625029) (lf 8191210137324945391642) (lf 51132995625029) (lf 51132995625029)) (lf 3326247) (lf 6641584554839210524696))) (node (node (node (lf 95118293049477) (lf 8043591149838238384156) (lf 95118293049477) (lf 95118293049477)) (node (lf 164929965760554) (lf 125358553464916) (lf 164929965760554) (lf 164929965760554)) (lf 53332287299617) (lf 3375485)) (node (node (lf 99516071190661) (lf 100066832859176) (lf 99516071190661) (lf 99516071190661)) (node (lf 434217) (lf 1035944470581657684) (lf 434217) (lf 434217)) (lf 131957033582760) (lf 954857688331354156)) (node (node (lf 18143888236565) (lf 1035922480349102124) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388872717) (lf 8560081958509419560968) (lf 44535388872717) (lf 44535388872717)) (lf 991349) (lf 1026937272333533268)) (node (node (lf 15369412771) (lf 8486529193584326639668) (lf 15369412771) (lf 15369412771)) (node (lf 118761551593620) (lf 7453277330577507614758) (lf 118761551593620) (lf 118761551593620)) (lf 3391803) (lf 8633886957998994522136)))) (node (node (node (node (lf 1335443) (lf 10201530392) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (node (lf 52233044189259) (lf 8191327250706466537534) (lf 52233044189259) (lf 52233044189259)) (lf 3359067)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 128658296356966) (lf 12819226791) (lf 12819226791)) (lf 15772475619) (lf 954846692946640920)) (node (node (lf 1677910037) (lf 8486457129393218813992) (lf 1677910037) (lf 1677910037)) (node (lf 516155) (lf 8412724223781565628506) (lf 516155) (lf 516155)) (lf 7584211051) (lf 1035926879670681652)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 8781343814799604269076) (lf 14966972619) (lf 14966972619)) (lf 210014640652382) (lf 1035947770391609434))) (node (node (node (lf 581639) (lf 8634058094784834912280) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1080963974181027894) (lf 11879653543) (lf 11879653543)) (lf 6241869909) (lf 3539301)) (node (node (lf 11879587985) (lf 954848890963263516) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 981896877006602316) (lf 97318390276241) (lf 97318390276241)) (lf 108203214782563847118798886) (lf 1035913685531148316)) (node (node (lf 119307817394325) (lf 1035920281325846568) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 1053965466160939104) (lf 1613893) (lf 1613893)) (lf 1076488969238724782) (lf 1053944576715079738)) (node (node (lf 1318945) (lf 8855355988668131672116) (lf 1318945) (lf 1318945)) (node (lf 1080978823360118928) (lf 8191048005539336503318) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162391) (lf 128652189565034))) (node (node (node (lf 1155211) (lf 8264898035527627112476) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 8634103149472806371386) (lf 102815948431523) (lf 102815948431523)) (lf 6376087639) (lf 3359091)) (node (node (lf 46732801155093) (lf 6641602578033813061672) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322663) (lf 8634058127770183745620) (lf 135802505322663) (lf 135802505322663)) (lf 66527500754985) (lf 92368305569832)) (node (node (lf 120407060603027) (lf 837764096744439852) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979623499) (lf 8559964864919107715080) (lf 58829979623499) (lf 58829979623499)) (lf 958515) (lf 16107266160)) (node (node (lf 2886000675) (lf 98964100268084) (lf 2886000675) (lf 2886000675)) (node (lf 102762974726248130400632900) (lf 7969786161343779700768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326251) (lf 756688306053644312))) (node (node (node (lf 6346382602072256233604) (lf 8633886960198017777692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686315) (lf 14630469718) (lf 11879686315) (lf 11879686315)) (lf 12986944727638820388896) (lf 3473789)) (node (node (lf 117108525670533) (lf 8633913988392851816488) (lf 117108525670533) (lf 117108525670533)) (node (lf 991273) (lf 1026940568519524438) (lf 991273) (lf 991273)) (lf 1630363545429098570) (lf 819754091852234759)) (node (node (lf 10478164982626875818004) (lf 7527091336166825705524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (lf 2023543) (lf 1053958870366240852)) (node (node (lf 12148088965) (lf 8634112153373526245428) (lf 12148088965) (lf 12148088965)) (node (lf 53332287348821) (lf 8560262118987189125158) (lf 53332287348821) (lf 53332287348821)) (lf 3440961) (lf 7822239225953552613400)))) (node (node (node (node (lf 10000343173) (lf 8412670144302153367576) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8265096208204882935862) (lf 127005875298467) (lf 127005875298467)) (node (lf 12765570287955625000986) (lf 8560262135479863541828) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195229)) (node (node (lf 1187857) (lf 7822338307344378200092) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 15704457322) (lf 1450033) (lf 1450033)) (lf 1876069) (lf 810733704162213916)) (node (node (lf 2214797333) (lf 1008898681950879784) (lf 2214797333) (lf 2214797333)) (node (lf 105015911309487) (lf 8486529214475047567450) (lf 105015911309487) (lf 105015911309487)) (lf 110620845065368920025317422) (lf 1080962875944468532)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (node (lf 16040845519) (lf 7010483405318030360596) (lf 16040845519) (lf 16040845519)) (lf 1974497) (lf 1080987064931844192))) (node (node (node (lf 1630343) (lf 1008889887468552216) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 954865381355978810) (lf 15637815465) (lf 15637815465)) (lf 6510321741) (lf 3441003)) (node (node (lf 1543675923) (lf 8855419025868775440412) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 1053954471044661324) (lf 797232803100295312) (lf 797232803100295312)) (lf 9076870068535266394310) (lf 1080949681804935196)) (node (node (lf 7969714099905612644488) (lf 98967589650476) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907840311429) (lf 1080989262948466788) (lf 125907840311429) (lf 125907840311429)) (lf 1657386792661942320) (lf 14228217940)) (node (node (lf 6509830169) (lf 8265096207105371308084) (lf 6509830169) (lf 6509830169)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 3293467) (lf 6641530511643681980440))) (node (node (node (lf 1155085) (lf 756690507358601244) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1080966173204283450) (lf 129205167055019) (lf 129205167055019)) (lf 123160269373598) (lf 3375481)) (node (node (lf 99516071190675) (lf 98967321215016) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252682399894) (lf 8486511196778003169364) (lf 135252682399894) (lf 135252682399894)) (lf 66528037642281) (lf 1080956278874701864)) (node (node (lf 120409073901723) (lf 8043735273822407524396) (lf 120409073901723) (lf 120409073901723)) (node (lf 129207314784459) (lf 6272640657369000624136) (lf 129207314784459) (lf 129207314784459)) (lf 811091) (lf 981896878281670732)) (node (node (lf 11476983971) (lf 8634058110177997701172) (lf 11476983971) (lf 11476983971)) (node (lf 102762974726248130400518164) (lf 7674728328156437577760) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3457325) (lf 756688308335345688))) (node (node (node (lf 81605370723245044590002182) (lf 7822239228152575868956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 16107044950) (lf 1433647) (lf 1433647)) (lf 123710025113761) (lf 3383707)) (node (node (lf 7822122132367603810436) (lf 11274993704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814629418) (lf 1035951066443415638) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13355938164155175485482) (lf 12080701492)) (node (node (lf 88521223397525) (lf 8264961099116549947444) (lf 88521223397525) (lf 88521223397525)) (node (lf 936861435992506508) (lf 7453178237092054122508) (lf 936861435992506508) (lf 936861435992506508)) (lf 974951) (lf 116557561659476)) (node (node (lf 15369412781) (lf 1053941276905127988) (lf 15369412781) (lf 15369412781)) (node (lf 53332287348761) (lf 7453340383171314171946) (lf 53332287348761) (lf 53332287348761)) (lf 3293515) (lf 819738703118647320))))))
set_option maxRecDepth 524288 in
private def p24552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124c256447f88fe074233bc1b30ced312e29a8533186f125c2874ba18a4602725c1c02f068919fe010804a8cf70e7c336467985b215b233bc29b18d519ce1c884628ce30b2c17f43a98ba219ba03fc07f075115962f985648cdb0a6c29a466b81c6079c00c46658a1e124c24d820c8cb731c410642af85020abc126465585360c9a325c01705a60832324c0a900950306057837b00f500c60188c6d0181129614d8328841f02e41da406580420122027c04f00c900d601a820e86b3007c024428581de317a125c053049501061428cba806300c4020414d8ae21292028c05102990936029824c869f00dc1a74063809e018a10ac05506b1041e01a8214806700cc08342d18aea0b421edc57307b50f7e2b983de87bb15cc1ee43d98ae60f621ebc57307ad129e2b884a6894315c425044a38ae2128a318c6650cb5184e33286128c57199431845fb8ce619c22edc6730bb5170633985c080ff19ac03f45f98bf617e22f9c5fb0be517862fd85e08b9317ec2e446298c5618a230ec62b0c39183e315860e8c0718ac30145c78c56171a320c6550c81180632a86008c671954319461f8cfe187a31dc67f0c7518e633f86388beb17d432546218c421922224c66d0891164e33d85928ceb19e42c946718ce2164a337c66f0b25197633b85928caf19d42c945658cba159230fc6570ac9112630f8448842700d410940c1818200cc65c4b7980b6323232cc05b191d191e0178c608bbf00fc62b45d5817231921b1c05d06c501f602b807c80f7015c03d4221807a08821b2c05d06c90da602e8368844700f4111426980b609a2131c05b04c5099602d82648ba7016c625426780b6099a089c03b022501e602b807880ef015c03b4111807604422dcc059186d059602c816482c701640b1416980b205a21a9c03f06a50d4601f83508b6f007405480488b53071c2d045a78caa177a128c4930a1d093e127817102de2de2127cb8302e62e82053c197014e00c417e80530506337c2db85b90cd6191c2d382510ba60a8412742518062014c2d486210baa19641284b6b844e08ac5b5404b8072012a675c0c5003102ce01080b299d3042c0674ce783b2082265ac2950a6d16ae1cd84c880cb16ac032465980060102109c2850425181602d828901390d9e02e83668b630aec04e436b80ba0daa1d4c605075101fe2d8807e841f083c10a45bb8ce619642b245a9806216a42dd8cb499cb18842ea4cb780b632da2d5c5ab00fd338e013827919c3076c10245b38b6601fa66fc0c1020d092e17e824a99bb10d41e0844d083d32ce01e8cb299b70a341934cd980a6092a2f7c6730bdd16be2ea86210b5d335e056827b057d330e02b80ad04f6330a66ac5930cc219cc3384047810a02440234cb3851632ca669c6810c3319cc30c4cd18a261302331c6650cc516d62da807e8c2b185431586868c1319cc3044ccf85e62972666c1af05c1332e2c084510b3532fe166831d0601061605581848bdb25a422b89668bcb02a465f45d18cfe17b2157c5d10bca0aba2f1c5e3055d31362b28593189a195a664c67d0b35331e2b78c9d0cfb164c626867c998b30e43164cc3804e01da65dc053006a075c65d824d0b96330633685d08b5716c433585aa997f015c00e8076997b0e5c2324cbb83ae085265ac0410002041a2f2c66d0bc9011e00f8046830b015c0c28cb48b7b191c2de4cb9832a041a024c039009132de0ed826882cf01640b34c6d8b6e19ac2d3463d80ba31b22e6c6810b4719cc31e420f8b9a01fc2d185b4840f081c006820e82d701640b5421383ae084a0b5c0c902d5178e03f85e30cd616c265ac02500ed32ce0ec8220809b00e40264cb1807a0a5c0ec8222995f1a14329c53d0b4b16943294cad8af2166461dcc3b0b1d008e0118c5a99570e8c1be4ca980b205aa192c39b08c90c8e1928097064507860f0856c837711040dd8472994f052c0bb4c9d8af2166a2f4c6730bd111d62c98475193a19c2652cc710031328e01382089943160c2cd4c9f81d60b4a64ec6730c49326e07683ea993303cc169465b8cb6159264bc5c30c1719943054c958c0e185e33f8616992702dc15f46118cfe18422f5c6650bd5127600b849c992301ac0e4818a991f0a4c1314c8d85220992645c33b06f932261af837c990f165c29d8c858cfa19fc3264c838cc619943134c8180160d1263fc1db061d31f6185830f00b6076c149826498f701741ca836a98f3030c07e45fd8bfa191c2dc4c77811e025400c4c758ae2129c639c5930c62199433a4c7183ba15b2637c03f072a0d42636c39706d531ae1cf809c98d3031c1e54c67818603fa0eac083012207420e7c1d5010a073a632c47f07220ee2631c09703a102ce01c80b3047a012a630c0390482012a62fc0df03d6006262ec28f0a69316602e839506c5117e02e8c5888bb117c04c845c98b700e405a804a98b30dd41c6836298af0e3c1a84c55840607bc00c4c5388720d5c628c41d189f164c30b8c4d8cfe19ba625c1df04c53126330862f8ce618ba623c26f188b164c2ef86550ced310e2b4821b05c1310621c8357084530fe21a841e987b031c06681889877197c61cc67f0cf930de0668164986b0f1c00c48eb83ea07fc4754c33854e150218ac2cd062a0bfa618c435089a0f0420e4c2f94160ff45074c2d854e09ba2c7c56f0b1d) (q (ReplayFast.packedGroup 6 0x2a5a6f3c587092212fa26ac4d509a6137c48344d5921a135454d4de585e60be43f54de3933e29bc06d88969bc3036c6a94ddf952a137c48248fb867223ea6decaef06722af26cec4cd09b22a6a6bcca951af22a3a6b6c4a719cb36fc29e4c8f8152323a660c1db0411329e1e2842e987706b46a64ba98876329a5ccc56d1723126400c4b798af230ec2cb4b5383be2de2298c39708521182297c52f013614c225bc48b1ab6146425b4b4f805201da3dfc3fb07fe100457146c7830201e2345c437077e0f5a310c6090c4a11da2ffcd6d08ed17d604a808306f60ed42cf83b68baf12b42b583ec8b9f056418545bf886e3672263c48b0941130e2638567098516f62bc85968b6b0d7c28445b380ea0e122d7c317193916b60488083022a074c08f451f8c121894283c43d08e508be00780070202357c007800702021a2c06981bd045d141639e80db0d45047e01d8039023d12d621a8cc8855b0ef41eb42a986260b8a152c095054702442314121823a2d4a08fc0d70242047c08c8b4c824300ec06b803916a6045c5a740d7824a048408d8b9081a7034c06b422f807a00e45d48b99045e2d3a126c03d049700ec1704215842a0bd417886c6842b1a3c177868c820f00fc01e84910989018e2828507097d0156185826880a3017402d851309ea36f439b8735092e1442020c7cb05e61efa002c089010e14da001c2150a3e18842ff400185fa09b400180510002001402040038b7e16f467285ad0496000c0314041850216ba01bc12b022100d601b84b500aa13d40eb824d006a041c02085cf055217d428f424d854609342eb8cc10bea16cc156851e85470a9415185b50a3d37760c5818f018a32a2280c3990a020d926edc3550861376612283550a21375e32e864109ed1a7608882e281af1a2c34b80db0d1d034e069869d01ae1aa2069c0d501a61c126eac03d0446005404e47fd8ffa133c3fd4dc380c2370a6e9c57b0b1d374624684a09b9f06946b543d18abe0f440a64d53887a354a6e6c35f0705372e1ae83809b930e1424083e89b8f10d4227841c9b8b01d413e4dc382fa325c1ee4dc1881634ba61bc05d00b630da6dfc62b0ca12fce27a8bf29b7b017402d851b0a1a1cda6ddc61107e536e602e8059086136de22b84510f2936d614f82749b67112c2184db19ada11ca6d7cc390b31368e02e805b04a2015c0048da29b5b183c1eb4dab8896331a6d4c34707d9369e2fd86611b4b15e42c74da386920e0a6d0c44708761d7a6cfc0d1031916d631085b48db7367c36c84cf0db5367e26b84dd0f492e6e2c985c902f52e4e02e8057075e0e025c0c48d09452dde02d8b9316ee05c40b98b9a96ef2e4c02b805b16ee05bc5c04d9d877e0f626cdc05d00b236661e284328ca7194c32e4bc58cba18cc2504b9380ae016c02c8b7d178a05d45c94d978cfa16621d4c14b07520c026cac3b90701364e227841e9b23015c02c818a9b1f015c02c818c9a03340432b4d8d9a620f5a66ac56f19a9362e14881df04450a2e14581d9046e088a6c4c02900f5361e28d85fb0d0235f26c2c2491b0719bc2e882fe9b0315b40f1830e889b30c41fe844d183b1864312847297c7076411d822288f711ec2314be197c211a42378be297c330742368be09aff06ac18381629afb15fc2cc4bf1851209dc5b7c1db04c52d965b28b6f04562fc25b2c233044e08c45b24d7b89b22a626bcc4d3099e2a4a6bbc48d029935d601783489ae735ac04e8059061d35c629e85a50ccd35be669841e8b5f09b42d74cd9805604022d7c0630b5e33626b6c6290ce935ae02d8293013935a601780189acf161c2b64d6580da09f21a7c38b095e0d3a089c1a90192044a6b1c4f91ac30c4c163c24506110b0616380870581357e03a818e9abb30e42cb4d5b8916128a6acc3bd07ee0f6231cc5190b3112de25b86390c59354e1de8d529aaf11cc6aac6290d0d354e1fb8ccb07b2182c3414d51863232826a7c4dd0b1d353606281629a97145c2cc4d498b8218926a3c6411a25351614983289a8711641b24d41878a0fa269fc4cb1a7b1284315863e9a7734c41ef4d398b4a150269bc6450bc230b269ac0af00f534ce0148379068934c630786749a5f0f141f54d2d8c1218bc250855f07ad34ae22b84249a530f141f64cf380ea33ca693c56f0bf5349603a81590319348e28985969a4319bc31d84fa9a3f197432084fc9a3b15ac5c1cb830959346e31d85d89a33056468bc35f0865345612d830e9a27145c27d4d1189261422687c317060534361af842c9a17171c33a4d09803212542564d0782b210ba682c44f0841340e30d8d018c160f6267fc293064d33f607b83ec99f7125400c4cf98c7619ba67bc3a308e133d620183d907ae034419b8cf3831e0e140db83a308ed16c61e2842c85670acc2d8419d886e0672678c1c903860272677c4d90b1d33b612d850a99bf19bc16585d10609335666a858e9977096c1844bcf85960c125dfc1db04c92ede331863e976b06f40bc419f891a13f20cec3bf0845066e0058204832f065c0ca8bbe832f065c5da819d179d065e0cd8197033e2eda23fc0b908fd2efe0cc8197177d32e624b8508991f007403c45b9835203240b14427884e16e2646c16302ce03342164c6d89360062635c28d058531960d2832698c300ec0d7809c98bf0a3c2a482c298af) (ReplayFast.packedGroup 6 0x370c630857506260d5438e80191ae60804190879d17c2383c14882f3144723346f08b0a8f3b1e2c57982ed14451e2e17382f30eeb234c6f08b128e3b00f404886b985c20ca227dc79d0eea1ae46f0878a82e710bc12b83c9048a05cc6a3805d06aa1c7400c82010f5a34ac33785fb0c76198427d8cef93fa274c4f8857907f233ba27dcbe109f6337e28b89f29793332c4e94b858c821a3e3428598823f040c00c8039023e1a3a0b9c42f0616095c12983c906b6091402e859f1b8605cc6a3805d1b860d6c1aa8be1060a001c04e832104021ca64fa872185da2602182c05d020600640ea876e82e70c4c38c89e910ee27144e980191b9e06f46a9845100e62f240b98b84817309141aa81490172167c39083050aea1ca45d7814919bd386e1798af499bf0914179857519be297a394c2f30aea091439448eb8aea0bcc39443059a8e0d54122830513462ebc50082f711d51c8670d825702c20d6c2cf805d06aa38743904e1f97c22ebc1798b3e9c3b15d412287b50f732ebc17987b88f6b0bcc3da4e1b8b3e095c0b0835b048a01741aa871d0e432ecc00c83b100da1faa38ec7190e421c742b78bae9b87020c0368b31003118c6318863e9a8f15bc2b989c8931714646be43058f5a0b8e2b98dc2817305241ad805d04f202e417185b91c16077c5d2898b06092fa61798ae293170bcc17282db14611ace2ba8bae860b0d54122898b137e27a42b985931a3e17cc2b0830485c7017417186b30e1e11a617987a085c7095c0b0835b048a01741aa84690aea0b8c5d98019166211b43cd4b3187661fae01783848f3707cc177892a88db2f8432e8d47166111a6122835518350b9e1798b3685c71e74387846d0f350a461798b32817309e405c85b91c1638347048be905220e240fa867f081a04fc09180d7100d0a465f480b91c1a382402e835b1c162e940ef84690fd60ee42dc8375074605242a58389095a381c0fa85670cfe0b8c20680d7027e0a4417347eb97d202e47068e091c1616e41c48e0703ea19fc20680d702861faa5f4c0b908d20e8c0a4824506aa2fa43d68e198aea380470bcbe11c230bcc5744e0185e62bca5f4c3550ae6381c5f48e1105222e6a5f4c57313462f844c68873037a0c5c23b8303173b1744311422f8b2619742f986411c0102e6234835b00ba02e435980071c12020c01d80390772152c1c481f5081a04fc2d6822e8edf00ec01c85ad0d1f04f434746b384ae058410080188d1b2edc6e9422f845e1a3205cc46906b6091402e835501721dbc5d983b3132e15d453880bb97c219746a38ae68173095c183816108d20d6c02e835517d21acc1dc8083017602e400c802b173938465f0829117bd378e2b9840317c22a525f8c403153d2e762b9824508de2e745f08de2973b2e7444c479188060fdc3c846b38ae60e8c0a4835b048a01741aa83b31766381c14886b297d311a41ad824500ba0d545f48bb3076616825f4c5731c212646177891488d311a41c289910b422fa45f88cb7895615425f4c295196d2e9e06b87ea974719842c749919c1a0d22394ccdf14b914162c9865d0be6190416d8e01132111a61c2805d02c20c1c12b84690a0a0cfc00c803b007a1c1416d82e50e51141612283551c2e15545f4446984ae05841c28337029201745d1833f1c12006404183890dfe1a8c2828468974735d41c244699c2a06f45d3846917451ace3598be10d71385e12283550f5a15d468f8a708edf1c143ba876f08db15d45f040d3807600e409f80d308d9385606d8e13192e0f7a709c1bd02ed378e5498de3112e145c0de8baa9c231c4c5f087189c1f28841768ae897d329c45f08a6e973f06f45f4429181b60a42432c2ed10c90a460de84771a9205da0efc1df052209a25cec0db037a2e741958b9e9c1b00340058269012e058a705c087010a09a400b81629c1303140814e0788060fdc5404e0585da260a40dc2db0b11048e091882707fa206a701c13d081d35fe20280d685cf1f0417387ca983727943c789e89767094c0af809c8d5f1c3c357866b0ed52eb617988b6974b0a4c6bf81ab001e02723d6c9c1138a1e3e2b88be088db2e945d6846d17611af635e87ad0f1e036c28d845117651fa63f982ed0fd127e628d89f89323264465f898297c3123468f4bdf85e623325cdc2f311a519ae2b980db173511be14a853288d70fd4235846908de2f841e98ba688d719ac60d846b17bd370e33785d10c76370c700c4fd0ac21234182898c9b87343c4c846f98e420bb437c4d7b8806269a695ca0113fe2ebe67c8d128cd70f4c5d7846b17450e260d081d0850711146e140038712000a01ac2810069000614180008c9707dc33544b78186192a1acc4cd096d02d605a835888f7133c6bd41a7834e11ea682c3c11a5514c621a8d04834706b42984037834600da6fac4cd1ab5356621e8d5888ff069c23f4649803a1922213c1ad084d174e14885d280f301e40148df49be737cc6fe807a9bff009c1064dfd801a37ee132809b06c937e60ac84309bef05641874df5804a34a41b44df381120d926f8c39f052a02720bcc5930b9205e26f7c159194d37b630b84229bd716042cb4cb3802e002c1054b51846e32ca5a6c02b0205045e19c8d7681af035c5aa811716a11f1640e843b0f89048e06b811d02462d326f4c0bb016e121a54bc5190a2e))) (q (ReplayFast.packedGroup 6 0x77c1e2842f1c5e08bc0a4824506aa13ec47541df80ba0d6c1e2842f1c5e382c5d281de8a0b18fc3158dd083bf38342dc81df0292091402e835503b61c7406283ed06761594282460591921e3c2b789f48acb15bc2b889f4845f0f142178e2f0b7201741ad8e0b174a15940ef8149048a0d54719801702ba0314134860507da0a541ba833b0aa2167c1c4864705b604f411785751c462f841798e0e9c470bcc7114e33878a10bc717805d1c1a1faa117c35513461e3c4fa856f045d38be02e83071c5e00f401d82db1c63155c37c47b58f6a1c62717c16104ae0f1400c833d1c5b00ac1f64e2b8bd61582714c09906d5389e0d58326963f146c58f4e258ac6108a711c2f1109506760a4819c9c430fdc589497985da25e270fc2ed12f9386e0e0809c9c2f167c4df4de38436130a6c1c1c5020135fe04a836a99eb16cc51bc38d06d5232e33086690c1218a467a47ef8b3e27923f6c2f90fd91f3e17c87ee89ff0e641b5403f807e13fc0ed82690d67026c1b5468f8b0e0b7227fc7cf048a0d54465857509fe386c1798baf15e513fe46587cf007e1acc179857504a6340c122835509fe2ebc54f40558626015227fcc7b06aa2d1459584ff16860bbc172893b1afe28da27fc57f0a3613fc6c1864106261a3a6c1c4ff0c861874679819c91970d5412287cf1a8e232c4d14d7f89c6379a6aac51909a632b24f9c1a9019205922b0c56105a11eb6176897e8d671f3c12283550f5a27cc3598d47119133be26c853c93e713ec6a389f28f5b02ec6a387ad13fe17ec3308cee9a070e642994b9f973e0efc2018d029a6315d45f08bde9a4b052470949f397c227ca690c31319e705241854cdf9a1605f2667c575192932de69883dc996b15cc64acc4f173d306e2bf85190b2d2bc660d8af099070c8416f4c1b8a322baa5f8c5170a362a624fcc5170a362bb2427c51713f11f3e42787ce979f0ff45344b9f877e371a5ceca8914f62a3c44b84510a362e7a427c399075a09dc4274b79877e067464a83d6966309146a389a317c2267a427c84f15ff09e41c24a9785e629d2529c45715fd291e06182e09323239417b89ec931335ec4d388f78af2163c65686610a3618644e88c3113b91e2e3c58e0091cf0bcc594484f996e35d23e7c03f06d51cae1798a94889b277c4f489ff089a274a2f8c2ef05e624e2242c9f505ee239a237c2f7109d08a65f089db13ca27d411489ce85c721ac4df89c9137608a60de844c817302e417b88e4817304f40de846b1afe2f545ad8bd704521f3a01fc05d007e01d405c85f102ae0b8c02e848485c701741ad8075017217c40ab82e308dd12160ed871d005600bc6af84850b6517c60c6842f0792076c015871c88df076c134871d010e11ba2b2c011012609a2237c02f077216ca05cc07500ba094c0ac82571a4a062c21780c7006e15a418581a5017211ba2abc2f305ca1caa237c02b00310b8e1ad824500ba0d54182846f02ae0b8c0ed871d040207cc2ab87ad0aea2f844c84557938a0bbc48c446f860a01d40c6818b085e031c2cf87eb001a2cc4074826908db025c0e942e380ba0d6c182824506aa05240ab81db0e3a00ac10081f3005e16cc1d782e308da15cc5f0846f179e17c431482911bc633ca237c2f314b111b62d983a31abe06dc23682e7179e2e745f88cf288db295c5298a5d11ee2fc42bc8d4f190611da182c07504a6056412b8d25031610bc06380370ad2370c1858dcf034a02e601e86b8807f0d6c1228355017210bc1dd85690ad60f2401f81df060a11b423785570aca15d41ad846f03be09141aa835109922ebc5248acd15da0b2c2c0848f0c6213fa2b2ca4715e20c5c33885f30d12262c3bc8aea8aaf26244e289c71a262ebc32285570be60bfe18b82fe88db091402e8355132e11b445c85751c2d11b61228a4715960c5c33885f30d12332c2cf8ae0860b02e401f842f079215ac2b483bb00ba0d5423683050aca22e454b44ff891e146c27f4a97848a13ea4c6c51709b22de2444c63f09f9159602e88b90ae60d6c12283550b3e2f8414888890ae6077c12283f708a2263454b80db0ef2159254bc2f31aa60c5c52c498d8b02144c65a85430b2e1314341834d0c260fc2444c2f31615159644483170ac90c161228355060a15cc465cbaf134923265f08cdf1a410c162cf824506aa232410081db060923262b98be11836263443989cf08a20fdc18b81bd0b0b332c6aa85068acb222446482cb0ce2123c2c2856488db02e401f8245134615cc667831708d922e610087eb83b61c723dcc60f0cd236923cfca9715391e6e3038c3919951de61a884c88c430fdc06d81bd0c42356238ec26901260062236c2cb1b0505ce4fe89f10bf613645d1403f885e0f242b585690776091412b830b02e600fc2cf805d06aa02ec2368019040213ea35ec517195913ee2ba8e1e88db15d43dc40bb85e62a7a01fc25704a60d6c122871d08de1c742ba831300ba0d5401f846d0176080400c8baf0ef111b65708e21159500fe38e8575062601741aa84fb08da08040818019007a00fc2648baf0d7a1e7a236c57517c211b43cd8d5301b62ebc465479b97c22ebc58444fb862613ec00c879b00e615d418988b901b606f45f883d90c12189423b83a30fd522e645c8e2188a238762c08cc89c1f0b94519479d85ca28d238ec35b00ba) (q (ReplayFast.packedGroup 6 0x5c45bd462184ae113428fc20118ee0d92226c3c902c210ba02ac719048a0d5402a8e188523114428f8d5880ab1c642ba8245000e00fc1aa80550f1e0a441b788d3157e2c4c06d8339077a32da1b7c3f914f90a463c785751736036c1798abf067234ea02ac71904ae094c003803f06aa167c4648575048a01542268b3307ee2c2a02ac2451a620dbc0a482f300aa0a421b7c2f315762ccc58586211c2a0dbc33548e590d221b419c82ac8f2315cc3c889e910ee274c0de83f70ee91e462b98be113ca273c1fb8790917315cc226879197c221cc4f2878b939e06f43bac4511b610e561ca83648e330d54598429185222ba43c78e00889b100c1fc8b0117c22bf2148c2910eea2cda148c57517c2288c599403f82b210bc18783c904ae0d942cf8089013231dc037818d031603a40e94007807e37dc01f81d5000e2a5c38c80070626167c1798a81113a3784546411f85de24b205cc2e51459001e2cf800706aa047c01f80b9061d034e47682e9130902e638c80d30b3e00fc382800706aa052445c816505223824064836b01360e6422680b9070a0cdc4cd899d1af62de205cc59f06aa0de466181f50626154426584e117c61924206898910e202e44f64719807e0c22357c165061d034e2cf80d28be3052421042e385e62c72159c3210611034e069803f03ab0c240d5830e81a700fc187803f000e0d5445c816505220c2418980d3023e07545688ae3158a115c66341d58aea0bcc56d8acf089e387208fc2e31379034e1aa836b075a0e6406980170f161c6408f417985de217a08fc5730aa232cc26584e50b862e72069c57301a627b44ec89cd0af223aa069c44d002e1c642a88cb3099613944c4407383560592003c03f00ba0d6c187816102be047c2cf8073000e0754704876f08d2034c179877c81a71c1402e835b061e05840af8073000e38242cf80d280e707b4039411f807e0c3c0af816102920d6c02e859f023e15d42f881790ed62b8456e8ae300e6079448984dd0b8505e62ba8e0105661aa43c881bd00be05e2159c57500ba0acc57f827d06ee0c2414d85510996170c70845f1807e0c3c2cf81490be2001c704879100be0ddc06986ae8f23001c008827d0e330ae410540d38f22034a382c3770a9e09f2069c1d5007600e470180d28be3017401f835b061e057c2cf811f02c205241598aff00e609f40f2805f06ee0c2414d8551099617c4335857517be170e246846b98e6128a08fcd47007e0c3c0af814906b6017408f89bf10d61c14159859304fa172402f8bb4823f017401f835b061e170c6a3815f02c2047c4f2870f13da1234039865d03ca18cc47284dd0945047e01f830f02c201742358011000e00ec0ea811e88d700fc02e835b061e05840af83091a8e05241598aff04fa021c14d8b4d00be0de41bb83890aa211ac2658d0b176a369c43d407385660064039827c8b8727a44ff89c513e221dc2bc840313fe1c640a4816102be0acc13e805f00e62ed400c85c303ca198c6a788e899fb12346eb4aff8566359404e4af7819a31dc1b5484f86ea0e341f483c506d520f60de81b91079077e50882ed152903f60ef8af71afe095c07e807509f608a467a44fb80ba0ee661a83eb01ca0062114c05d07ce00640aa818c839b213c65640fd83be03f419d82790c8d03f6122835501fa07342cf84fa839b095c02e81df1afe2bdc61a83b90b4105ce26c89a481fb03f412b81df048a0d541148aff039a0fd40b9857506160c4c1798b2916262e962c088eb88ae33220e6c05d1afe2bdc61a83eb11d60dac00c8089013203840e64aff8b4208a612b805d03be35fc57b8c350b3e08a257bc33d00e6191e1b5838d070905ce2b28d2b0af205ca1dcc1df04a6095c07e8899048a08a41dc8d7f0c8e0dac18580990652104c545c0e119d1191e12b860580ba00621dccd7f00ba0d541f5836b0032022404c80e103a21e3c54a86050772230c57e8b17107a115c0dc8be48773191c1dc81bf037a1f22323c8bd15ee06f42288be48c0b2a24204880e8453077c44c80fd04ae094c12283550c8e08a41fa82f30c0908a66bf805d07d608a40e780e10031226619e807306d60eb41c2460591a62ca459b81bd00aa113c23986250c46186461c8dc70ab6166a114cd7f00ba0fa41f5833d0032038411482f30c0920de17c88368c0b234c5948b37037a0ee62278be484532a7c5458409102503f612b81df1afe017445c8c3503be22e412b8d7f045233ac302833b07da03140b280fd010a026420583b915fd18160ef8ba5045209141aa889909f713ec3024ceb80ba33ac1f54ba583420a440b28483018a0faa44cc22903be05241aa85a1113223ac2058e2291d70fa41ba8486913315944ef86750c3a34144e9422983be22e412b8d7f048a23ac114429183420744044836a8453167c45c8d7f00ba226467583550f1e05241f583f504520a445ef82f3174930762288af6974b2c8c298844f037a3072114c565045221ca475c25700ba0cec67583ec9133167c45c81491afe01741aa8019018a0fac1fa8899089923261798b3c91330b9c44c81bd05e62ca4298844f183911364f48877037a113245cc00b0fd738a40b2471d89b22a7a0efc05d078a10bc71781df02ae08bc3f5464793461e3c4cf422f867a33f20efc3c5085e38bc02e81df06760fb406288b883bf) (ReplayFast.packedGroup 6 0x1156438870f02b237dc0c4830b031a02ac6e742c99bee219a143c0ad0aa10a0622688730e2605646fb830b05260c841328d73001a027e035818b1b060632027c03f000e013c04f82f30b3e036c2228573166e195c3058d591625027e003803f009e027c1408573088a195c2f580db05a20b2450c4281888a15cc1ad805d06aa0a045f082450ae6111432b862b061e0acc1848149063e19ac6bb805f066e0e141d9875901390a0606d84450ae6167c59986570c163564585409f800e00fc179804f9346013c04f424786260c2204fc59f013d036615e82b50139027e222857306aa1ca45f08cfd0b2619d412285f90b9218a4187814901b226144a789ed0632027a06cc0d9048e0c644bf4247880606f42ca850681b3091c222809f0f59014e5a982dc809f167c222857306b60d540298be119fa164c12285f90b920c3c18481490626013c4f6809f129d013e1228309063e0c4c15982870b3e11141b6804f133a027e0de8bb504da0cc2027c313088a1b9c37289471ae614746638bb51c26027c22a80d9009d014e222857313ea2794201878a807f0a046fb803f00a623ac01f828100a6111c4d482f31559014e6fb8443088a21a46fb84450886232201fc2811bee00fc475803f00a638044e24053807e0a041ca800706aa014c1b2838d07320f4c3f7857510ea164c32e85c90c82029455480610b3e0c3c2c88ade90eb18844b047ef9386351c3104053807e001c0294371804e01f2029c709139215d41aa89650cea180c2c985e115d233f42e1851309962ab4030837104ea0e8c029470985e6265a029c29f0aa100fe1408df7007e1c245cd82811bee00fc3848573072a0d540298365071a0e641e982f30f2318844684053850237dc01f870905e622a402988cc8e1315cc1ca835510ee1c243b5c365071a0e641e9862110e91c2643b886900a621ca01fc03f0e0702ec4d146fb814a25ba35ccabd0c4319742ffc64101490f4e27084c30aa2379c5a8403f807e0a0400383d28a030eec0a4842e87a70bcc1e985730b26172406d859f061e052433580611c262ae21e9c5730b26172406d859f061e34944b5407f87f2100c57e403f8ae60a04003803f00fe164c2e4859f1372253c18789ed00c2164203fc57300fe164c33a85c90bc2180c2b98355061e05242cf85ff00c20dcc1b8817b066e0e8c1e98da7099612b42808db50aa117fe4d784030df501fe2b986750c5201fa123c2ed12790296247851b09ed01fe2cf8947080606f42398451128900fe01f80070ae60d5433a860313ea26e44a7833900c20dca01fc281000e1ae401f80538ae6188201fc6b906aa00fc02985731282091c67e851d0ae6164c2e487030a72167c18789af0292100c0de8db10bfe11545da80a500fd1ae62b989b1129201842c985c90b3e0c3c4f2859182922ed201fc573007e1642233c4671be62d4c1b281590316026c04c842f031a0c2c2b480370d711aa662282728503001c23382808b232f843f7403f82da00fa233c0171bf50a066fe8280860b12b4273820485030d940ed8c76807f119c1798790800f001c01f830f02b2167c1408305088223aa182cbe9137d0a0621e8445050100fe01f835b000e113402e825304ae0c146e187090b22110445b86a9013a2ecc185832105da21fa2c8c70912261c2401f805d000e113412b8dc30b22167c12b8253048a0d6c226805d06aa1dac4df8ae10af2027400c8bb3061610bc19083bb143e08041648add091a18c40cf4709807e0174003835b087a111438483050b3e231a384c007088a10f401f805d06b60c142cf870882f305e4450889f087e22b2450c441088e2a920bcc443087a1114450403f807e001c0bc897712f322dc2238aac92ef25dc179886a92ef111c17989a882f3110c22288c910d101561798978800f001c01f817900aa23ae5d6886a80ab05e402a88eb0aea0bcc2c9886d1227167c57148ed87460dc2475cd470b2621b470b479b8f360b42472c2e5146122e610d84c48503167c38488c682f3167c0bc828103ea047e4c882f3023d11be194830882f3001c01f8467050222e40fa846f02f221ea237c1f505e611ba45cc0550ae6164c436c5c90bf206f4187830902920c4c5da833100be0a7c13e46fb837a18a4239845113550a0600382810df62cdc17989e88f37158c1ee46fb8ae61bec599862115711c2617988708df70bcc2b989e50c4226ba140c573000e00fc14086f7167a27fc55f88d301b60ce433a860f1c420f7a37bc2f313450a062b98055000e00fc14086f7119a188445446f78ae606f437b859301b617e42e48e1302fa052402f830d04fa0c4c2f146f78ae627d44dc86218cba0ce43198d768bc70a7c198428180aa001c01f830f08560bcc1404453894231246d243878c1e0f7a140c403050221cc184831311ca1e6c43642818a720e1c14043a788a2331a1c3c4030ae609ac29c8355037a114c176898112ee1bec37b878f19fa164c6d885ff050e0e1c17b85f908aa16541d385e30661114e0de84030ae6161c2b683650a020e346d38db105ee132c22888e105721542140c4030ae60d54140887310ea133c6d3428184d60c2418984030ae606f445c80530c42164c6d885ff05ee17e422a845108a60e9c19887090502178a310c9b11366146c67e405580aa001c31048c985e622a238ccb971756)))) (q (q (ReplayFast.packedGroup 6 0xc3a359c56300f1180e07685d68bff0cec67a45c78d662efa2e2c499089a0c242b483290a3f087c2644229845213ea226c01717320c242c38328872b1abc1228d1e86e70c4c1864311878e1fac188417b86f20dac13e8099057232cc357403f837a00fa0bbc33b146e0e141b5809b011202645df807700161aba03cc5eb0c560b44511814c8083001c1e2842f029211346f781770a3e01042cf8989072a21ec0bd837310f627b40de89b9129e0d94030808900f20e245a3439586e615d41ca835506ca0e341cc83d30d7219d433785c70c7625fc37d898100c22ed2020c51f02ee001c1e2842f029237bc1aa833b07da1654068804110f627ec2cf89f113da384c2ff85c48083001c28f8177008215d419d85951bde0d543c8833b078a0fb42cf857501a210bc0a483550c06342c70946038aea16542834041878a0cec1f6844d1bde01743b584410d820bbc17880410c06217a3b5c33b078a0fb42cf844d00ba1e8417782f1125a180c41f451f800e147c17989468c07139c0788d088a3f05dc28f82f3000e0cec1e283ed01a237bc217856f0292167c33a85c7133a384c433459589221384256451f82ee147c17980071bde0e542b783550ed5147e1798007078a1134217859f0ade05dc0a4817b872a127c1aa86750cde171c301863b06e605ec1b28bb5071a0e642ca83d300c202944a5437383da147a0bbc0071bde0dcc0bb889c9313167c4c8417786e605dc2cf8441151905de0038def06e6227400383c51bde10bc2cf837302ee2a341e2842f029226220bbc1490b3e27c443d89f50aca27b432b8675037a18ac2e3817701a20fb4518c3371aed0dce1b982f3000e251e6f788670882251a1b9c2f3000e37bc433800706e6251e2cf899c86e715bc33a85c7078a10bc0a48355037a384c06883eb07ea267c01f8cfc82f7251c4d7806106e605ec511c33701a20fb24f8c9ed088221ea4d8c31f061126464c888a9087e231a4c8c44708822ae24c4c5750cea18a42e386570c5606f470980d107d60fb41fa833708e611446bb8b0a93030294468497f814a2cd24bec38d12f70e642a849778b0e2e624a4c949135e111c4384949887e1104434493d878a00bc7164927889e186c3418531033b348464e4007833a001c579819d000e244e17989c491d72b5421c8aa8915b146c05285cd1af922ae4558435087622b2455cad1088222aa27fcc7b09fe0f4a1b3c44f11cd001e2cf819d06ce001c2ba835505e62b6c57184350cea18746188ace8d1b026c04c846e86cf167c1b345f1814a133c3464367800e06744de89bf18f60d5422785f106ce0dac1d688ea86cf31ec1aa8367071a23ae1cc83d311ce270a2f8c19d137e001c4de844f139215e421a8d4706aa27046648be10cea0c4c122861d0be20c42473c0a50b9a2192464cdd1117736b431a48b9877e0ef457d46e7888a1b9a450c43708862aca2fcc437088626b20cec59f033a001c1aa88b9117622842fc82e69177239c4ef48b9886e10f458d48a1996a27a23c5c339009d1b9e21b843d117518863408864833b167c003819d18f60dac1cc8369075a0f4c1aa86e70c4210dc3c5462186aa1b9c2b988a10c42333c28346218c422c9a450c35505e61b9a44fc1491103091418746e78ae61b9c43a8cb510ef18844f348758c422772283c66f0a0e2cd2432c51b0afe165a3f7c3bf009d1ca619c8d2c8e27086c347419d800e31ec1aa8713033a1ca22fcc4371969067621b857305e606742fc472998f60d54394878b887a0b8a394c57305e617e467e85c30e1e144c28d84cb164e0b94261821b14591c4e37387130ae632d44f2819d891a347c33782450c2e0672389c6e70ae6276c4ec89e30806369c67e84cb099e1374176851313ba238c6f1897c8e1f0bbc49346e7886e10f44ec46e585ee238a335c437088610f4558466382920c322fcc5731666325459145e3861e0acc0b2419d833a0c3a2cac9b1014a0f4c4d94591848a067a1c3c3870c6916161908d6a8a3b11442cb4501976e13da22ac43d1101001e0038a97132d00fe28986750c52164c2fc84771b4e36c41d184cb0b2a178c2a8400788aa001c1d3803f05e6227222ac03f000e219c1d3c15918f900fe2cf803e8503161c170403f88aa001c1d3803f088a15cc2808355166e197432082e5014a28c41408b348a03036c70381bd088a15cc2c986750b92183c0bb850107b111561d389ed1af606f422285731b6211444eb442b88a216121d3c2f31346111401f857306aa197432080a5000e0e9c4f387ad050312442c38280874f15cc22286570cc6100c0de82ed1b4a36c426582f708a225ec63789d111c212442c388b8850331f4215856c807f167c01f404f8ae6363201fc281009e15cc01f88d302b22c4c1d38b36807f0a04027803f089a0d6c003835508aa22740ac8df7048a067c185864106260a4c3428265001a004404f8d6b064214743c7843d11c914764f68ccb13ad141e31d80a488ab15cc466815916162ccc1d3c58108a210f418582c986263322140c2f3009e0a0443b815913a60c2c2cf831313d210f41d34281809e00fc1ad800706aa0a04390859f091a0b2421e87ac859315cc68f82451bee2192140c2810b3e1134164843d10e21c3c22a81591bee0c2c149832104ca35cc006806b020207140c542c9891a15cc68f82450591) (q (ReplayFast.packedGroup 6 0xb8a163c2c709f108760d1821d05ce141c1ab82f31571141e283856585e62392283c57505e61e8403985070b2a0d042a6c4e10922161c63e856d00b230d410f8469898a13041cec39d06a1087619d838300ae11a419d8c8b0706152c03884ad0ad6159c63e81551949068e10e839703461184167c1b306150876167821c8a63060c63e4373886a19bc30b865d0c82113c2988dc70292157c2ad84fd199209141b944ff862611be28b84f70ab21662198c2a70bba17dc6168275048a017c184818f062606dc19844258aea195c32e85eb0b4e0b44139805f1b3d0a461fb829088430a9c29f4329887a10d456b4257829231f20ddc4510375091e337857f0a3211446ae4229953a1364548421d807e16820bdc4cb095905de07687ce81fb1104709403f807e1c0a05cc21d063e0b6a020c44f183900fe2cf8041007e0da2039c073087210d455c4073963a10fc55b403f807e010405c89e313da10d40038d7f18f60d542278177113203f4382807300ea37142d985490a9a08a40ec88e7098627ea039c70513c6113c21a887b00e605ec0de83e907da0e141fa80d100be11cc6a4817c82ef00fc05c89ed0082278c2278435000e0d5447389fb02ee091c1dd8dc706d618741d6867509fe1592123c9ed13c6113c21a85f10aca17ec3408d51130a1a3453e4177800e278c21a835502ee159433786171862275a05cc007007e01046bf8c7b00ba0d5405c8899048e30d41b58257013602641cc83090652147c1898367915a2a6a123c46f017201d40038041113200fc6bf805d06aa0d9c21285b3066e08a41b58257013602646e2830f0612113419482b90292091c3878d770c5a185c31d8421089e25fa212c00708be2ac4427424780ea22646bf8355146e16cc11482570d1a091a1b3c0070bfe01d444c8d7f06aa2c8c59985e3089e03f438285b3045231c463f83090aee0524189859b19a614c205cc46f000e15d401f80411afe31ec02e835501720eec2b4856b06d6026c04c83ad0732262461a83670b8e0ca41858309029209145a98be1033e132437286430c3a18fc2e284248c7f0c6451645c786d60e642b483bb18f60d5428f805306261b94322889f0f1d014e029830886cf01041b58399075a0eec01f8c7b06ce13fc28f863e86cf010401f836706aa171c184830f06260524322c66f1bda1aba1b3c3550bc613fc2e38247848e1b9205cc57506aa0d9c2f8863f091a191432b866f0c2e02e447286b900f1191605c843511c918fe5918b330bc628cc2278583152d17c651b85f086cf15d41aa8a7d146e17c43468367091a18fc32b866f0f1e185c1228309061e0c4c0a480791c4a1aba31fc3550c8a0cdc3728313061209140cf863f0c5635da372c6af086a22b459a464586aa0fb41c2805f03060c3c18582450626067c32285e10d5e10d4139896a8d5f22b4593436796462ccc1b38b3a8d1b161c24c856c8be30cec2e383ed070a060c18745e3964610d4599446f800e00fc020846f090a0d543c7824500e60d54242878f048a1a341aa84850f1e09142ba86570c5628c42f183ec88df010401f8485000e11bc07e807302f626022e2c457089e2c0a0bdc33b02f512162428b1d0876231a242c43508822302237c0070aea00fc020835502ee2c8c59984350cde185c6188b0a872b26bc21c89d8807f01041b4800705e601042cf8c7b06aa00fc00b836b01320eb41cc839504ae1abc2ff85b31b8a0cdc15c854d03b2130c372848511ee35dc4f3862b124d0e56020803f06d60e641d680990136003400382f30b3e35fc63d805d06aa0e542f8876b08de0cdc47b85c5134111be1aa836b0732026404d856f18f60e143c883bb0ad215ac237887710ea313c6e3479186aa0fb40c1830f048a2f823b5c5f10ade0d542bc876b13b62794227866f1992185c1898cf30a6117c61b58399075a026404d800d1afe31ec02e83550ed6251c2f8833711ee1e442e2c5c5091a09145a9819f1a7e130a47bc48d014a133c69e45f186d60e6404c809b18f60e1447b85690ad617c43c8846f8992147c5a9846e8be30d542f888ad07ea0c4c1f781830615147e2b585690a3d23de1b5809901360d541f483ed07ea060c2f8830b1b020ca42c3879193ce10d44ee476b86d60eb41aa833b09fe171c24a8385061e0c2425681830626132c1f788ad07ea23dc4f34395808200fc1b58099002e001c179859f0ade0d540bb86fb0ed612341ca403f800e01042cf8d7f00ba00fc44c8c350f2201d427d822915630fb407684128f23001c02e80411afe00fc44c8c3505e6167c37d80fd1562127c0bd83ed0bc61e42558c05d1afe226461a8ab102f60fb42f18720956301746bf8899186a0cec4c0c3ed0bc61a36346836a91c30bdc47045e38bc60314187403f800e01046bf805d130200fa54bc319199129f66bf805d130328dc1328155130230d44c4c071067a0e124c0c05d045e00624a5c18307d90996187830b052609924a3c9db086a279201fc2f3007e1e423f5c2ed185d1e461768974807f0d5400382f30082167c37d81770ed61e3c122856f19fa35fc01f83c70bc500fe01f83f507d20cf4675830e807f15bc37d8867007e26723b5c56f0df619bc30b89db13ca30c44e746fb8df621c421d89d88df710d4220886e8d830ca418546b98ac6371a188cc490b1d01ce1e3831100e6) (ReplayFast.packedGroup 6 0x327c34b46b98efa186a10ec00f043a202a30dcc7d02aa21ec62a419d889e0efc21e840311ba186c341819d0d71237630588dc924f0d5419b837c91ef15e42988db091bb23741ec480b950e0be464f880a8ca70a9c329421d887a15cc63e844f0292313c10e48e58c2e107a46ec0d105a522b656c82a712bd227e1878d4506152266153853c8203003400b810090ef193c32685a31872165c2ce85591ac5213e327864d0b4630e46898d6108dd1fa621f843d13511dbe2fd86810b2d0e5e1cb83648bf317e417b89dd11c6161c10d82dd06261c3c663466b865a36c22fccd870a36123c6b1417f8cd61dba007c0bb02fe003c3f4899d1a8e17e433a861d1336095e12b86b88fd302ec4cb417f801e0bcc0bf421d877e30fa0bfc0bb043a01cc2ba8a8d0fd2213c0bf487583120634055807a909f19d430e87be8fd315d433a861d061e1efe0a486b9150d08762ba8adb15c62bcc10e8aac8f4300341a2476f8ede10fc21a8aa28edf2a9421c8ad08df312446b346b9877e364a2e3c2ed05ee2372080c1010bed16de4ce8d7b132d1016204840514e90c166f289a705e2205a16cc2e50b8d0ace2ff87e883470bbc486400f874e003a0bfc1db04c9048e02b805d0102023c6ca40b9877a013a007c45d01760c1420685a1017205fc22e80bb0b42001c0078305081a1be40d1812282ff001c19f887b0d720c3c0aa817f02020b6401c803b028902e600780bb081a0acc05c80390076020c048876f0286074a05cc0bb060a103419f80b902450ace182833f1b1e1ae422e80bb0b42001c007844d081a0acc18785b7115a213c16c45b781760cfc6c786b9061e0554159845d000e1dbc0c782d90b6e04445d3444d889a381c5e78a748d8310dc5bc4557889a381c35788270f7e2b3a226ca6d151a0fe453c400f801e155c2ff41238cc6117405d85a1000e0c1419f8647002e12541e581010ada048c2fb858903b605440ec8309089a129404d85ad86a2130a2abc00f08ba02ec2d08007060a10342ab81a3867e02e42d681a30c8d16b602c808b011a1b020d1c1db10ea0c3c43b81130289048e19f84e10a9616241c081a300ae191a05ccd8f0c8e31f40f481130f41003e05d8305067e226405c800f020216b434940b9913221ec22e80bb0b42001c182833f0c8e005c08085a10bee0544456818f0b6e005c088833f079625dc1a9845d0172227c0ed81e906120c4c09148ad8302074c1d98380824710340c7837b19ae154428988ad0246035c3e98811102e135c65648ad901a0be4546489f8a96150c1d0838100d6027244cc45d017616840038305081a0b64008803900760994427817f0289213e01d803902850b664278c6910f60cfc32381a310ea076c43b830905b2051243dc059002a099243bc33f18fa01640c18647070207a40114875838206140e2817f07020c2c18783ad1ad5213e19f8d8f0c8e005c24a83cb0ada076c0f4830905b21e860a1863f0cfd048e7038122860b117418285a08d732efc049825d0c8d0c1605d800707060df402b80710a9e152c2568495040a191c01c803d048502ee3b2830501760f146f7815908660e5c1a040bb81760c1419d87a104ae1ae44d389a3133615bc10e46b9935a26ac1e086b89037269c3f9c3fd13311ae637289b90d7215bc62747a193b227344d789e913da0f0422b856f18a51e46247851509f11e3e3f982eb13090c1623a830486e70dcc219476b872e118a3b2c0f905a51c3e228844f13951c1640d856c8d7326d435c89ac8bef17dc18581a503111ae666e8c41135513fe4d284df11bd0c162d0845d09fe02ec35c841307d20fbc2b4856b078e03dc07c84ad18fa0c1426584e702a207644ce81110e0a0b8435780d28d73117427f80bb01da0fbc1f683f50ad612b426586b919321c1637289a70e0715bc6d346e5887e10d44d646b99932267227fc4ff007e07bc10180f918fa2bdc1f6430d80b2016c18646af88120ff440446638102022c0e98d908c8f0064322c15504c9190e406840114f118fe0e2818f015204fa2ffc2f305ca0bc43ff45f78312063405581d28be310fc21a8a1a8b8f0bbc478454d8c8e0e0a05dc0bb08eb0f140ac84331bde0dce1cb82cf08c50d0619d8364843b0d5c1b941a3892a15b205dc1a306820cec10e857505e602ec2a685c70be210fc3378c3914ee11442c084750b2d17c619d8a628b8f15d422784350cba19bc1b986411872185c1ab85f1067629922a6c57500e619bc61c8a87089e0dcc4328357157a1d942a68d51143914c61968cc888eb145c5424421891e146c6b18d7c834711d417981a2858f19742d28420834715d40d185a10b2a13fc59380731652123c28d8d870cba0c4c32082c688eb0bcc10e81a30b8e113c21a85750cba19bc33a86411872185c314853108ea0dcc1ab8ac10be3145c2cb859d0ab2156c18984f9187e09143314475886a15d433a86290cde185c61c844f0be22afc1d2847508e20fd409383ef01da212a2f8cb110bbb33746908cca8a63322c1c183a308e20fd429883ee8b8f113c21a85750b2a13fc3378c390b8e0dcc43283571579171e21a85750cde185c2278b410afe3324189830b0292337458945078af214642698c8689ff322c1c1854b095a15ac4a58c7c85cf115c6f542e386ae10e45d7865d0cde09143208c3909fe0c2210ec5a1043a))) (q (q (ReplayFast.packedGroup 6 0x2e6138877d08ce177405c80410ae217342c884748b9b18845574467800e167c3be846716262afc1de844308e9119e0ac830f16a6091413281e306160c4c3be800708ce112c22c836508660eec2b485cd0a26146c28b8b431582130422184cb0d711df62b88acf0efa17741b98ada8efb2bcc5678581000e0564185830f062609144d685170b3e2bd2390c151059d1ace472866e858f16042d5859684e315c41388af3162618841638b288c4310dc1b942c782b20c2c132830f04ba178c190879d146a08744ff4271800e167c0cfc57104e2067c2fc8437058e0dcc58a42c7886e145c16385810c410b1e16389668bf325a457d8b2b054e160428b853f0b320c4c18482451a6e26aa149c517054e14fc2cc419f800e0564185830f0626091414985e308b60c846fc8355033e190434285f90b32145c55045f98b02160c5144271959e259457a8581054e09c456d84570bf109c6003815906160c3c12282930bc6116c0e18df903160d5402f819f1a3609c234ec51710ee105c427462188ae18842cb8149110118862c08457078235bc2cb461d811211922f1c87b000e05641328c91002202741ad84591bf117762ee843708722ab22eecadb08862ada2edc6331be911d6579878b157d02e657d80b9156d01061df83c1159d003e1d883ab0139001e003800f00822a221b9c4570bb906760ed8ca2820317ec31040418202001c007819d00820dcc23a876505e6251a1b9c43d000e003c03f8981158e05641b9857908a20c2c18783bb0ad20c4c5a9859b0d06184c1f9810505c101060808007001e010417985db07fa273a020c7650202001c007807f074e15bc02088f68bb715bc4e7842588a223da0cec101000e003c2128765001e001c0808425001e001c08083a705da067203fc07f07fa2b1a0ceca21033a28aa212c2f30e410406003800f084a27d42ba810108ea2c8c2f1844f0bba2c2a003c5db000e2a322ffc64506120c2c5a981510d3917e628b82a70a7e165a2eec3c10cea2e9430e831319e6107a2edc2f30bb50aa63088c390782115c1f9859b020a0aa22edc5db000e26722edc5db000e327c17c880c8bb7001c21289ec8b8700bc1a345ab8c2a0fca212c7650201101617687e084af15c42124007880a001a029c2450b4626aa003c00700a6206a003c007086a095c2b884fd889e23da212c58d0b85001e12b82f3000d10161798256800f014c003847513350e6e3468646813f36ec32f4007800e095c0298571013e277c4a58cf90bf1027e12b805302b20dcc18585690ad60c7c1908159061e2d4c12282650022003418583130c8a0e6c21e87e9138a26ec04f84511ae617341ad85130a3610c42d589c2873715c42fd865d198e1a04320844b1792376c0cf400784ae014c1cd825700a629f40ac889f059e10c400385a0873711d453e437f8bfe1e3a12bc257086a040402985710736195c3378617089e0dfc1228405029230fc1dd855f0d6510162b885fb0d020c2c1898ba50b36259c2ae8424873715c42ee89d684af095c0ac8a8684af04042b8830b061e11d4189824512d22ca457d8ccb091a11442c08681199218bc2ed85a300e635dc13984fd066e017c1aa838280a71d94080825700a50ca60f381f70031095e1d3819d1015014e1d381010af215bc0298ad70652113c664866f0626185c185814919ba2b2a029c3a702021fdc64f8053086a0be440e4053993e014c204880680a715e45198c9f099e15bc33a861d05f220744108c7d06fe161c18380528203003c0808b3315d215cc21e86750bf61874340839b04ae2c8a1cdc15906160c4c6658b0a82032a3408083a70ae210f433786170f7e31f21c3c339070e045a080cae30ae2040456d85dd159d0406571840513922bcc3be877f02b22a7421f8aad05ca2894322810106160c3c132898506260c841228b5303c6027c6b5835b086637e42b4844b0cee0e6c2e684c90a362bba54ecaf30ae217ec33785c305ca1a0431d84cb144a0c3c1328421048a2d4c0f18aef1356161c66844058ae20e9c56d8435089e327c41381bf080a36c254bc2f313812a4626c88c894fb0bcc70f4a65877e237210ec2eb0439141628289aa8fef0bb417c8c9f0fed28de17989429467163c330862f170119366d7864c858f15c416345e789b60aac6728b8087ab12342b883bd0c3e18b42f38d7707aa0b424edc5810782115c6b7859a8c8b005c322453f891a1a04342862f0bb6168c2d28d7704ea13dc4ed853e946301c40c74a2d9aae166a50eccc5170117364d585cd0b39286e2b98a6e8bbb10d433786170bf61a042ee45e185a600ac673437f889e10d4184830f06260524664855b187d0b1e67e8355054e15c42c985e104ea017c616865d0c6635dc27a833706fe0b1a4f4c3370299276e02f833706aa0dfa440c6810b4622044d549d9889e114441449ad970a26ae24684f888cf0564233843086e705641b98d068c6f178431b498581d201c40c64981887a10d4569497f887a10d4535494b887a10d44de437f87460dfa360c1c50179040608082648d1705646cc460d85ca28322c8c35706721a2c360860d029219042c8830e81730ce405c48c98ae2170a35cc33911911a5e256802f0409186e0448462801f0e9c007421d993e212a05dc3551955003e05d800f0e92186a05dc21d001e02ec35c861b05f2) (ReplayFast.packedGroup 6 0x9c429a84bb01220b641b142e788722e9216cc05d0565024601d8091058f0c9c16d42b399e20064159815700d2062a159c09d02a6116c00c82a9879210ba138c59f03ea14b427741c980ea37141af828f058a02140e48ddc843b07d40ff80d282270e6402e85690792006404981070a69034e08980d28387096c6fb849304b6142c287839903860d8a069c2d901a5070e249825b0a1e0174285807504023714147854903ea07b41628083016e00640aa818a833f0c3c18481510949044e17985c68023001c2cf819f0022044c3b286f682272a7c008c05307ea044c0cf8011043a1d940e1825d85e624fa10ec21d12b1070e0e1825785e6269210ecaa100a60fd40898011054e17e428b8a810a7e0b9a0e1c2f3058e266a0cfc05307ea044c00885710386067c12e891305e609c20cfc0530226070c1fa8011033e087451b83f905e6251210ec21d04ae0fe417989ca843b0e9c163846683870fd40088c9f05520dbc159821c8023001c0ac81c319220c3c132830b075600442c242b385660fe42038829058e20c2159c2b3058e2b341b9c40110490b1e153851715221a7467742b3903a1004561425d95e62ca43108b12838705641878265038609742f142a9993e078e53a881707f62a020bbcaf5109a0fec58a4113800e167c029817703c61d9400383f502260c920f1c1e302ee014c20b83f5000e0acc0e382a900aa0b1c54884370c1a266a163c25715090aa6003815903160aa416342b385661c2212bc43704ad078e64f81e302ee014c1b9840708090dce4a882eb0fc5078e0bb8053193e078c10eca71080e204a0f1c1e3080e08721b7c36f07f2101c3f2436f92ba10043f142b3880e0aca1b3c36f14e105de0bb8331934e0b961728a18858f056444f81c3800e0b3c0e1848684e3274c31089de82ef25640bb8aa104e22862154c47d06ee37e210ec81504e21fd20f1ca7304e228220bbc21d146904fe4b2896707f61f9a029c0070b3e0dcc029411381da071c3f081130311014e0f1813f0f1e014c2b8833102ee0b1c1b389fd13be26d426c84391b4d05de43d872102e60d9c3da89fd129a277c1538da50cce197c2d28cef0a3227dc2c3817707de274c19e82f70552191c10b88e886cf05cc246836707de0cdc229436781da05cc6d286610c5e374419b836707d10cc609f878f1c0a078c09f878f00a605cc6d286610c5e374419b83ef01da0c920f1c13f05e6078c0298007081604fc3c783310f9e05cc6d286610c5e374419b83ed06cf15a42ff831305f21af43f841e380a604fc3c780f707c60d9c163833105e615c40b98da50cc2197c2d18c3903c610844d086ff07350d9e1b3837385e604fa1b3c13f00a60cc439083e301ee1e3c0b98da50cbe30e41b387b513fa277c4e9839b08ae306c4fb4367827e001c029878f02e60cc41f1880b06160994189868d03990cc60298007081604fc3c7832585f20aca09fc0070b3e04fa171c1590865078e4da89df06e6274a09fc0530ae204fc163882300a604fc16381e30ae20b8c1f783371aee18cc315865d0efa10e44ad833115810b8e3c7813f00a60b1c2b882e301da1fda163c007078a05641b3413f8f1e078c029813f12e227fc5a282f1109603b41f783310e3a0cdc31584a6827f014c322872110f6078c00385f90f7e03b40e383eb07de06240c78759077615a419b833d06f605440358647090e112c2328325073e147c09f804b042e0b7418984751aed04fe09f810515022fc416347bf8f1e0c12390c00702b237bc1858265061e32443908459002235aa171ca0113c60b8c4dc464580a61e3c0f186450f7e044c1bf87e181da05023dfc7bf0311191600381c706fd078e003859f03c512062bf8b0e86cf37bc6a1843283c7001c0f1805308161914185830902a22d4c08882db0fc1078e02980070f1e15c42408479090637bc3f081e31036063c1b38823000e063c1b38def10190d9e18f83210eb226240358d7306ce0e6c1f6852f06f20d4c1d0436793120c7c6f7875910f60c4c1f08c3506fa0d5463d8d030a3e0d9c54f481b800e014c23c8def0ae2202c40d882396522c4c1b98abe9037014c003878f101b102c2b889a70fef0bc441d881905c621321cdc87b07350dce21c837283c70c4c132830f0312078c12283e30ada1a342bb87f7153d202e1f183e7030637223fbc9ad0a2e146c5a147e180a6001c3c7840b06fd11d623a862d05522c523dfc0ed06fd1e7624684f680cb0194121478f8eca014a154c58105511e2e26e84d912151df64b48331165511d66ce8517170233142ce441785da0bcc4c140b985e625d2029c0b900a50e9e17989bc8173167c00340538172014c1d3841708ce0bcc4f08579086e05cc66a4417874e02e4029841708ea13642b882f313be10dc6d346b98656164220bc913082e2a42233c2f3138d014e05c83a700a5105e26c8da50cce169433085a3091a263428b853d09ee105c456405388ce1df421b8053193e1ae2029c43700a6327c41b40538a2e13646568da50626198402983088efb17342b88657193e299435cc2f91071173626c85018ae2369a23ac57909b228ca233c467193e0be44114467891a11d4233895f12c613644c685171b4a105c2804467993e119c26c82a70b23145c6b88da488eb327c548846785f22092149c33914cd09c62c183190525)) (q (ReplayFast.packedGroup 6 0x26c13140d38926142c287852306c502b64ac844f147a33242ae857f1b0a2d02049c5e3129d01060208765008202b42ca81a301260d04069806f00ae338c0f6830f0612060c18f83ed17c615a41258c348347167c0d141b185c20b740d781108347010418280ed004e034c0488041015a015c1f683ef0ad20f141e38c350826076417081b10c9206040c18ca907de06a409e8412808302b42ca83e10b3e068c04984cb03fe0b4c00381830a960c2c2a1844d040607fc16980e3094a0c4c0e18d1106aa0f8c54684e10d02186454380411b8d13862cd8ccb0b8a2bea252c057191201ec0418c5483870c4c64f81ff0406015c0e1807b01061ed20e1cc891b4a197c61c8c9d05f2116a049c59f095a024c249800683470f842cf80ad0682024c252811f099609e41848313034615e43e84093838601bc03480750b3e165402b84ad092a09e413d830f02aa024a1a0c59f0682001a261c0850c3912062ba8d4687c7160424043e18fca015c1c78c9f07c50e3e1698091071d0d0624984ad19c6067a152c29704450a1e3b5843284e30a6c29b426b89261a746884221993e081210ac2ed04d5081608882da833f150c2854151854a0062049cc7700320ed4049839081830f240ab80c1020f0e5c21940c1885a10bc1b2815718ed02b6056859f040a0cec10a84e1020e001c0608d890a420a1a083c4e10b3e01a40f6827904f608842948527061e0c240cf81511ae6161c0834215840a0cec056859f0052015c1f080071b12124c0418085011209c41b1850f042a098407c8c55186a0d041dc427182b20f1413843e1815a070c03482050676167c0148057095607b413c827b098615442fa83b5186a0f82261c30f0612067c0aa831f18ee14da1f0c09518ee0f4e1dc80e5068305540678189026217da102c0ad0b3e34cc102834104f2001c2908d10868334cc2cf802904a21c8400342059a6602b42cf864900ae1df400384931a2214942878d8b040a150c66b82d301c6315411686cc84d72824507840314310816056859f0efa001c69980290429044e0a88321038204340da40ad8b3e02b413580c1022613840148057040a0d042b481070f690e3e0718c548683327c37c83e2840b081406981d9071e161c15940ad815a0d0446c82f712b10e3e04d852906a20f4a1a0c11309221384014805703fe07b43be83b9020e15a41c740ad82261384014840d06760f9c1f080c11b12021404480ad0aa214841a0887509860b4c10244c3802e32a438285b087c310341f08113092207fc1c7cd6701a508862708551076a026c1c784c31bce08823bec0290e4301d41a241138b3e12ac089826b0fca12a40f787211a661f8c128877d0052015c05682bf01261e3c00c477d84d603043248551053208b448688fd1212240c47989070ade1df23f7c31714051c86060802900ae0cec07c8d8910ea020c04480ad003215440ab800506c61c823f2c53f0347068c4d3477d887a1df2001c4f5000513e631d84f88fc7099c2e38d108d5f0b2c6c246438d5e190a3f0c31714951f462c7865f1872332c32247cf85c2032c2b647bf810e0214193477d862e361a2f1c993049227fa089c0570226178c05682bf01261df43dacc550f1f038c169477d927e0bcc4ac45e38956044c06085510c92178c0f78299045a2362390c4930d3b143c0ed85c68bc700a4324820503b208b446b82f311b5171e287852504c50b1e0718018842b124c670850e812300f40498090818300a4060411384f212ac13d84a9042a34cc089897d0681044e089850a842b09ec255827903da07fc03480750052192402b82510b3e034c34e821501da0b1c2a885f50032171c0858c35019d0b1e14c82c6842b104c10a83b8858f178c29b809918ee042c16345e381260a6c2f180188e0b11741e281528d3b0cdc68e844d02a610b40bf87050aa20ed404d82230d391c160bf82990d3b08b447e87ef12010e4629b855085330a64111415388ba10cc0a98463073e0e442a846478b2e16742bf831714b5191617988e08c43114457d45ff803218342ff83a08c1b006404e81c1029e06222ffc45d02ae10ca2fcca5d0a36296a2f1c10b05b5171e0c080c9027916de0a981c1031116160a780dd0382061a29fc2f70a3f0bcc46f44bb831e06340e08ca8894b16dc17981a30b6d11f603a838088f30be417687f485cb0bcc172447586560cb45eb445b93b220d422b882a88a71c3c4ce4417882e0cac1978bdc882f302c1968bd887c70f8c202c40505d20bac3ef44058ffe0bd447843e385f20bb417b87d0874f0c6418b8a04845b2d9411a8233045a2d821cdc0c70ad90dee044809903a50dde0e28e1a826f063466c818b026e063216ccc1906563042159c2dd199a0c9a10ec4d512162a6426b8aa0836304c40c441138386124c287805d07320874256802f03ea07fc0f681130a42149411182b306c6152413e82d900d2006404e8157079210bc33b81b10e090b6604880d2856715246e2411382261682138c463085d087608984ab043a16542d0421d8926143c1cc821d0a8614d210ec1130a4a16820e4c3171315044e249850f073201740e1859f03ea07b410081c9043a09c41b181130b0e14b408382b28227167c1cc83630226017429a80930032055c217847909f62e0a138c4930a1e0e642cf81c303ea072410e820103da) (ReplayFast.packedGroup 6 0xc205fc0bf07860fca159c14b19b90aa61658300853b144c656427f8596187a133cd5b1892374a107c587049906de340862f1be9069e2bf8358832f1b9c4554037818600da0c0c021194905462b98d3a826f15c42fd4109837202b2069c40b07d502b621d83bf01aa0f6464b8ba8812706f42208472812300a401681868083142c2e984c8800301040fc804103ea167c000408380ae01741c1405580b20174219403b9c4e0b7a000c3050126010427380010676180a000c03b0122010404981fb09ce07a400084ad0ad6020c02a801918ee025604584631b71020e02084e7000212b42b5803b03d2020c04981fb0a9a015c00c80dd089a02b4067810b08ba10341918095056618843ff8c16815b03742a680c9030210340a0405581ba0aa40ab80cf086604241ad84628007042c1704001812600ec02081e90106099c001805700ba0e04047808b00b201741f08461011a0c9c02b801302da04dc25d818b0a9e04ac0cb844d011e022c230808d064e015c02c80011b6e1c2c1798792800701040fd81e9003203740a8804103f607a400c80dd0076000c206844d00aa042c069814304720b8202ac45d0646015404ac5c5074e305a02ac48100aa0acc21e84fd14f9000e020809303f6139c0f4801901ba00ec041826706da14e4064840d089a1174056863f0286050411c818107020eb42ef860d04fe025414d800306d21712001cc03184230a46138bf5184612cc19a800282a30f240ab84331a660632069c569019d02560a18141047208f40c08094815b03742738d3309c2063411e80c9028502561c0818f075a151c14e83768107024c02084e70926020c19d84ac81070104049803b09ce07a424984ad067e09ac699837506ba020c048805d0c0a161404e8377057a1b82041c2b50a4a154201dc0930082139c0f48007092612b419f864900760d7c6fc82e30792054201dc305000e024c02084e7092612b4324833b03d2025401c803b007a020c1218c5f081a34440a183550e7a1d243ac874512fe03445cf4095867e17d400c80dd02aa0c3c0c6818900d60de46e785231a21024e02081f50b3e010405681fb03d2025400380910126366c34c40938082139c056809503d207ec06984910125060e34d82f10e45039617c82f30d21024e003809104ce1a7461a8019077203941fa88750192104c0038183036e024c087c587043611a2049c45d0ada15dc08780730b8a0e9c0498cc8821f0acc310856f021e36c20c1c18f027a05fe054807a8123024471840d38082139c0568095000e060c04881e903f605fc34e8c3500320ee407283f507da12a422e8353034e001c133856d01a615dc3f1818f036e083c03985c5012636c4664831714a9024e2ba80931691083e179820f05471b941ca420f85e6114c1b241a7841e0af43f841838082139c056832501da175c05680410b1238c40fd81e9095211b2087c2ed0be1034e15e82b50bfd025602080ad03f6139c0f48493095a02541e280d3030609ac04884fb0c0a0d841f382a902ae118c08780ce83070f146cd82e31bde0f4c1b082a281a702b402080951b3607ec0f48e31064a0ee41e9801901da09ac154815706c2069c2318187010a01ea04ac4e703f607a40c180d300b60f4c01c803d012a090c1b185491a2102b602080ad0efa16520a9c2cb0c61053e23a8c09065e2f6a056c59f015903061248670815b0104273878f018202b41cb8d1d02a614a2056c0ad0082139c3c780c110161f8c003837b03d234741a284ad0ace053c06e8c7706fe159429b83b48acb12ec04b82191952090c09a818a86ff02140e285f680032e2c6018c0f17a2305c051800086d30bcc22942b38aca1eb2060c04109ce1e3c003880b056a02b41a282b2815b0104273880b0f1e001c68e81e91c6202b40bf80c10d5d0c96192837e86cb1ffc663417f86ca0da40608c76815b05fc05c80ad151902e617680b88f1f0104273878e901707ec02047ff85e60c5c4c3420f8fc6063c10780870fe10ace256823705651fde11b82da8feb159c16f45ff8a9e15242ff474388021d0a3f8c07b10ea063c0d081d288db1a7461a856c86f711b41bd8087041d1f8e03d8d350c39053e04888751b1e3294085814f05c20b7c10c83268fa3043419343e38af20f8a236c37b08da083a3c7c49317051df60fd83448e1f06cc19344c58b0e1312370c04501791a766c780ed0cc50f4e61a83d300311886179870e8567159c1594391834232a21bdc18f0316031466c420f86f6083c1c845c58b8a188458e4699818200621dac3b50aa117d600c81550615101617a8826871f361458940418fca01042cf869d0bea0e3c64f84048beb1a743f28c9f0bea1b8417a86988d3b0be417b87e5193e1f4a1c7c09103de080c64f838f0d3a020404581d28d3b063c0c580e30d3912960a484a484df0924137476b81da3702390c5210a15060e13580d306c6076c0c1470582b2062a357c4330d3b016400c45f58c9201042fa8c548c93016402d830e8c3b00142a845f79952062a2fac15501c606321cbc4e1072e14a668e842d12fa0d92270c36906d60eb44bd44a5848a343a1f0c67308610afe040808d057d0d062b484688553055c154428985120a3c285424b835204420e1c1db04cd068e0d58ca88337005c0cd40ad890225641d380ad13c629443578b288307))))) (q (q (q (ReplayFast.packedGroup 6 0x5d408b810300a215bc047805b09961abc37687450e5a139c3aa866f0492174431d89ab062a144c393821b0b5905d63ad811709ba1c8436781f10e0103e607c8d8e822f1d6c08b82f30e29045e37280510c921ccc64f86b50876052c399831713b61e12081c5d504a21d543ab805102061d6c0ba81170dda15bc153865d0e96169c1374175886e1cfa08bc75b0eae137c0fa86ce82071d6c3778723030d014637481030dca05d41f3805103fe07c4348811708a709cc355411780b61b6c273875b0ade195c31582f70db21b4c08b86dc80a3040c32483e70dca1d6c13986ab08ee1b94081817507ce09cc028829f0d5619243ad856f0bf6197434085a708a6174c30080610a65180632486a104de1aea2e9c6490ec609bc39745338eb61aac2b784bf8cba169c13a427381d6363a028c64907ce1d6c02e80590d5611dc02886ad04e61a8223bc05d00b21bc4375827388620c5c6d5405187ce1aac0ba86490eb615bc02e8059099617ec32e86810b4e180422984770862112c25f806104e6331c2de83170a2601444768550897f174c39744778eb615bc1f386ab0c9219742d381750ebe0184342827288a7094439a43e782ea040c2ea8187810202340ff82c30eb6061c17b81f90dbd061e3728c9f0eb6015c02d84df030e0f9c1538453049211dc5c380610d4911de0fc86d088a719240fc86ca87cf07fc0fc86c4830f09440fc86dc82eb05d43a3805900ba10c4225805b086615ac287805707020e8c229417587ce1d1a081c0570026002402c8175030e11dc0c5810288a7016402e84330ad615a4047808d09960d4429984bf08a51bbe17987008d5f1abc3a7447788ee1d6a374cd9b0e8d061e372875b0dd2071c04a81868dd305d43ad80130012040c23bcd9b030f0bcc386417582ea061c23b808b01021ba223bc59f0eb611dc179871e8dd3363c0e846e18dc20fe420187808dc31da41fe876c88ef11dc3ad84d30baa0944047808d00ba016426585330866041c2b4808f0ea60d4425f45d58eb61d5c26c874e88ef0f9c02c805d0862015c2ea838087cf2e4c04a430d874a11da0bec06101b605f20bac175030f1c84386417580ae01640c3875b02ea0bcc34f417587ce1d6c5bb817505e6366c3ad87070e2e1c6c27a846d0d0215e42cc8313062e0c3437e46bf877a0fe41ec43e79b36015c02c81870eb6023c04683e70dc21cdc35f84d90e2a1ad437487a68d7f015c02c8187011e023438f87b30dd21afa1f3cd9b00ae01640c3808f011a09441f3871f0f661afc3bd86e996ee1d740ba43e784a21d5402b8059030e1ba4352817516ee13d438082511b36023c02b80590e7e1cb406d830d07ce1c62374c05700b2061c352875b09be2ddc37486cf16ee09440fa86ef04921d52377c17516ee366c047808d00ae016437986ef0ebb13d406d875c8dd3094438d86c903ea0924374475d8a661c623a5c6490e591cde3ad877b09b21dc2370cc370eb61b843d484d30f491b86370875a8e6b1d6c02e805b09ce143428985790e6a166238bc75b00b609442738715099e1c5a1abc24906ad1cd63ad8735099e0c5c3994735862e1cd21abc05d00ae016c02c806117122df41ab814b0e6d1d2639087008d571aac222844708821d745c9876c8d571aac221843d0d4e2e4c3584745887210d439d8b930e951cc6220843b1b422e4c3ca424f8dba094436c417580ba015c02c824f0e622f1c0ba8b7e8e63017402b8059049e2e52391c33b01051a463ad876109ba1b42105c009002a1a44105472185e61d6a373c75b0e9e137436746db8db61d6a372c75b05f21a52370c4cf09b21eba357c75b099e1d4a34cc11105bd1a4615c820c812b023c04a45d9862e365a27cc26f049213e42ec42c5858a09f2342c73104921e62338c05700b609f231fc08d01161924193463780ba016c287463196be13d45b346218776157c4f483ec872f10cc1cb842c86230c446e8461f916e10f4463460d888210f445746038c0610ec21b88848c07221c2228a4086b70d6c22c842c84a3016c02e82508bff132463785088bef132427445f189162f122e9c317198d16ae0c7801d028d16261798998856b0ad410c82428b0b101c41645658b060c746cb4555943a352a2a9c4970a15153e1248b810c6e30b2294c2dd05c206bc3e781108a0f10cc61d842c89fb34b45d1400d801a0d1a03ec02500f90b3e19d83e883330d7c6fc4195835a0b3a0c8c195032206645dd44fb878a058454544f7877a1604665845107ee16aa0bfc40b07dd007600e817e89cf125c39044e1818a031c21744bb8a4232e2259cb0f10920fec57744758ad20b72237c4750c8213dc23785550cf911d6342865d0aa61662236c573088a17ea230c46108da11d449884d3125d11d626784d9126911b626b84dd09be2ce2230c4d51541114e3ab87530a0e1d6a1f3c29b0a650f8608c8125024e2d521e1c1ab060e32321dac35508590e9e005834686030b341804397835a058a125c4a906f50326064824a872b007c63c41d38162074a1bfc02b05a50dee017820c86df11046d843658032037c1694363877a0fe43dc83d8820f15ac083842e827f0dbc09f43598a7636fc25043458a3237d419acdbf19dd0c9624b84c086470c4c10882dc836f06dc4c542f1891a18cc25140a1805e1812018c25f04a6001a00dc0a10036) (q (ReplayFast.packedGroup 6 0x137626e84cf120d083e107871c8f5b083c3d64781841e1e023d3c20f0f4d0f2610783c88efb083c3be43b7841e0eda36dc20f0db51d3e107874e896f083c25b4719841e1c6206cc20f01b11676107859c900b083c5c847ff841e25da292c20f0a491fc61078d688143083c05047ef841e33ea1b2c20f06c917d610785f486ef083c1bb43d3841e0f4a302c20f0c091ed610787b48773083c1dc400f841e003a3f6c20f19e1192e107864a8cef083c33b4285841e0a123f1c20f18a90276107809c8f0f083c61a4783867220123b3c6d519d91d8e1de83f911b91d8619c888e8eb31114221888e8ea3327c392455b888a10f444a430d865e0c3220ec443067210742ac855b117612823a6c6a91745010624b80408d5f10dc35744d9942e136450c474185e6268239ec2f313291cd61768a0882c3083c68b81611a1a0d7c183859d0a1a19dc1d9806707011c863908c888cf719ec1838d1688c70e7c231467b86be187c28684970cf50f0e68681990ad60d7c30f83c308610a4e53a82931529006610780188e4b0bcc4cf46ff8ada1b561078c6c8653083c19444798ec61d821c8c391031d0b1e10780f5058d0bae23c881705d62862366c0c302211a8e5ab812517791a4e08d811916b909361de8572841f1bfc392820f0eb20be4349420f85a6327c64c875905ee1a8c107874107f21cf2107c0d1049a15dc10786d50ea21cf4366844503f20d8c267874c8dab1b543c3876703f2111439a87828e4b1d6417687248dff1d6417986fe8f8706f421547bd8b6a15ac68647b98916133425047b3921a2a6c2688a948bef08ec2fb45d78676175a38ec39b07ca0eda114c229167a1c745a2478b8f661e2c6ef8a928f672a846ef84db121900e60ec80210472012c365808100721c6411c87e48f5f0c24654446f8a2e11ba155c2a1055625ca3d6cc3507d91ea62c382de8f4f15b41e4c3c900311e960d281d08f3324ec15388da808f04b4061804702211e560638b4c8ea7124c3a982948f230f9463440bd808a072c05e425989360964285478f84b609f21b9c3f906e51e161e480ce8f03016c6f8477d893612da2d8c03f0b611dee223844311211dc64bc8445088622a23b6c96d12e606dc4b7436186c211623b4c3c5079203fa22cc45908611d8e3218a8d07fe205a07ec0fd0882342a3b0c64315011d7e1c08b4f06f915061af8cb8874b0e942a0475d80120d1a3a9c52d19711d3e0f281f300311d2e52a8441111905ce0b989a68e8b10f4438472b966a219459b471793ca06f443946c78f8606fc44a464785e61fb228ec72b133d0aa618b82a8896f03840788018872b160428e43418ad60d020cec2790339092e096839483530774125416b835205aa0c0c03903010e2e2de8646870f110c1c34035871600d20c1c00b096d0396072818283c71c5c0f1463d94ee114454145df98de177c1c040ab81561b1a1dbc02b194900a60148379068d0e361c683b6885310a431e44fd8ad20b8220ec43f0672100c27e40bb88e202ec20e430d887e0c3239fc0d101f91cde228831d19911cd62678cd48ae715cc6804733838e0622397c0ed028d027e04f858e8e53102c64d46b38876052c35946a988861ca21d4c5730d510b360d5816685070b341d440d586720ef406a82828e4f24ac17b8b368e430d0c38fc34900520e0238dc71b1686146c5a2471b8a2e14645a0471986ca03bc16944bf80c2111c25f402d8ae2286a012c35f0a0e0f2407f802d004a373214ac50f0a120a5429a453b8c9a14ea1acc51906b11c5e38b8401080e29a238bc80707f220220cdc19b16991c5616582d0852f056413241e185be0b8414b81e0885b14642164707859a16ea2f4c2d301de339a215c3f70855158631785e90ac2128a380c61f0ad6345a379c31719951676636850e885b32bc2ce416382c605a40d6842c8dd71bac48246f1805a0d22375c8fb11f91ba60c5802503111b9e015802703191b96040808b03a11b7e12487908db70f1c19446d3818a0592257c4af07e11b4624d861e8d9f005c00582088d97008402646c9963e2c82031c4bb09ce316403146c5821a320a292c52517411aee19e83ec8d6b00ac01081428d53111435446af888a224a354c0d51a011a9e57c8451163116b604b822287c32d1c66f4359899a122c1ac403d807a16b2090c3e102411a8603084470d511a461fc83d68d0b0cdc25343d7877a0ce422183d6836706cc231467f84b6143a30fc35f0a1d180630f844508822b8a057c37d070602bc03b45158ace0b7227cc515091e13e223dcd7908f6367455045d58a5e14d41cc850e8ba70de46c443b786ea0eda0f0c1e1044516b60ec8d688a6710bc1b540cb807a15b40658c35079502c6058867e89bf125c6b3406980d2063a23bc2d3083700ac07f43e785f221021a7c31711e90cce18b8a42824304845ad811b177104860948120864b0ccc1a743199b7a2cea17dcb0f09ba248a137c5210649093e12781bf0372215a127c7d9037a1ef20c3c3190fdd05d65c18342820711142238aa880a305d4028875b0c920bdc365405182ea061c3ad810300a20bdc17d849f011a022c02e805b00b2093c1248327062e2ffc5e584190836331a0c3c75b020605d413781870d8909be17b875a830f07fc17986c882eb040c0fc8748822f105439884390d4d040e37386490eb6) (ReplayFast.packedGroup 6 0xcec2eb84ad092a12da066c3b3075a0272065c03300a2132c2c38595092200bc0c980330b2a032c01780510996347464087fe819700cc2ca802f0922161c000805109960cec206844d08d2087c01c87a7003211741cd86f9019603341f881cf01ae2f945d88bd102de1b1a1f8c0330b2a00bc028858709961244234821f00320cec206803907361e9c0658142832711a410f81928667192c2c28ac686370c6c564840110410c6e20383f9105d060e18b8ba482e7110c452407f85e6270a019c1730b3e1cd401984cf19321c92019c4cf151200cc26783f1099e060c03f80330c7a12bc32340338666133c03f81830af600cc563831b193e2a5a18dc4510c1a22bc0de8093145a189417983130b82270418582d302921cfa019c4cf0ea210f408a81830af6133c16a82f30c0e114425788730e2e024c21586250c4e188c18d86090c2630e40194607899e29ea257c3bd08a210f42bd82d301a21d8c6ac86830c0e0e5430884ae8667133c03f84cf03060bcc2bd8745066627045638c9f08a2183430d88ae8e8b133c3a28c9f133d1d162678745062e225c3e18a7a8e8b133c51c4737879234341af82ad0ebd1cd6267881c87e30be440f4183899e060c1f8805105e627bc0f3871907cd1cce17989d08c3706f451644cf8306133c30d82f91021186e0c184cf07e2014417989a10bfb079c38c40c981920b6a26ec447154d0fce5828b2d1ab22b921f8c183064b13744148904803f05040a2801f18b50ab6042861a83271e1c6b340bf887a11442b7866f0cea33246d88c390c22183c0c98033872a1afc1de82ad017e0fc41f980330bfa0c92098c13105c11cbe08682da81af31a406b845a8e3f0c7c190809c8b7b0b84293c11101860b4a0c1c5bd0e5e05cc293835103061ccc02884cb0e3e1312397c5bd03061cbc399c21f00a21c62397c58700a2132c260871f89321c62342c0fb0d091c063808787096e0cf41f74707893215ac380c4b707d51abe38f837c8d0f29ec1fc8a6e8c2b23fc1fc88fc8307060c27b45bd830614fa27bc2f705f21f4a1a6c2c705a5060e0b9859f069a060c6f2434d85e60d3410d84cb0e2613dc1898997101226644ce8587000611441fe8ccb0d0e18a4049886700a2331c406868d045d15961e28564869b0bcc10d8183099626741a6899889ef086c2c3800300a2132c27b455b888a1d120b9c17308f50d060e3872e82e71e2c179821b0b0e0d04028855b02e513de0fb8552869b0ef422883fd0b0e0d3428a82e10626041427b434d8af2161c26284c1069a144c1f886150b791a1607380188cb720142624341868211ea1d4c3bd0751192e20083f9103d18f617c882c86831e2c40e821b09960d04028851d0be7161c10d800303ee1ffa2d9c445086e22f22ccc2f91085055e0ab87848b17192c1694583891233422b2c93d0cb5060e0f880510b0e086c17081830651156e1698a470651154e402810e8a830c5c2288a2c89b3183422288c2850b0a1416943af875e12d66ba85b2884b265c21b899a87af031407f41df8ab6077c4484331904a208c449431d8eb21dec530418785da284426c8187063a0cc41e8cc9905d50c7643e85791412111466a83f9141503ae18a8a19152a03ac5468187147a227422085710b061cdc540431585da03ac0c3856f1036283c617842514150c0631983d081d7167c07541df8ab611045364187906a0cc20a5c63d089e115c53c40eb81d6061c54a8a19147a15c418a889d02962a1c18081df0cdd0c0e12489ac83bf1104546833103be0baa180c31d18721744650844b06060c0218ac31506610efe22784b4860705246534187830e0cc20a5c14b08760c0a0c3c2ed030d077e0798dc0830f0c540758a1109b2061c0ef83f5077e03cc17543bf8ade34bc40a884083bf285c2bc887d10e2335422381de862b1d9407542838d0a0fb2075c0eb0661077e35e8d55195a144c1df40eb805a0a0c0ef8a75152a2a8450c8a3d0b060c742a085f3062a0914075889d088a159428985190a2e2a6c2a98a9e81d729d42c1831d0a8217cc65f814907ae113407581e28a831a242c985991316352c221851315362a7c2a08a6687af0c742c18cbf062a052412283d70886299c3808a81153e0ef46a5848d0e0e1a021ebccc90cde19d42258c390c1e10bc6a58a810ad62a7c1eb861f14cd108e1fc8a7e83bf215c39a81df07f20bb450540eb81d61cca0efc283030e077c40585790d7a32b46aa851308461d3439a442385da0efe50a8a130a82281a181c66f0ba232fa141c187106a0a0c42b8835030e0a0c016887703be162c17686af030e282450b8a03141a21f443d83bf02961a04337898b0b32352c30b85d11056144c50a84230606125c6ec46af8d5e20e4448487b902a04da43bc187106a21dc141c02d14ea286451e8a87113a1abc141487785da21c640a870290af077c17684d882d7071c0c4816b0281213e17b82ed11dd21065068ba5141520e6222843b14d520de295852d013920d664f82ea87c306f403083e0905728ec65f8a129053135c54748258876111c53148238872223a40ec2f9101d206e43e8441141d205643e843b1419204e15882b701390e460438c62866302e4198418d8722063208dcb7502362f0a345c35f0d1508be1178018901b267421f899490170bb450b48098ad6043a38ec56b0ef1))) (q (q (ReplayFast.packedGroup 6 0x290a037c0ed00dd0e6e2d98ad3087622ba1ccc32b0a790e261c4843d088a23120d9c72301e606ca14cc05701020234162427d877a0a62034c1c500d1082e02d8057041609f21b4c369130210dc58b437593320fe44cb42bb857626ec1fe89be83670cec0d983ec86e70c3c0ea86d280df071c0c7806f1abe102c1a383ee86cb181423e43419a52238a0adc01302b509fe2ba827e864b102c1a0431b88061072176c3250f6502ee21a80ba853310f44654283888221b20bec44702f9085618d84b2830f20f43e481bf118503e607c83f9080e200a07cc801080228fa05fcd030991014e0fc805307360e52029c1870b3e03e41b28053193e02fa029c053042a1c0a07cc18706ca014c079857906e61fac1418d9b01f21cc435684350d610a0e02985790b1e1984317858b05da0a6436d828286e71fac66a436586ca167c0c3436586ea0d941b980be86eb0d942ab837486cb0e643b283648733190c1ba4187830e0e641cdc58704360b7431f85870436000c1944399830e0e562c3821b05ba0b840d7852687132b8422088b286eb014c38143738cc6162a1b7c3170d790da64c08adc86cb0bb417c87c108821fe219fc9e7087a270a18ac365002e0ca211cc3c108ae1aca0b9c373159a101c41841038472040c0b94195832a21ac2218868832b111422389a8822b04540ca42bb88060fe44e64299945e1104441425395ce0fe458441959556111c45a415f82be0654218415b86120c2c129815b013909ae4508aa708722b4a0f0c1e104d509c6353844f14a509ae26e88ae8473040c4584201800a0bb417c87fc83db1fa44df8443135d02fe17680bf143e110443f41e1888a110c451414185a61b3c20d40b78282111405b41d18c1a136456e41b3878e1f8a0d2c995088e219a029c00500a60f4405c419b8d0a0b4a029c19b00a600140fc884e822b111422188a6817f111422a4053800a061c2c6805303a2066a029c0530366014c1768115000a15e45138a21017e0692029c005062a014c0cd82ed0ade2824505887d088a1d8c32b41d1800a07c442741b3800a0bb417c87fa834b167c517419b800a02e20c9c805098106460ec8222830b00740c74181873603fa0bdc377031d05be2ad886b088226fa059c3c7029500ce21f867d0729001601980b305e6060400284d302f50016019800501660bcc0b74181816600cc26581458922043a052c865028a02920bdc1f9134105be0fc89a4829707a40fd801881631e1c058414588960ed20a0c90f088e214a05bc44310a102ce00280b3016d04b609684fc81af142c18f85d4804312b42eb85670ad607840618111012e06bc01040b789aa242c26b8a98816700cc059800503fe0bcc27f40b3816e00cc248858700a207bc10187a70df202cc065c79105a502de01984910b0e132c234821f0d2d02ce019849102f500162cf8004816312dc06940a78a4a154200dc12108b62e2c5b98bc100362f4201acd8b0532142a010c4950446145200fc10d06420b6a002c033000a07e46f28033000a07a40008051003e07ec3c384b70032042c067802307ea0082011c141028601141c440218066001400081f90ade0bcc433899d133206f4228836e803f1134002803303f215e408a82d505e6265c4ce80bf133100160658021000a326429f400581960084002803301960004028840d003e042c08680350ace12543f782030996347402883b70302008a01ac033000a132c5c14023828e0e440e88223016e064a00fc033019600142658051003e12b43d08c810fe100160198023000a07e46f24023800a032c010c2f90fa6135c408401f8ace05ba002c0330002014406b840d00420cfc00281e90032042c00f81430282011411c838909fa033a00fc03301ae0014010833f00a2132c0f48019021607e400087951c12007c0228135016608e416d80350aa219dc2178022806b00cc010833f00a200140f480190216007c11c82db016604d4022800101ae07e4704879503ea10340658353089a0dd41d6843303661c7c32c826b04e20da45e88c2118462fd46078c031852064401a401f80660004010833f01ae132c028800503f2382420681f5095207a400c810b0196113408a82d5056a05141cd81850162007c121855105ae0c2c1c08263073214dc279873708ba052c5e88b731782303c60b80a71805007e00f87f68163001401980d7081a008419f8051099607a400c810b028a0ad400081f91c121e5423f80cd034a1fdc1ba8433089a10340a58c0f0656305a011c44d081a052c5f2832f181d007e15e87a4800b01440198021067e032c06b844d081a000426584a9003e042c3f18019169a076c0f681d90336008c02580b101661544002861f079619e40a7419b881a132c0a383911926064e116851e803f01440c9801f0153037c3f1401f8326035c265819b1c1207b41008145003e012c05480b300721544043808505b609f4002825b064d080602884cb0722088c16d81a518ca07440668d15057618720c9c143016205020b7c2e119620b7a010c03301ae103402884cb095a159c01081f503f61fbc001810b043200e40a282df028606140d280cd070900860658033099612b42b3856b00a200843f7810b03c1008606580330996315c06b840d00020804010802b00a2132c35a8147021a0e440e88c93019a187206bc0510996) (ReplayFast.packedGroup 6 0xc8c075800505a60cce0f18411183e134c2994323993203ac07c862303af07dc0f381d705a6037c25480190b1a0abe31f8514846f149428541d7993e07dc0f382370b3e0b4c06f84a90032163431f851f0dca1fd4097814e81472fdc5c68c051822028c0eb826d055d09962b380028037117400d425386621c0a108c349010505ce26184650cee1cba09fce270e1e10ba081c45500b6006207cc13f02060fc40f3819b01f1050e045863f0c6e04443fa413f993203e607580f900a6086c2c384970f9e0b7431f832881f3040c07c813e822b06dc19181a681f3188c0758005020603e464f8115028615e41b381731192155418b8602828715bc129839b0bf6193c34084030d4e0fe4582411581d6327c08181430026017431f8115072e11d41088687034e1d5a0a1c0f901d615e4081832907ea001406f810b02861a1c1b3803905b60c4c2aa8173884629ca07cc10301f204fe199813f02e60d1410a40f98c46040c075800504ca03e21b7c5190ca503e607c813f02e608540e485190cf909960fb82d301be17f402d805d011a023c6258454822b1dcc1fc8788820703ac08181150b0e086c0298497193214a20f0c2d303ce1a8a08ac11505a619242d98102822b040c07581e704ca1d940028c9905a607842bc858f0cbe30e433385a50cc218bc1b78d5b022a1a120f0c00503c10dbe1f384030b31099608182019b36161208ac6b708761e5a081c0eb0206327c1ca810303ce0454324834c822b03ac0818c9f000a1c0c1b7811509ae09941d68da5062e0e7c10084370d91135e0f38da30699100e0e48519113225521cfc65f1872199c2d286a715cd0dbe08180eb03ce0b4c0718c9f06de15a402a834c86df0ca4135c08b0c7e1a62133c5790b1e198431782f909ad09962bc858f146619843178d5b164a10dc575411583c20454133826a83c3140466a857b07cd0456475843708862ad2081c0eb0206045410d84070501045608180eb000a0454169847703ce031c062830b04ca0c4c0f08d1706dd07860f08702822b040c0758005022a0dbe38182f909e9040e311810284e70e7c14a410381d6040c2c3821b0d1e0a04029863f0f7e06bc24b8837064e132404d83508207045407580050ade09cc301840306de0c5c6aa81030c262c944678239161909ce35680ea822b03ac00285790b1e197c61c86ad0c9604543528aed14920c5c2d78d7d0896144c3de82728d4b111444d464b8af2163c32f8c390cce169435984450d4a072418b85af0d4e192c08146a58d4a1ac452246b38af2163c32f8c390cce1694359836f03920c5c2d78103119e192e3258cac8d671a9444586b18a322262356c0050e051a9e139889912a607244b046a590c211144a943b587460ed2201c403088a10dc45f46a38c921a121dfc571077e20ea0dfc1b9037e231a07ec8d301fa2cda34bc1df026d1a5654f851b15351a4e3e58441107d1a0e577844511a119f664288988c97112c28987bc8c8f21145748b0b119a0ea61fd83a88c7b2abc2218ace8c630a9c0bb4627908a2ba45918a59021223320dec1bd0f95181e4488761112d14ce4038783101d137624d84dc87cb181c25340b594b209244b640858bca02d402486270702021404482ad07ca353429946278bca02d41c244dd8daa137402d8454824f2bcc6c38aee80f701ec0c6411d898204740938bbc80f701ec0428ca8883b19242c5430195e61074525427393f22bc20a8c58b04e6198a027c65d02a20c040274503810e022429a44dd8a5e1b5428184dc85d717ec63a86810c190a3e14782c281d70bac07586238c9217f230ec15114e912fe4ac889d14ce2a8415384be8c372fac1978c14868b0a9c1a24613993207dc6d183148c230c543bf84450d85106e20d8adb087622da306ca59167e072459d46079aee08a226ec08d09b9181637a82490e710e3e526838f12cd175e6cd83288bab213442481b7108908061008cac8b8f122c42445c1891611aa0dec1bd107d16fe31b852508a916f659a8451161d16ce0f3868488d715c423540eb83f203aa2c6c5c70a1116160f3819a8ab7025c04282c28a7722e42b940d592e603544264527966e11445894521812a00620e8c1d119a9147e370877f0f460fdc3c9451184c61252056caf5109a235459580ad14bd03565608af511aa2cfc06a8b1489b3085426c41e183c204540db810289ff054456788b715b608e452544f58f8a111421b87c689bb115463b853487131e1c0c04287850e10ba0e8c1d114660e2226ccb270b7e2bba26bca331ab6211a227c1eb069908ae115844e89ab0a6c630445b88b6309a269cb75024a046c01b8be6899f01ac41b40418a420102260cbe702322f0a094c11b025204745ab44b387d21c8c3c344af97e21e7a254c05d06290e76637839d0a2112562ea850a88b3115463b8c5c88ab142c286805d0da90d5e3aa873b0e5a1bb435283570e8d08ae113822b08b1113e227823108a911fe34986a288fb161c2de445996d62dc427a8b6888ab2fb45f98bee889f18c45b14431962a115c595442b8a2e14ea20ec24912c9106e22284371181101e169802b18cd100e56c843b11690fc63a18694822f045c6d086ac85c70564171845907921fb437443d187a221bc21b886a87a3111421d89bc8783215421b8852876b18bc2d18dd1124e1e721d6ca4f086e)) (q (ReplayFast.packedGroup 6 0x3e600983ca80a7014c3ef892507fe24b2075c4970bfd03161ae809c816b037c077801881470ba450c40878dce21d2042c085118210e44544085888e10ec55b407783d6066a029c05308120ff43eb4053923e10043ec401d878210ec22289108037006c00e864901d6086c14082d301860ca200ec01b01d6161c10d828105ba06bc31f832701360a6c00e871d0be500761408587003a0b72012c8d308822cda00ec1af08f9006e01286490b1600940f882d30c92021401286490bfa007402980250b3e079c16986a3089a006c0fb81f901fe101c0e7840f07ae031c1858d17062611742e28bc117ca061c08c83e3077e20fa00ec0250c92162c01282d303e201dc00e408598fa03141944077804a006c0fc81f103ee079c169864900a61a8c2fe802d01a203fc1eb80c7061e0c2c68b82450626106c3b680b50c62311a032c863088225aa012c025003603ac0f88c9f05a607e407a80e303ce0d9c032859f02a1019638d806514be25cc59f8b4507c60c5c18140658e36019403b8085010e2d041f183171359021e6fa862d18720722042c71b00ca01dc18b876d036e09245a0407794b6255c08484cd1b7e2262032ca59167625b459e82a709f1009603b806503e2006c01282d301a207e42cf844d005a180432b860b01f2028c18b8573049a158c1c7402580ee019407581f100a6006c16981f90b3e11340eb8601005a00940e7840f08ba17145f2832d07c6332203bc06503ce07dc16980e700ee167c290407785a607dc0f3807700ca014c2cf80f303e2006c0e784790826021422e85c517ca1a145b981250d3501de075812705a5019600d80650e3607c4169808703f207dc016807708361844341864707c603fc0a184e112ca2bd43f0844b054e1334216414381fe1da4270850708960d543b78683088a239c469408785a6039c04340778e36195c315810907c61762032c05303e2006c169814303f2019406f80ef09ba18dc18a4065805a0344012841b00ee195c33780650c1630e426c8c1b0a32194c2f6414381d6049e07980e701f6079c1b3410994b629646fa8a5e81f3292c5268d5914a902b645c83dc80ef23540bb884d037202b2032c0f900ee133452d8aef164e0854084884880a7014c20e8064816b00b429d865d15de2ba42ed8af48127389c632818a80cb01940f8805303860b4c06881f90eca327c00d809281471f84093409386860a4c0f1841118020c0405a80c90c6a183c1ed83df077a18f2032c05301d6327c11f82d280a7019432485fd014601942cf81f9012600b400d877103e20b4c068837103ee101c1eb840f0aae073c029830f06160f8c0df8121048a0c4c0a182410072365c18c811d09622f52051c09300ca07dc32481f903e20b4c00d85fd0ee20f5c187830b048a0c4c016876d01460a9c6234143805a053455d88cd0d4225b2049c1e100cb019416980df010f006c0fb81e70eb60062032c01b00ca1dc40f181f905260b4c068861c80cb080400d806503f20f8c34a808680fb1bcc589406585a6034403281f900361dc403e8771005a167c2fd85c5089a050c312853b0c0e024c5714143889a13fa03ec02d08f617ec32e82eb0d0218cc18c8d5b0c1901960f8801b05a6034403e80f300ca167c2e2845d039e014c2098479037e2f92043ca9515020cc4543857108ae1dba032c2d301f603ac07980e702861b540f881f903ce13a40e88511010e0a2403241d1842e0864288414d8cea19743078633029a157c24583dd15dd02d605a8b3c833f2c3c57783f7166904462b58da880a7073c02940f99616211431383fb15d1028e051884c81ab31cc064c14d1aee122c5a040a391aa06e406a407791a21334466405393221f9c40c87cb07c220fa00dc1f103f203e400d84e500a603ac2c3821b04dd007663e80c50c920ca200dc01d0036079c1698c7d018a19240fb801880930024108401b81f2028c00d859f00ed006e07c859f01d6028c3b282d5044a03240e784130b0a0164004801300ae02040458d9b0092044400d40c99932028e07c80a30b3e1132051c0f90b3e028c00e80eb033e0b4c06880f50cc6079c00285790b1e197c61c86610b46182413383f31a4e0da41e480a50191067e07580050af2163c33081df1a4d028e07c859f014503265838b2f0de6295a051c0eb193e0074002857903a101de64c8642803b079c03b82d30d4603e400e80770b3e0b4c19181f701d600142bc840f0aae163c33080c9033e134c01c80a306421b340e984c0833f0b4c20e81cf08ee0f5c5f380c71a2e061c27a81368193167c16986490476090405183210d9a162c0e781210d2e203a03bc32303ee079c0758395003a0c8c0fb80f901d600140f184110b3e0b4c0a881cf004a0f5c203845d0192073c16a82250476090416d801b0f7e01da0bcc2cd05b5032608e845a81470324185401d803a03ac3b2832301f2001416980e70b3e175c3218252803b00740758323014603e200ec41d0039028e0f18579000a167c0bc8cd4803b03e40f381f706960d1419184f301d6001429c822505a608f40f18411033e090c032801d010e028a0cfc32301f203ac1a281e705a6067c11fc0e302860ca20cfc40705b60b8432c8567033d08f611f823d0665028e13180a2868b0d14075832303ee079c1cac2d301ce0d9e0a18018868b07dc1a580390476) (ReplayFast.packedGroup 6 0x45413b81230c7e0a6435588c9025a0bdc36e412d986e18dc145851482470a140244115809219c414240a78b0e029a024cde5009214fa088c5870816029e3838469043e1c02041c1af00d33694330862f06450126034821b00920acc157810e80d301a42cf80690106001424f806f0221024e10c82b10485020e29f8093014e015c02e808307020cdc1d1825706b21d02053c005014e04460cd8da50207198431782571bea1d0205ec3b100da0adc05e40a783e601a40f280b08143095c3a084af066a1ee204ac3e9025a0fba049c069093e07940f981ed0816024c3ae83e90ad2095c08a8740812701a4002857108161e1c1f48337094e18ac0d2865680d3001424f81c300d2005402d80090026015c049869d04160aec050858f06ca3714333827d07460a7c69c4093812601a424f820a812701a400281af02460a8a034c53f03860124002806905760254053810304b20ae46e2807505761e3c12a8093081a0b62081c069057600146d283190cc1029e04a80690576070c002858f014201d413e82270b99028617981f0812b01a40b782bb066101a613280950b420ae403480ed009202846af8dc50382095406680a6814302542d081f300d203b424f80a11a5216dc00683a7020502860f9849f022207940b187ad1a2a19fc0aa80a082c707cc0f287ad074e02840c682790b39025600281af1b4a19843178095064505762fd82f30df50256002830d0b420ae4024826b078a345c1af8d0d012a058c0ae82ad0ce6029a135c45d000a06bc6d2865f1872198431785a10572070c02481e503e61e1c25b83ed066e1284245827118260cac2cd403b80760c6c10c8002832f004c13540dd85ee2462024c04901ba127c2cf84f081bb037402483290666065c0f582d306420d34063433383d60b4c045808d0c921b3419382db05be12f4111419780ee0ca206ec32905a6037c079802b01a20374002819700b6114c3388545119211543bb83630f19065e1948321193e0b4c07981eb0b0e00ac06f88050f4e065c2268331800a1402194c0490a7d0c8624f804909d90376024849f09e1031e2c3840708ee0a0406384b90ad9024608686548093006c18280dd0092127c0bb8321075e127c06e804902ee024400d819b064201d400284e90b0e086c6d2823b0cc20274317801b06472e0437b432182ee16842a584b48477025c00f810d01260b6a0bbc07500de03b434e8d5f038205dc15c81f31b8a079411d874f07a6042c67f82da81bb012400d8005093e0374037819b1b4a1984002801b0633066c39e86a90e11065617989950886265a06ec0dd09ca1682034c0ed00d1037624f84e90b3e065400d81c3000a03720cac049093e13a40f9801b0416167c076819504cb006c0d781c3000a096651986f6832b150c12c83470f59012600d8305093e099418c819500920aca04ec0eb0a5a14ac007809d102601b405e41958036065218cc49f09d2167c18c431d8386001466a43198036070c0028265033605bc66a4195800a06540cd850084cb09942c384e504360acc02d805d01160234047864918960c9c1a8851509910a6e04d829b0ef10ace10d858700061d3a132c49f09d2167c24f84e90036070c00281af05e6163c3308619056608ec13242b38c920aca132c01b000a07cc1208a331346099418c42b39b361c2c34f87110dfa0acc386403b8f0e0c6c08580e1007633a218dc7870dfd09962a1876704ca33b218cc1e50e9e12dc085813d05b60e44632430d835e0a8e0eb850084fb0bcc4f589d504fa271a113c1c30576163c330862f05e6356c19f40dd857603720f8c1c3000a0aec2c786690c52199c2d286610c1218bc11381f10e9a356c4d941f183e226a418682a280ab01541ad809c862b0bcc1e8416f85e605ba0f6c01b032a00142358c7509160bcc0f642bb85e60aea048c059011a023c048808286070e14378818e860308340ed866485d70d7c39042e983b60832048c09106910b8636a81990cda099a139c2730a110b3609c813b1abd057e68c856b02bd0b1632b8e2b08d50aae28b8d4b08560ed434041998a16098400c40e981d228c2018c50b0a1200c4062415f86be16d40cc815f08c5099e13385f4854707c41d289a8844f27344df8691135d069e11381a6854321e422289c6852b15c4623426784c20c220b0c5250a19025604a835f0cfe32ec2b58160820714940814263801a0dea129c2f7016d09363158d5a847f144c075423d906e142a10ac01b0d95084619d84b2840300543a74021867600820fcc5f709e105ee6c7817a82c3058433d83c283ef026c3a941f1936e27ac18d89c683db26cc19c89c283cf130c6f441e1835e070c0efccd505e60a8a0e8c2f303a1037666a82f303d9024600483770121033e0aa80dd021630f406741a585e606920ebc2f3129106be17981ae83a7350469484b7082507464a089b70d6226ca0e1c57d0af61cca0cac2f3032906fe0cd8579063a335207bc59f09dd002e00580f7031906ee13083d283731af46aa88ce835f1fcc4ce419b85e60dd20c5c35f0b6a0a5428183930ebd061e28c83991af905de2d4818e82a3245c1a78639123505361ff81ba808331bc02041438faa1afc3eb412785422fea092c1eb058d046617b87da80f7021c0c6802700f504261558798813f15f404f40ff803600f402b80810589)))) (q (q (ReplayFast.packedGroup 6 0x2c24f8049007901ce0f28700809303b46af81c100ea05dc2d082b903e637140f283d307720b34049817b04d203346e5403d801607940f980ed0f5a127c1a3400b8016001c01e8a8d01da01242e28a8701da132c2b884350cba04dc33786330c4a185c3108c5106aa01c41f783f5017501c600d849f066e06a41bd810f03b6143c06440498036127c69480a10aca040c19b81a90aee161c30f8a8d019218b461c863b00fa05741e280a50b7900f6003801b01da15c424f8959023e01cc2e2865d0cde18cc30b8621007a2ae45818b1d05ce107c189831702920c2c52a403d893e006c01e83c70c2e001c08f8073026e1a042e2845d01da012408980870292107c57d8ccb06260cac3d782450529012624f801b007a055454d848b134e28f41f1827e807b03b413183ec806329444f180c11651002e02480ed0036001c2b8849f001600f4038801102460fbc1fa896b12ce17b40184071807a15c4035c96b12ce25a44ab8435030500f60768d2901420cdc4ab896b12ce129c66286f2806325a421a866b1749002e07680490036127c053845d00160044089803d0ad60f1c09185a1006201c403581bb0b7d00c60c78385038a151c018412381da0cf41338301063e0d741bc817a807b03b400d83ed0d7606a42d081bb060208dc22f8379057a048a005c0070092029c09583c70ad2006c076849f007a0fbc005821708ea04c40d1818882ab15ac2b4821b18861c4c14d87d0807b17142b58569066e00f4253847509fa18b4189810d1872166c193829b07c5002e6ff800b0f0d050e1e3856b067a0dec01e830103b611d427e835d0a161efc26a412b803603b424f83ed0d760cdc0d4837b0b8a31d4253801703b618b461c81430ffe04aa0a1c4df0a16144c1c5412b8e5610d452886f315f5048e02286c08223048c2b640a781da012400d8007093e34a41e280a1066e0cf40958163028600640ed86d10aca04442538577014e18b4340863b02aa05762cb859b062e17e203ec07d14b905561e285bd014a149a0a1c10b02ad04464d189fb0bc60442095c0ed000e01246948337078a0db41e6801b044a127c16a8565020606a41bd84a70aee161c30f82170c5a13a4297871b17f230e431d8c070426172c2cb85bd18ea10540b6844908a202945894123893600ea024c007003615c424f811f0b8a01cc23585590916012454d411f81da098c694404985921c4a003c00700120054024849f0412001c00d86ee8223146c2824103927a0ba203fc5710589001e003812300fd037617c82f70faa050c21e87d881870a0406181b0814f18bc2b08a23094d01fe0038de480d3006c2f4400780d2006c03f8007003b0bdc30a40078af2001466a807f00d2327c00d82f7003a15e4002858f0cc218bc003849f1aea28cc2518489014e0374236885a814f37340ce861e80ff3264034c0690a7d01ee179807f12861ac4233406980d201ec0038049000a066c6d286610cce169424f82f30b3e097412b82a7186604dc2c883a3084a0bac4d1406980f601a4002819b0386163c33082f3132e267421e81368143057c00840698b0e086c2d084e504de00140cd806880f714fc050859f014e070c00281af0b1e198408f857100f60cdc0ae81af014e070c0038049000a127c69480f1041a28cc0ed86d10ded029e050811f000e00142b885870436139400180a7022205541fa8da502ba1982050c53f0092047c003810308161c0410b814702d6001c205870103b6077417989a5031a04ac19b80a082570fa423a8313036e2682050c40b0092001c0c280a105b611d4285850f06ba04ac1f4850302e60e34243418d80920fbc1f5833708ea0616050850b0a1e0d74336416b881601246a0833703b61b44050c2f3134a097415380a0828f102c3808217002e161c08887130e0e0554140829b021a27cc00781db048205ac0a381cb047a05be63e832682d7102c107812b06fa32f424341038206047c00385870436000c0aa81af000a0bcc37d8cd50afa16220aac3c502aa1a3425b4155878a1aec3ff411f800a05540b5811e8083010425d411f8b3e06bc322857d0b1e1984317811f01da0bcc17b8501094e10d419b834082d7001c0aa800502c60bcc2cf81af0386163c330816b05e6167c07683371a5226744cd8435026d05ae2c786610bde18bc18884c70942268c4f3848919aa10d44ee83c50d16345c30f84a5131d058e2c3821b09ca20240878003093208ba0aac53f0092001c2d080b781da102c0e38729064a1dac38083ef0ad601140b5818f0ba60044130850e800f00140038155193e02da0aac00702aa00140cd870282ab0654003c49f000e102c0aa80f30b860fba0aac0070092045624f820700c6102c13183e907de350425b81d903b611d427e8373021a092c2cf83e90ad615a404184e919b6090a041c29b064d018e0e380ed030a0c92003cc99000e00140d7806303860a8c076858f00f60cdc69481de80c70124002849f0b0e081c2b284e500c6020a03dc6610c5e129a003c103000a012418680ed035e161c24f82070aca086c001808700f6001c3898281092e0c4c183867910120e7414e81f8820700140e181af0206163a024c115009104b6046808b002618fc10281910b0e065a024c0490247006c27b40b78036127c17b80b70dd631d208ac04905a603cc64f801b000a) (q (ReplayFast.packedGroup 6 0xc362849f088a00fc007889d038e004407484970606133c0cc403f8886299a01dc443067231d2018c0330b3e00c2012c49f004900c6018801b000e15c401d89a7147a2a6c5508317059615fc24585190392365c340862f0b760f3c3dc40318066167c2c3821b000600cc018800b0036001c2b88a75007e132c51e89a715020c5c1658581077a010c6cb85831899010e2228443113a299c0e3807501d2177c32d403f800e002c019803114ea086c2c38571147a2a0455083170b0200fc6cb85130a2e03ac54f403f9502160410d8587088a110c44e8a6700ea0aac11d809d153d00c6019859f0036001c01889a6807b006c4d34031800e127c018847b154228f41f18a9b12b20c5c28c803c8063001c540800700162a8453a8a3d000e160410d858712b20c5c0218a9f007e132c0184043859615c41ea8d84807f0c5c2a7803d047e2a7a01ec64d113100ce00580070ae21134019803b8016001c53a4033951a2a0421e80268063125c23440298c5a18bc61c864f030d009e2c084510a621dd200fc571009d005e28c8032801b197433785a51872061a005c00b0b3e002c00b800d081601ca006c0070016005c159849f00de11ec006840b0ae237041f78085066e17c454d40178016001c013849f002e051c2058701042e007c07080d1003611ec27481db03ba00a41218045026a092c04a82db09fa0cdc18984a70eda18b42e8803b00fe00c404d8099092a1b4c0b74031862619b438f850b02d21c6c1b5803117a61064612403b86b6029c336871b0c3500a62058701002e085c24f814709d2077423d801f053e156c01481e718d60b0c147847501360a241f484650e360cdc6158d6d086100a614f849f08f6102c0538d410e360cdc6b68aa0804f002c00d8114803f102c1f78dc101a6005c00d849f003e1c040a3847b09d2085c27e847503b604344f983130eda009c12185e5005214bc38d8b8f180e09b460a40298ad6035c0a1402781a615ac1468cdb092a31f200fc49f003d009623d8c74803f102c0504017816e018a005c01f00160036070874e8017007c0128027003e1684159800d06a6002c00d80070572127c19e80290076005c1e384fb093a1c0422e84850b8a15b41fa803f007a15dc00385710cde19d461c86290e5611c41d18d230aa100f62a5854307020e84036871f02b500ee10080188053001c013800d003e0acc0058571005212142e28a9b02022a7a014c33d066e007c005801b000e0f140f2852119d205242b880c90c5a18cc61c85d10cba0124154874a804f003400f85a10572002c003849f004a0cf4014802708ba17140f280190f0e00ec674803d02ce0b5c0d08416805332ec12d8d150f1e06ac036802902c1009e1e280270175003600f82b30016001c2b88991001a197433786411872017c6948a9b008601862108a9e80bf2644033400d803e168400580070572003469481f30086096c187878f13e602ac647813c808715c4540889d150e08e451e400d893e0e9c00681f30031009601283ec804f159c0884025878e1d3a00fc0610016006c003857101261684012845d090a009c06880f1003e19743198043007e02bc19b8c75099601c2021c4850ae219bc61c86570bd6171402482d10e2a15742fc876e803f009c07080f101a2001c2d080610016024c012877d0086066429184b7090a006c10b801f00ca03640228243099601fa021c0270efa038407880250b42001c0058019042e010c23a84fd03b61efc08685be8087038407880190efa04442bb8217003612140ed850b0a2615242a182430496010c16d4027800e1684030800b012600942e2848508ba006c2b880270cde19d461c86290e56017c01f806707de0df41fa8cf680cf15c432e863300f1017e2b884850cea18a43378c390cba169c31985c500fa01ac6bb833707de15341fa805f08e60cbc13a40278b4201840058025004e019c0438569078e1e1c362816518fd021e013800b004a006c1f681a9000e121400d849f0ada15dc1bd81db0a16144c021830880cf0cf435d85690ad61b1403283b300ce0e12032c2370a4a097c0628508804f00942d08061000e002c01380650ad61e1c10b81db08ea13f4048850a80cb006c013849f07d604442b3857700ca085c1064065890a117401e801902d2076c28585130a92150c1218045027604cc2df81b500870c4c2b88d96807b042c0bc8ce8804f010c19e86bb0ad6009c1c2854b0a8e0ad45b7850a804b01842d080070016024c05280f1004a019401e85710036197431980e101e203441e28521042e01e46a0812f027201fc16d84cb056a04fa03cc337019101961e2877d0175009607883c5003601944f880870ace02ec012803d091a0f14283874b06aa0b2c1248079111102961e285a100c2001c0058093003615c424f8d290d760cdc0528567017600f406a806513e200943a580c11aed00f600d84fb0b6200641568217003e00f433984290ebd030631685d10596092417f40bb9a1a16d430f8d17055a06b43c040a78efa062a052c01b0ac9024e00d85a109ca202404983ed0352043a050c01b04c60fba03fc5710cba18cc6ad807f13f5024e07080f109ca154a030c007001626442b8866f187219742d38a8d1502299c44e8959199601841958274810f006c24f8564809327b44eb86f3132500f61e282868017) (ReplayFast.packedGroup 6 0x2c19d841303d207ec25b87ac801f138c0a240078b0e001a005c0b3059d001e248821b0f9e052a001c49f000e000c024800b002a016c004801300ae017404680510dc60824169800f0b0e30dc3db863f05ea0b7434d88c9193e03cc22980ff07061dc2007c0490016005400180070c921b8c028808d0116017400987b1044618fc110851508ea00ec3618637072e1eec3db87311191002e0248025050a007c012800b0092000c003859f093e1b3c64f858719320b4c0348719076e00a4140812f021a00dc0ee858705ba020c0ed8c7f1362109c007848680531dc424f82930f1631d200fc049004a0a140248025193e002c001800700d603bc07980b503ba00a424f8cc10b3e127c23084eb02120b04018818b003e142c20d83730cda11ac032848b14b500c63b88c7508d6122c6de4025804a161c0248003093e00cc1698125006100ce01a80250016000c003803f008200cc03e8007080a01242c3840705be0c4c16981fd00ce00e40688003030212e4021806d03c60e1a021c59f00de136c0268043106501060248077007f0124001849f007e0502019c7df0066217a01fc0250092000c24f82d300ce03ec6734035804a161c02484970a52087c1a68049004a161c24b8529043e15b41bf838905a500a624f859f08c200d2012c49f0006012401282d30016001c2cf806f08c200a4227859f09d603d467382c1007d00960058003093e009417680070006167c037871b0052179c03e403589d60424160805e804b000c027806b00160124001804103d600942b3859f009207ac0018035000e127c03784eb0052011420382db06260bd42ea404d8252120c23f404583d600d40fe80e7009a08b413b8458808301ac00580490006001c24f859f00de0104014c029126d01062cf82c109d600ac673803f842a08b2019c92507522472005c04900160a140198049001607ac0fe82d301a2000c003806700721a14207855700e600fc11a823316da09ec5a58125039e101c1eb8b5b02422d640b887ca807f001c024800b05a607ac0198685081e155c16381cf080e031c08e81bd17cd00ce02482d301a2000c0038033007e03cc03984d105f62cd401e8aee807f012416980d10006001c03c803f0eca01ca01fc07900a500ce02482d301a2001c0198c9f01e6180402a40338066012416980d1000e000c03a40338006012400580070eca00cc020892d10be00fc49288c9008a24e2019c033008301c4020406d85ea2062020c2f50b8e11aa005c0490016010426585a10006001c24f806d0b0e1b3c04282d3076e01a406880ef09fa064c03980470a9208b2042c00b19320122005c00b008101fe17a881680f3134403c400b800e000c024849f010a1d94169803101a2161c03984d1001601fa042c003093e1b3c003804900a601c4268807f0b0e17840d8407f8ae20bec59a884907fe009a036c0030082013e24f82ec8083001c024804f193e16842b88c990c02232403f804105a61c6406881db18fe139c0a480fc8083161c0038601000604dc340804100d901fe024804f193e001c64c860105a6034402a407d85ea212a03cc2f51091013e0248003000e127c027876505a600c4068858700eb01cc02a800b85ea002a039c92d123a00f4492404f800e0124001805300e2127c16986cf0056339c09b86250b82013a038c2f50d25014e1278571125a00fc0298775124900ce127892d007e00cc02989250a8223e2037c93b05ea213202fc52f00bd01b603e872680d70b4c02440678b0e030a032cc0d17fa0bf45e68d4d0b72025c04c87f5092a14d402fc71b182901562b8846b0cae157c245860b15de067c1ec404f8362161c4248b3511a205345874049800e269c1778003000e2432022c25b19760a0c1898689199500fe496844110bd00f66a9832d052100ee26d8519049a19440d3853c806715fc2c08922805300a46ad403185a603d40718ce70361009601282a5148e06c2012c2df05ba16b4366401f81120d741d5875e8023160422b84370edd000e00d80030609002e41f843d104d000e00180070eb5000e019859f0066000c24f847b006200440058007003e009405e804904b632ec0ea831f0e3e003c1ae86ae803f29d400f84450886227453381c700ea1c12008c0330b3e000c01880330016001c008849f08f615c4550895906de2a6a012c49f05260092008c00714ea127c23d803b088a299c00f889d038e00440748159019e0d84170401f94ea10dc54340038066167c018801f03ca1c4c18f83130b0e086c00186c50066002c00d800714ea00f402280bd013a003c01f89a7093e15c432b860b009208a444e80db009e0cdc550837d06aa11ba027c3dd015a0eec02a40498ae219741788a9e808b00cc003849f00160a4c2c3821b0d8a000c389831f14ea00f42b88c750996197431983e5092e19fc63784c4807b0794222803d001e00fc44e40438b020aaa01fc1c701d20d9201ec5dd0ee205641718d15020e31bc05f401f8066167c0188713062600cc00580070ae2127c53a803f007a010c3378c39003e2a845408581174a352c6648a87008a08a200fc49f0ae2195c30585eb0526007c1fa879b01a2036c44e81c70b55010e189857100862a042c08ba5119233245438a9f008b112c1e14043893e0a4c63a403f800e002c0198587043600c43898a75063e))) (q (q (ReplayFast.packedGroup 5 0x1fc486401f8002001c00b81ef0d0900562cf84ef0582042462b801e801f001c00081ef002e07fc1018021001e02d400280d10036101c0f184110d963694330860901ba167c16084ef002a046c60887dd054e1f32007c001000e005c0f78203004207fc05a80d10036101c20886cb004a167c0074021803603cc108802101ee104a012c073039e1014090883f007a20ca009c58f0cbe30e433385a50cc2006c0a8846d00262172011c4ef0582042400fc21d00bd003e27781e30582042410e8c10800f000400d800f002e034400380198b3e0062008c933000a004200cc00300320bdc5858ae9007a2cca00cc921125200f448a401785a60002003c001001a006c001846105a60344079801105ee000416980f3005a006c2308003119a2cec59f800715d10056608823116e900464908859126624542228362801f000464c800d8036000c005c00b12660bd4422400b85f20462000c0010fc9001e222800c800300040fa80030a390006003853f0002167c00a8007002e0004182800b0022066c0028da50cce169400781c30032335422181d0802f001c0008305002a002c008819b001e006418e8017004a007c4d18005039a1ae412b401f85e6001a00bc437033600146d2865f1872199c2d282f313c2061c4ee40118022018a005c015060a001c0028001001607ec0f480b1037d002e00a8305000e0014000800f001600640cd8da50cce1694330870308da0c5400b801305e60a82009c1b90656004a00cc19b000a369433385a500f5002e205800a802b005400340138a7a164428c88ce802303b419d817e800f1f9400c801f000e269c011801f15422a6c54084810b022564009802714ea299c28c84430022365c5438313062e173c51e40278ee229d444e8a670b2614646cb85c9065a05f2009c9590b0212040138a750a320ef40088a87004a07a414b8a9f091e28f40a98012804f160453a889d0a32111423680110cde365c3408a870c760c5c00b806114790096249835f0c3e09cc0fb8df916dd008e000859f134e000400f83050816002c0318575097d00662cf8000802f124c0c54013947a1b7c54f40018fca004c00082f31339004e00b8001000a15bc0d783051b4a19842fd843d00261c2200bc001002b000c3924001951a269c00b8003152a00641828003152a2a042ba8001004e0fd400a844c803310d421e843f0031005e00f8aa1134e15d400b800f1535005e5408247002e10d421e801994ce2a1c00c8a74803f000c54a4019867607a40e9401583d207ec00c8787096e042c0118ce88027001400981d703d207ec076878707da052c25581a90216055c08781e08027) (ReplayFast.packedGroup 4 0x1be408283bb01f236cc04f400b85ee1b5a004c2bf00b61b8c39c86f500160c5c09340058022001c00d8001001202040258005193e000c007800d03fe0afc128863f00a2023c046808b00ba01646ea853705ba11d42bb843300262e4c08b801505ee185466a401580ba016c371822b0f6d004e047801b011602040468dd50012012c15f864900a213bc011822d0c2a004a008c007003600040018005001a07fc1288010801f001c0018001003600340028c9f03fe0afc31f86e5001e001c00081ff04a20014008cc9f0c92366c0d98356801f147c206814e801b1b6417b87aa801718143db40078e920002002c001000a006c096400581ca000600285870016124400080070b2a00bc0f787a701961be2005c0070002000c00d800b002e03440798018800f000400680170152001a006c0050b0e001c248801700ce087c006802b0f4e1be43c884ac801b0004002801700ce001c10f86850f6a031a003c00d00020a1400180010036003400b80f301a2327c00882c1000a13c403480070501003600180010036002a002c001000a327c3da800c800f011c11640058002003c00f8007000a006c00e82530e05001e000800703fe006c0128015000e000410180170036003c00f802101be1fbc2558174804b005c00f80d1151a2a0401e8a748043)) (q (ReplayFast.packedGroup 1 0xe00189a6800f243400080a2800b006c000884e80070b94000c001000e006c324863f0006003412881ff0012002c028805d00b20044002801d0f52) (ReplayFast.packedGroup 0 0x400180b9000a000e001801b000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24552 : (runProg 6 (evenMask 217) (s24552,get4 s24552 0) p24552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h63 h64 h82 h89 h94 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z909 82),(R Z5415 u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z2252,Z7663,Z2252,Z2252⟩,Z3675⟩,⟨⟨(R u71 Z318 71),Z4959,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5678 u36 36) u100 100) u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u128 Z2497 128),Z3882⟩,⟨⟨Z490,(R (R Z5130 u36 36) u100 100),Z490,Z490⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5798 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2757,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨Z680,Z5321,Z680,Z680⟩,⟨(R (R Z1974 u110 110) u118 118),Z6934,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4863,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z964,Z5467,Z964,Z964⟩,⟨(R Z2319 u61 61),Z7827,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3756⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1193 32),(R (R (R Z5705 u36 36) u100 100) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2581 u54 54),Z4068⟩,⟨⟨(R u28 Z560 28),(R Z5159 u107 107),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1591,Z5824,Z1591,Z1591⟩,Z2852,(R Z4306 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5358 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2024,Z7076,Z2024,Z2024⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z4666 u124 124)⟩⟩,⟨⟨⟨Z162,Z4889,Z162,Z162⟩,⟨(R u82 Z1012 82),Z5543,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u62 Z2364 62),Z3806⟩,⟨⟨(R u1 Z398 1),(R Z5034 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R Z5750 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2661,(R Z4114 u124 124)⟩,⟨⟨(R Z595 u92 92),Z5197,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1758,(R Z5864 u124 124),Z1758,Z1758⟩,(R (R Z2904 u54 54) u64 64),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨Z785,Z5376,Z785,Z785⟩,⟨(R u57 Z2095 57),Z7287,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3452,Z4736⟩⟩,⟨⟨⟨Z267,Z4923,Z267,Z267⟩,⟨Z1067,(R (R Z5653 u36 36) u100 100),Z1067,Z1067⟩,(R Z2451 u127 127),Z3859⟩,⟨⟨Z470,(R Z5079 u107 107),Z470,Z470⟩,⟨(R (R Z1391 u89 89) u92 92),Z5770,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2693,(R Z4182 u124 124)⟩,⟨⟨Z644,Z5272,Z644,Z644⟩,⟨Z1911,Z6807,Z1911,Z1911⟩,(R u57 Z2946 57),Z4532⟩,⟨⟨(R u65 Z853 65),Z5394,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2164,Z7464,Z2164,Z2164⟩,Z3534,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z913 82),(R (R Z5444 u36 36) u100 100),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z2261,Z7701,Z2261,Z2261⟩,Z3708⟩,⟨⟨(R u71 Z322 71),Z4973,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5687 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2507,Z3886⟩,⟨⟨Z520,(R (R Z5134 u36 36) u100 100),Z520,Z520⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5804 u107 107),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R (R Z2766 u118 118) u125 125),(R Z4277 u107 107)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5330,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u7 Z1993 7),Z6976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4868 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R (R Z5479 u107 107) u124 124),Z976,Z976⟩,⟨Z2336,Z7850,Z2336,Z2336⟩,Z3762⟩,⟨⟨(R u71 Z361 71),(R Z5010 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,Z5712,Z1198,Z1198⟩,(R u82 Z2596 82),Z4082⟩,⟨⟨(R u28 Z566 28),Z5172,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5833 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2858,Z4330⟩,⟨⟨(R u71 Z742 71),Z5363,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2053 u36 36),Z7080,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3357,Z4684⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4896 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1032,Z5548,Z1032,Z1032⟩,Z2370,Z3824⟩,⟨⟨(R u65 Z424 65),Z5042,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5756 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2665,Z4128⟩,⟨⟨Z599,Z5202,Z599,Z599⟩,⟨(R (R Z1762 u97 97) u100 100),Z6481,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,(R u128 Z2913 128),(R (R Z4486 u36 36) u100 100)⟩,⟨⟨Z799,(R Z5380 u124 124),Z799,Z799⟩,⟨(R u121 Z2128 121),Z7304,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3458,Z4745⟩⟩,⟨⟨⟨Z287,Z4941,Z287,Z287⟩,⟨Z1075,(R (R (R Z5663 u36 36) u100 100) u107 107),Z1075,Z1075⟩,Z2459,Z3863⟩,⟨⟨Z477,Z5084,Z477,Z477⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5777 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2713 u100 100) u124 124),Z4192⟩,⟨⟨Z650,(R Z5290 u124 124),Z650,Z650⟩,⟨(R Z1922 u97 97),Z6818,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u121 Z2956 121),(R Z4556 u107 107)⟩,⟨⟨(R u82 Z894 82),Z5399,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7487,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3564,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4844 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5448 u36 36) u100 100),Z917,Z917⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7728,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3716⟩,⟨⟨(R u71 Z327 71),(R (R Z4992 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5694 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),Z3988⟩,⟨⟨(R Z541 u107 107),Z5149,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5811 u107 107),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R Z2771 u125 125),Z4288⟩,⟨⟨(R u7 Z707 7),Z5336,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2012 71),Z7038,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3189 62),(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4873 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z987 28),(R Z5492 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2345 u110 110) u125 125),Z3778⟩,⟨⟨(R u71 Z365 71),Z5016,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1209,Z5725,Z1209,Z1209⟩,Z2620,Z4096⟩,⟨⟨Z579,Z5180,Z579,Z579⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5840,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R Z2873 u127 127),Z4392⟩,⟨⟨(R u71 Z749 71),Z5367,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2071,Z7167,Z2071,Z2071⟩,Z3382,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4910,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5564 u124 124),Z1049,Z1049⟩,(R u63 Z2407 63),Z3828⟩,⟨⟨Z440,(R Z5049 u124 124),Z440,Z440⟩,⟨(R (R Z1313 u18 18) u30 30),Z5761,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,Z2670,Z4148⟩,⟨⟨Z628,Z5212,Z628,Z628⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z6744,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,(R Z2927 u118 118),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R Z808 u96 96),(R Z5385 u107 107),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z2145,Z7392,Z2145,Z2145⟩,Z3519,Z4753⟩⟩,⟨⟨⟨Z291,Z4945,Z291,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5668 u36 36) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2475 u64 64),Z3874⟩,⟨⟨Z481,(R Z5100 u124 124),Z481,Z481⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5783,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2718 u100 100) u124 124),Z4224⟩,⟨⟨Z654,(R Z5308 u124 124),Z654,Z654⟩,⟨(R Z1948 u54 54),Z6838,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u62 (R u57 Z2970 57) 62),Z4568⟩,⟨⟨(R u82 Z901 82),Z5404,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z2210,Z7586,Z2210,Z2210⟩,Z3595,Z4796⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4857 u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z948,(R (R (R Z5452 u36 36) u100 100) u124 124),Z948,Z948⟩,⟨Z2304,Z7792,Z2304,Z2304⟩,Z3735⟩,⟨⟨(R u71 Z331 71),(R (R Z4998 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5699 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2548 121),(R Z4042 u124 124)⟩,⟨⟨(R u28 Z552 28),Z5153,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5818,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u63 Z2830 63),Z4298⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2019 71),Z7069,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4636⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z999 82),(R (R Z5526 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u62 Z2356 62),Z3784⟩,⟨⟨(R u71 Z369 71),(R Z5025 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1221,(R Z5736 u124 124),Z1221,Z1221⟩,Z2643,Z4106⟩,⟨⟨Z587,(R Z5188 u124 124),Z587,Z587⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,Z2878,(R Z4416 u124 124)⟩,⟨⟨(R u32 Z770 32),(R Z5371 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z2081 u100 100),Z7198,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3427,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4915,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5575 u124 124),Z1056,Z1056⟩,Z2429,Z3835⟩,⟨⟨Z458,(R (R Z5061 u36 36) u100 100),Z458,Z458⟩,⟨Z1386,Z5765,Z1386,Z1386⟩,Z2677,Z4168⟩,⟨⟨Z635,(R (R (R Z5256 u36 36) u100 100) u124 124),Z635,Z635⟩,⟨Z1894,Z6775,Z1894,Z1894⟩,(R u57 Z2939 57),(R (R (R Z4506 u36 36) u100 100) u124 124)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5390,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2159,Z7441,Z2159,Z2159⟩,Z3527,Z4761⟩⟩,⟨⟨⟨Z295,Z4949,Z295,Z295⟩,⟨(R u82 Z1108 82),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u128 Z2486 128),Z3878⟩,⟨⟨Z485,(R Z5113 u124 124),Z485,Z485⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5791 u107 107),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R (R Z2741 u54 54) u61 61),Z4254⟩,⟨⟨(R Z676 u30 30),Z5317,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,(R u63 (R u57 Z3019 57) 63),Z4578⟩,⟨⟨(R u82 Z905 82),Z5409,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2245,Z7632,Z2245,Z2245⟩,Z3619,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4817 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z910 82),(R (R Z5419 u36 36) u100 100),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2254,Z7682,Z2254,Z2254⟩,Z3677⟩,⟨⟨(R u71 Z319 71),Z4960,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5680 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u128 Z2499 128),Z3883⟩,⟨⟨Z491,(R (R Z5131 u36 36) u100 100),Z491,Z491⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5800 u107 107) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2758,Z4269⟩,⟨⟨Z683,Z5323,Z683,Z683⟩,⟨(R (R Z1975 u110 110) u118 118),Z6940,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z966,Z5469,Z966,Z966⟩,⟨(R Z2320 u61 61),Z7837,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3758⟩,⟨⟨(R u7 Z337 7),Z5006,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1194,Z5709,Z1194,Z1194⟩,(R (R Z2582 u18 18) u54 54),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R u28 Z562 28),(R Z5160 u107 107),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5826 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2854,(R Z4308 u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z5359 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2030,Z7077,Z2030,Z2030⟩,Z3326,(R Z4668 u124 124)⟩⟩,⟨⟨⟨Z181,Z4891,Z181,Z181⟩,⟨(R Z1021 u92 92),Z5545,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u62 Z2365 62),Z3808⟩,⟨⟨(R u65 Z415 65),Z5036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5753 u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2662,(R Z4116 u124 124)⟩,⟨⟨(R Z596 u92 92),Z5198,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z5866 u124 124),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u128 Z2909 128),(R (R (R Z4480 u36 36) u100 100) u107 107)⟩,⟨⟨Z788,Z5377,Z788,Z788⟩,⟨(R u57 Z2099 57),Z7288,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3454,(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,(R Z4935 u124 124),Z268,Z268⟩,⟨Z1070,(R (R Z5655 u36 36) u100 100),Z1070,Z1070⟩,(R (R Z2452 u107 107) u127 127),Z3860⟩,⟨⟨Z472,Z5080,Z472,Z472⟩,⟨(R Z1393 u89 89),(R Z5772 u124 124),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2696,(R Z4184 u124 124)⟩,⟨⟨Z646,Z5274,Z646,Z646⟩,⟨(R Z1919 u97 97),Z6812,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u57 Z2947 57),Z4540⟩,⟨⟨(R u65 Z856 65),(R Z5395 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2166,Z7465,Z2166,Z2166⟩,Z3545,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4841 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z914 82),(R (R (R Z5445 u36 36) u100 100) u107 107),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z2281,Z7702,Z2281,Z2281⟩,Z3710⟩,⟨⟨(R u71 Z324 71),Z4974,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5689 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2509 57),Z3974⟩,⟨⟨Z522,(R (R Z5135 u36 36) u100 100),Z522,Z522⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5805 u107 107) u124 124),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R (R Z2767 u118 118) u125 125),(R Z4280 u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5333,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u7 Z1996 7),Z7031,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u28 Z3081 28),(R Z4606 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4869 u107 107),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u28 Z978 28),Z5482,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2339,Z7852,Z2339,Z2339⟩,Z3763⟩,⟨⟨(R u71 Z362 71),Z5013,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1200 32),Z5714,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u82 Z2602 82),Z4084⟩,⟨⟨Z573,Z5174,Z573,Z573⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5835 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2863,(R Z4362 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5364 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2058,Z7081,Z2058,Z2058⟩,Z3372,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4899 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1044,(R Z5549 u124 124),Z1044,Z1044⟩,Z2401,Z3825⟩,⟨⟨(R u65 Z428 65),Z5044,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5757 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2666,Z4136⟩,⟨⟨Z609,Z5203,Z609,Z609⟩,⟨(R Z1763 u97 97),Z6727,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u128 Z2921 128),(R (R Z4488 u36 36) u100 100)⟩,⟨⟨Z802,(R Z5382 u107 107),Z802,Z802⟩,⟨(R (R Z2131 u97 97) u107 107),Z7334,(R (R Z2131 u97 97) u107 107),(R (R Z2131 u97 97) u107 107)⟩,Z3500,(R Z4749 u124 124)⟩⟩,⟨⟨⟨Z288,Z4942,Z288,Z288⟩,⟨Z1076,(R (R Z5664 u36 36) u100 100),Z1076,Z1076⟩,Z2461,Z3866⟩,⟨⟨Z478,Z5085,Z478,Z478⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5779,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R Z2714 u124 124),Z4200⟩,⟨⟨Z651,(R Z5296 u124 124),Z651,Z651⟩,⟨(R Z1923 u97 97),Z6833,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u121 Z2961 121),Z4562⟩,⟨⟨(R u82 Z895 82),Z5400,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7488,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3566,(R (R Z4787 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4845 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R (R Z5449 u36 36) u100 100),Z938,Z938⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z7730,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3719⟩,⟨⟨(R u71 Z328 71),(R (R Z4994 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5695 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2538 121),(R (R Z4002 u36 36) u100 100)⟩,⟨⟨(R Z545 u107 107),Z5150,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,(R (R Z5812 u107 107) u124 124),Z1553,Z1553⟩,Z2825,Z4290⟩,⟨⟨(R u7 Z713 7),(R Z5338 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2013 71),Z7056,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4874 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z988 28),(R Z5497 u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z2346 u110 110) u125 125),Z3780⟩,⟨⟨(R u71 Z366 71),Z5017,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5726,Z1212,Z1212⟩,Z2623,Z4098⟩,⟨⟨Z581,(R Z5181 u124 124),Z581,Z581⟩,⟨(R u1 Z1663 1),(R Z5841 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2875 u127 127),Z4400⟩,⟨⟨(R u71 Z751 71),Z5368,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2072,Z7171,Z2072,Z2072⟩,Z3384,Z4712⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4911,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z5568,Z1051,Z1051⟩,(R u63 Z2409 63),Z3829⟩,⟨⟨Z452,(R Z5052 u124 124),Z452,Z452⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z5762,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,Z2671,Z4152⟩,⟨⟨Z629,Z5225,Z629,Z629⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z6749,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,(R u57 Z2933 57),(R (R Z4496 u36 36) u100 100)⟩,⟨⟨(R Z809 u96 96),(R Z5386 u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2151,Z7397,Z2151,Z2151⟩,Z3522,(R (R Z4756 u36 36) u100 100)⟩⟩,⟨⟨⟨Z292,Z4946,Z292,Z292⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5669 u36 36) u100 100),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,(R Z2477 u64 64),Z3875⟩,⟨⟨Z482,(R (R Z5103 u36 36) u100 100),Z482,Z482⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5784 u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2719,Z4240⟩,⟨⟨Z657,(R Z5310 u124 124),Z657,Z657⟩,⟨(R Z1949 u54 54),Z6878,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u62 (R u57 Z2971 57) 62),Z4572⟩,⟨⟨(R u82 Z902 82),Z5405,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2212,Z7587,Z2212,Z2212⟩,Z3596,(R Z4797 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4859 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z952,Z5456,Z952,Z952⟩,⟨Z2310,Z7809,Z2310,Z2310⟩,Z3737⟩,⟨⟨(R u71 Z332 71),(R (R Z4999 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2551 121),(R Z4044 u124 124)⟩,⟨⟨(R u28 Z554 28),Z5154,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5819,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R u63 Z2836 63),Z4300⟩,⟨⟨(R u7 Z722 7),(R (R Z5355 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2021 71),Z7070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4881 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1000 82),(R (R Z5527 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u62 Z2358 62),Z3801⟩,⟨⟨(R u71 Z370 71),Z5029,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,(R Z5741 u124 124),Z1224,Z1224⟩,Z2646,Z4108⟩,⟨⟨Z590,(R Z5190 u124 124),Z590,Z590⟩,⟨Z1755,(R Z5855 u124 124),Z1755,Z1755⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨Z771,(R Z5373 u107 107),Z771,Z771⟩,⟨Z2083,Z7199,Z2083,Z2083⟩,Z3428,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4917,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z5579 u124 124),Z1058,Z1058⟩,Z2431,Z3837⟩,⟨⟨Z459,(R Z5071 u124 124),Z459,Z459⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5766 u124 124),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2679,Z4172⟩,⟨⟨Z637,(R Z5266 u124 124),Z637,Z637⟩,⟨Z1899,Z6789,Z1899,Z1899⟩,(R u57 Z2940 57),(R (R (R Z4508 u36 36) u100 100) u124 124)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5391,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2160,Z7457,Z2160,Z2160⟩,Z3528,Z4762⟩⟩,⟨⟨⟨Z296,(R Z4950 u124 124),Z296,Z296⟩,⟨(R u82 Z1114 82),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2487,Z3879⟩,⟨⟨Z486,(R (R Z5127 u36 36) u100 100),Z486,Z486⟩,⟨Z1447,(R (R Z5794 u107 107) u124 124),Z1447,Z1447⟩,(R (R Z2743 u54 54) u61 61),Z4255⟩,⟨⟨(R Z677 u30 30),(R Z5318 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1963,Z6900,Z1963,Z1963⟩,(R u57 Z3020 57),Z4580⟩,⟨⟨(R u82 Z906 82),(R Z5410 u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2246,Z7634,Z2246,Z2246⟩,Z3620,Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4838 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z911 82),(R Z5429 u124 124),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z2255,Z7683,Z2255,Z2255⟩,Z3689⟩,⟨⟨(R u71 Z320 71),Z4969,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5684 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u128 Z2500 128),Z3884⟩,⟨⟨Z493,(R (R Z5132 u36 36) u100 100),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5802 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2761,Z4274⟩,⟨⟨Z689,(R Z5325 u124 124),Z689,Z689⟩,⟨(R (R Z1976 u110 110) u118 118),Z6943,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3032 57),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4865,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R Z5471 u124 124),Z970,Z970⟩,⟨(R Z2321 u61 61),Z7842,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3759⟩,⟨⟨(R u7 Z338 7),Z5007,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1195,Z5710,Z1195,Z1195⟩,(R (R Z2585 u18 18) u54 54),(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R u28 Z563 28),(R (R Z5163 u107 107) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5828,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2855,(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u71 Z739 71),(R (R Z5360 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2044,Z7078,Z2044,Z2044⟩,Z3335,Z4676⟩⟩,⟨⟨⟨Z184,(R Z4892 u124 124),Z184,Z184⟩,⟨Z1023,Z5546,Z1023,Z1023⟩,(R u62 Z2367 62),Z3809⟩,⟨⟨(R u65 Z418 65),Z5038,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R Z5754 u107 107),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2663,Z4124⟩,⟨⟨(R Z597 u92 92),(R Z5199 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z5869 u124 124),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2911,(R (R Z4482 u36 36) u100 100)⟩,⟨⟨Z795,Z5378,Z795,Z795⟩,⟨(R u121 Z2115 121),Z7295,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3455,Z4741⟩⟩,⟨⟨⟨Z270,Z4937,Z270,Z270⟩,⟨Z1072,(R (R Z5660 u36 36) u100 100),Z1072,Z1072⟩,(R (R Z2453 u107 107) u127 127),Z3861⟩,⟨⟨Z473,Z5081,Z473,Z473⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5774,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2699,Z4189⟩,⟨⟨Z647,(R Z5275 u124 124),Z647,Z647⟩,⟨(R Z1920 u97 97),Z6816,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R (R u57 Z2948 57) u61 61),(R Z4546 u124 124)⟩,⟨⟨(R u82 Z891 82),Z5397,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z2171,Z7483,Z2171,Z2171⟩,Z3546,(R Z4775 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4842 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z915 82),(R (R Z5446 u36 36) u100 100),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7703,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3712⟩,⟨⟨(R u71 Z325 71),(R Z4977 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2512 57),Z3978⟩,⟨⟨Z525,(R (R (R Z5136 u36 36) u100 100) u124 124),Z525,Z525⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5807 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2769 u118 118) u125 125),Z4284⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5334,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u71 Z2007 71),Z7032,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u28 Z3091 28),(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4870 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z979 28),(R Z5486 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,(R (R Z2342 u110 110) u125 125),Z3775⟩,⟨⟨(R u71 Z363 71),Z5014,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1201,(R Z5715 u124 124),Z1201,Z1201⟩,(R (R Z2607 u118 118) u122 122),Z4092⟩,⟨⟨Z574,(R Z5176 u124 124),Z574,Z574⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5838,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2864,(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),Z5365,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2059,Z7163,Z2059,Z2059⟩,Z3376,Z4698⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4901 u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1046,(R (R Z5557 u107 107) u124 124),Z1046,Z1046⟩,Z2402,Z3826⟩,⟨⟨(R u65 Z431 65),(R Z5045 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5758 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2667,(R (R Z4142 u36 36) u100 100)⟩,⟨⟨Z620,Z5204,Z620,Z620⟩,⟨Z1765,Z6731,Z1765,Z1765⟩,(R u128 Z2922 128),(R (R Z4490 u36 36) u100 100)⟩,⟨⟨(R Z805 u96 96),(R Z5383 u107 107),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z2136,Z7351,Z2136,Z2136⟩,Z3505,Z4751⟩⟩,⟨⟨⟨Z289,(R Z4943 u107 107),Z289,Z289⟩,⟨Z1079,(R (R Z5665 u36 36) u100 100),Z1079,Z1079⟩,Z2463,Z3868⟩,⟨⟨Z479,(R Z5086 u124 124),Z479,Z479⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5780,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2716 u100 100) u124 124),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨Z652,(R Z5301 u124 124),Z652,Z652⟩,⟨Z1924,Z6835,Z1924,Z1924⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4564⟩,⟨⟨(R u82 Z897 82),(R Z5401 u124 124),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7567,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3589,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4846 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,(R (R Z5450 u36 36) u100 100),Z940,Z940⟩,⟨Z2295,Z7732,Z2295,Z2295⟩,Z3722⟩,⟨⟨(R u71 Z329 71),(R (R Z4995 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5696 u36 36) u100 100) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2542 121),(R (R Z4004 u36 36) u100 100)⟩,⟨⟨Z546,Z5151,Z546,Z546⟩,⟨(R u32 Z1554 32),(R (R Z5814 u107 107) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2826,Z4292⟩,⟨⟨(R u7 Z716 7),(R (R Z5352 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),Z7062,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63),Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z990 28),(R Z5504 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u62 Z2351 62),Z3782⟩,⟨⟨(R u71 Z367 71),Z5018,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z5727,Z1215,Z1215⟩,Z2632,Z4100⟩,⟨⟨Z583,Z5184,Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5845 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2876 u127 127),Z4404⟩,⟨⟨Z754,Z5369,Z754,Z754⟩,⟨(R Z2078 u100 100),Z7179,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3388,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4913,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z5570 u124 124),Z1053,Z1053⟩,(R u63 Z2411 63),Z3830⟩,⟨⟨Z453,(R Z5054 u124 124),Z453,Z453⟩,⟨Z1341,Z5763,Z1341,Z1341⟩,Z2673,(R Z4154 u107 107)⟩,⟨⟨Z631,Z5229,Z631,Z631⟩,⟨Z1871,Z6760,Z1871,Z1871⟩,(R u57 Z2935 57),(R (R Z4500 u36 36) u100 100)⟩,⟨⟨(R Z810 u96 96),(R Z5387 u107 107),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2154,Z7419,Z2154,Z2154⟩,Z3524,Z4758⟩⟩,⟨⟨⟨Z293,Z4947,Z293,Z293⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z5670 u36 36) u100 100) u124 124),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,(R Z2478 u64 64),Z3876⟩,⟨⟨Z483,Z5105,Z483,Z483⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5786 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2735,(R Z4248 u124 124)⟩,⟨⟨Z663,(R (R Z5315 u36 36) u100 100),Z663,Z663⟩,⟨Z1951,Z6879,Z1951,Z1951⟩,(R u62 (R u57 Z2972 57) 62),Z4574⟩,⟨⟨(R u82 Z903 82),(R Z5406 u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2242,Z7627,Z2242,Z2242⟩,Z3613,(R (R Z4801 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z5462 u124 124),Z954,Z954⟩,⟨(R Z2316 u61 61),Z7812,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3739⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1177,(R (R Z5702 u36 36) u100 100),Z1177,Z1177⟩,(R Z2556 u97 97),Z4058⟩,⟨⟨(R u28 Z556 28),(R Z5155 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 Z1566 63),(R Z5821 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2839 63),Z4302⟩,⟨⟨(R u7 Z723 7),(R (R Z5356 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2022 71),Z7071,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1008 82),(R (R (R Z5530 u36 36) u100 100) u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R u62 Z2360 62),Z3803⟩,⟨⟨Z386,Z5030,Z386,Z386⟩,⟨Z1227,(R Z5745 u124 124),Z1227,Z1227⟩,Z2648,Z4110⟩,⟨⟨(R Z593 u92 92),Z5193,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1756,(R Z5858 u124 124),Z1756,Z1756⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u32 Z774 32),Z5374,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u57 Z2086 57),Z7200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3446,Z4733⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4918,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5582 u124 124),Z1060,Z1060⟩,(R (R Z2448 u107 107) u127 127),Z3841⟩,⟨⟨Z467,Z5073,Z467,Z467⟩,⟨(R (R Z1389 u89 89) u92 92),Z5768,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2681,Z4176⟩,⟨⟨Z638,(R Z5268 u107 107),Z638,Z638⟩,⟨Z1900,Z6791,Z1900,Z1900⟩,(R u57 Z2941 57),Z4516⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5392,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z2161,Z7458,Z2161,Z2161⟩,Z3530,Z4765⟩⟩,⟨⟨⟨Z298,(R (R Z4954 u36 36) u100 100),Z298,Z298⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5676 u36 36) u100 100) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u128 Z2488 128),Z3880⟩,⟨⟨Z487,(R (R Z5128 u36 36) u100 100),Z487,Z487⟩,⟨Z1461,(R Z5796 u107 107),Z1461,Z1461⟩,(R (R Z2744 u54 54) u61 61),Z4260⟩,⟨⟨(R Z678 u30 30),Z5319,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6920,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3021 57),(R Z4582 u124 124)⟩,⟨⟨(R u82 Z907 82),Z5412,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z2248,Z7641,Z2248,Z2248⟩,Z3647,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4839 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z912 82),(R (R Z5443 u36 36) u100 100),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z2258,Z7687,Z2258,Z2258⟩,Z3707⟩,⟨⟨(R u71 Z321 71),Z4971,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5685 u36 36) u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2502 u110 110),Z3885⟩,⟨⟨Z514,(R (R Z5133 u36 36) u100 100),Z514,Z514⟩,⟨Z1487,(R Z5803 u107 107),Z1487,Z1487⟩,Z2764,Z4276⟩,⟨⟨(R Z699 u94 94),(R (R Z5328 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1987 7),Z6971,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4866 u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z975 28),(R Z5475 u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2334,Z7849,Z2334,Z2334⟩,Z3760⟩,⟨⟨(R u7 Z340 7),Z5009,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 Z1197 32),Z5711,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2586 u18 18) u54 54),Z4080⟩,⟨⟨(R u28 Z565 28),(R Z5170 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5830 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2857,(R (R Z4324 u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2045,Z7079,Z2045,Z2045⟩,Z3351,Z4680⟩⟩,⟨⟨⟨Z188,Z4894,Z188,Z188⟩,⟨Z1027,Z5547,Z1027,Z1027⟩,(R u62 Z2368 62),Z3823⟩,⟨⟨(R u65 Z422 65),(R Z5040 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1234 u96 96),(R Z5755 u107 107),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2664,Z4126⟩,⟨⟨(R Z598 u92 92),Z5201,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6041,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R u128 Z2912 128),(R (R Z4484 u36 36) u100 100)⟩,⟨⟨Z797,Z5379,Z797,Z797⟩,⟨(R u121 Z2119 121),Z7301,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3456,Z4743⟩⟩,⟨⟨⟨Z286,(R (R Z4940 u36 36) u100 100),Z286,Z286⟩,⟨Z1074,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1074,Z1074⟩,Z2454,Z3862⟩,⟨⟨Z476,Z5082,Z476,Z476⟩,⟨(R u28 Z1398 28),Z5776,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2705,Z4190⟩,⟨⟨Z649,(R (R Z5283 u107 107) u124 124),Z649,Z649⟩,⟨Z1921,Z6817,Z1921,Z1921⟩,(R u121 Z2955 121),(R Z4554 u107 107)⟩,⟨⟨(R u82 Z892 82),Z5398,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z2177,Z7484,Z2177,Z2177⟩,Z3563,(R Z4782 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4843 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z916 82),(R (R Z5447 u36 36) u100 100),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7727,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3713⟩,⟨⟨(R u71 Z326 71),(R (R Z4991 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5693 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z3986⟩,⟨⟨Z531,Z5138,Z531,Z531⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5809 u107 107) u124 124),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R (R Z2770 u118 118) u125 125),Z4286⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5335,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u71 Z2010 71),Z7036,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3092 u64 64),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4871 u107 107),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,Z5488,Z980,Z980⟩,(R (R Z2344 u110 110) u125 125),Z3776⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,(R (R Z5723 u107 107) u124 124),Z1205,Z1205⟩,Z2619,Z4094⟩,⟨⟨Z576,Z5178,Z576,Z576⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5839,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2872 u127 127),Z4380⟩,⟨⟨(R u71 Z748 71),Z5366,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2070,Z7164,Z2070,Z2070⟩,Z3378,Z4700⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4905,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z5560,Z1047,Z1047⟩,(R u63 Z2404 63),Z3827⟩,⟨⟨(R Z436 u89 89),Z5047,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1288,(R (R Z5759 u107 107) u124 124),Z1288,Z1288⟩,Z2668,(R (R Z4144 u36 36) u100 100)⟩,⟨⟨Z626,(R Z5206 u124 124),Z626,Z626⟩,⟨(R Z1788 u36 36),Z6733,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u128 Z2924 128),(R (R Z4492 u36 36) u100 100)⟩,⟨⟨(R Z807 u96 96),(R Z5384 u107 107),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z2141,Z7367,Z2141,Z2141⟩,Z3506,Z4752⟩⟩,⟨⟨⟨Z290,Z4944,Z290,Z290⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5666 u36 36) u100 100),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,Z2472,Z3873⟩,⟨⟨Z480,(R (R Z5090 u36 36) u100 100),Z480,Z480⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5781 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R (R Z2717 u100 100) u124 124),Z4216⟩,⟨⟨Z653,(R Z5305 u124 124),Z653,Z653⟩,⟨Z1937,Z6837,Z1937,Z1937⟩,(R u62 (R u57 Z2966 57) 62),Z4566⟩,⟨⟨(R u82 Z899 82),Z5403,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7582,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3591,Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4847 u36 36) u100 100) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R (R Z5451 u36 36) u100 100),Z945,Z945⟩,⟨Z2297,Z7791,Z2297,Z2297⟩,Z3733⟩,⟨⟨(R u71 Z330 71),(R (R Z4996 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5698 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2544 121),Z4010⟩,⟨⟨(R u28 Z549 28),Z5152,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5817,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u63 Z2827 63),Z4296⟩,⟨⟨(R u7 Z719 7),(R (R Z5353 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),Z7067,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z997 82),(R Z5506 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,(R u62 Z2354 62),Z3783⟩,⟨⟨(R u71 Z368 71),(R Z5019 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,(R Z5730 u124 124),Z1220,Z1220⟩,Z2635,Z4104⟩,⟨⟨Z585,(R Z5185 u124 124),Z585,Z585⟩,⟨Z1712,(R Z5848 u124 124),Z1712,Z1712⟩,(R Z2877 u127 127),Z4408⟩,⟨⟨Z758,Z5370,Z758,Z758⟩,⟨(R Z2079 u100 100),Z7185,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3422,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4914,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z5573,Z1054,Z1054⟩,(R u63 Z2413 63),Z3833⟩,⟨⟨Z456,Z5057,Z456,Z456⟩,⟨Z1385,Z5764,Z1385,Z1385⟩,Z2675,(R Z4156 u107 107)⟩,⟨⟨Z632,(R Z5233 u124 124),Z632,Z632⟩,⟨Z1879,Z6762,Z1879,Z1879⟩,(R u57 Z2937 57),(R (R Z4504 u36 36) u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5388 u107 107) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2157,Z7440,Z2157,Z2157⟩,Z3525,(R Z4759 u107 107)⟩⟩,⟨⟨⟨Z294,Z4948,Z294,Z294⟩,⟨(R u82 Z1103 82),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R Z2480 u64 64),Z3877⟩,⟨⟨Z484,Z5111,Z484,Z484⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5790 u107 107),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R (R Z2740 u54 54) u61 61),Z4253⟩,⟨⟨(R Z675 u30 30),Z5316,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1954,Z6889,Z1954,Z1954⟩,Z3018,Z4576⟩,⟨⟨(R u82 Z904 82),Z5408,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z2243,Z7628,Z2243,Z2243⟩,Z3616,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5466,Z958,Z958⟩,⟨(R Z2318 u61 61),Z7813,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3743⟩,⟨⟨Z334,Z5002,Z334,Z334⟩,⟨Z1182,(R (R (R Z5703 u36 36) u100 100) u124 124),Z1182,Z1182⟩,Z2560,Z4060⟩,⟨⟨(R u28 Z558 28),(R Z5158 u107 107),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1590,Z5823,Z1590,Z1590⟩,Z2848,Z4304⟩,⟨⟨(R u7 Z725 7),(R (R Z5357 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2023 71),Z7073,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u128 (R u126 Z3304 126) 128),Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4887 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1009 82),(R Z5542 u107 107),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u62 Z2362 62),Z3805⟩,⟨⟨(R u1 Z389 1),Z5033,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R Z5748 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2660,Z4112⟩,⟨⟨Z594,(R (R Z5196 u36 36) u100 100),Z594,Z594⟩,⟨Z1757,(R Z5860 u124 124),Z1757,Z1757⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u32 Z777 32),Z5375,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447,Z4735⟩⟩,⟨⟨⟨Z247,(R Z4919 u124 124),Z247,Z247⟩,⟨Z1064,(R Z5584 u124 124),Z1064,Z1064⟩,(R (R Z2450 u107 107) u127 127),Z3858⟩,⟨⟨Z469,(R (R Z5076 u36 36) u100 100),Z469,Z469⟩,⟨(R (R Z1390 u89 89) u92 92),Z5769,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2684,Z4180⟩,⟨⟨Z641,Z5269,Z641,Z641⟩,⟨Z1905,Z6806,Z1905,Z1905⟩,(R u57 Z2945 57),Z4524⟩,⟨⟨(R u65 Z849 65),Z5393,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2162,Z7463,Z2162,Z2162⟩,Z3531,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4956,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R (R Z5677 u36 36) u100 100) u107 107),Z1129,Z1129⟩,Z2489,Z3881⟩,⟨⟨Z488,(R (R (R Z5129 u36 36) u100 100) u107 107),Z488,Z488⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5797 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2745 u61 61),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨Z679,Z5320,Z679,Z679⟩,⟨(R Z1972 u110 110),Z6926,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4584 u124 124)⟩,⟨⟨(R u82 Z908 82),(R Z5413 u124 124),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2249,Z7654,Z2249,Z2249⟩,Z3668,(R Z4811 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24552 ok24552)
