import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159246467148) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 810742496966901804) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291233317385788735498) (lf 9371954913417183887446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332299202606) (lf 720652911562194956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000833945388945089052676) (lf 1008906378532012056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 8412670159695316156468) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098997070630109332) (lf 1130491476527284232) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2105595) (lf 8781442900588476366880) (lf 2105595) (lf 2105595))) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 8634085132875273601078) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701911) (lf 1130534358420930582) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 1071961172301643838) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 9150638988642703196188) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1053954470105006156) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1130512369932877872) (lf 61029942616135) (lf 61029942616135)) (lf 3359083))) (node (node (node (lf 1597603) (lf 810733698323546136) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8265096202707324796972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1144039658134208602) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 8781505944386189901844) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 1035940071326973976) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 8486511179185817124916) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211661586583) (lf 137997836943368) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 8781559994178788212768) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 819742003734659206) (lf 9150395794262824747036) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 434217) (lf 8486421110491804434490) (lf 434217) (lf 434217)) (node (lf 1008928926440472734) (lf 1130496975696117792) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375405)) (node (node (lf 10805829783) (lf 8633886966795087544360) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 9371981929517390020684) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 138001863278660) (lf 66527500755045) (lf 66527500755045)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 1008898681950502936) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 8634085127377715462188) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8855473106447699329120) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 792716003158392854) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1053959967663112216) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8412553067204515938358) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 1130534357749841932) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 7305703380186586021930) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 8412634117704157593628) (lf 1677893641) (lf 1677893641)) (node (lf 137451504222362) (lf 1053944574500356154) (lf 137451504222362) (lf 137451504222362)) (node (lf 140752589668512) (lf 1130507971080994852) (lf 140752589668512) (lf 140752589668512)) (lf 3162439)) (node (node (lf 87046200935750735069642768) (lf 8265060171711282511912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512300269574) (lf 1144030862041104468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307900334251) (lf 1130534362850115672) (lf 130307900334251) (lf 130307900334251)) (lf 3539327))) (node (node (node (lf 79790579942186610048679940) (lf 918833285130780696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 9371765743541136310324) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704933395) (lf 8855491124144743727206) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 972859989864153110) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1035953265466703896) (lf 14161191059) (lf 14161191059)) (node (lf 131953275011240) (lf 954863182601158710) (lf 131953275011240) (lf 131953275011240)) (node (lf 52232909840411) (lf 1103469879702585366) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 8781560002974881234992) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1035913683048022044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 9372026955618059157562) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 137999850012710) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 15235080355) (lf 8634085125178692206632) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 9150639019429028773972) (lf 14564237449) (lf 14564237449)) (node (lf 15906676941) (lf 720650714149552136) (lf 15906676941) (lf 15906676941)) (lf 1116991672695062580)))) (node (node (node (node (lf 286739) (lf 117656804606038) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 8264961094718503436332) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576194228418) (lf 9372026971011221946454) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140203907735783) (lf 7305703363693911605260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112710479126669) (lf 1080963973643681816) (lf 112710479126669) (lf 112710479126669)) (node (lf 128654404575394) (lf 9150539922645040398388) (lf 128654404575394) (lf 128654404575394)) (node (lf 1761367) (lf 1130496974085505032) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 855771897110446112) (lf 2007277) (lf 2007277))) (node (node (lf 954862087049461892) (lf 9150341751067296202780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104465886920854) (lf 8634103147273783115830) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825364418639) (lf 1130496975293464602) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244321) (lf 1071964470836330564) (lf 3244321) (lf 3244321))) (node (node (lf 87971467526284) (lf 7895981175048344272936) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161600707) (lf 8412724216084984234060) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1130525564072607792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506539))) (node (node (node (lf 1409359877) (lf 85767946993688) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707747) (lf 9371900847131911159852) (lf 100616656707747) (lf 100616656707747)) (node (lf 129756131049612) (lf 1144040757645852762) (lf 129756131049612) (lf 129756131049612)) (node (lf 62129454063665) (lf 8781343815899115896854) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695889) (lf 116554273030168) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 972895731106496662) (lf 1130488178260787212) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067233) (lf 972865487422292000) (lf 17249067233) (lf 17249067233))) (node (node (lf 7896026205551422750854) (lf 819740900128636956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 335897) (lf 954865381624414266) (lf 335897) (lf 335897)) (node (lf 1144036915261587614) (lf 1130511269347491872) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3211569)) (node (node (lf 12819095707) (lf 7527091329569755938856) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 8412679184486756958292) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 1130525565549002822) (lf 66527500754985) (lf 66527500754985)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 1080956277062172696) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 8855491092258906521644) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 9150639026026098540640) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 123151745499160) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 9150422830154240180278) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 1130493676355878932) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178761) (lf 972870984980430890) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 9150503880653881835548) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 9371954898024021098554) (lf 8523341883) (lf 8523341883)) (node (lf 7181475939) (lf 137999715794980) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 1008894837821505680) (lf 954855486019764264) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 8855446078252865290324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 5534689829625983565832) (lf 129207851638955) (lf 129207851638955)) (lf 9060433944))) (node (node (node (lf 9731907717) (lf 1008905279020367896) (lf 9731907717) (lf 9731907717)) (node (lf 96768366002312) (lf 8633913994989921583156) (lf 96768366002312) (lf 96768366002312)) (node (lf 14295916691) (lf 9372026979807314968678) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7305631313796454940698) (lf 7986798679) (lf 7986798679))) (node (node (lf 945840594210685075) (lf 1053968763756265496) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959857203) (lf 9150539923744552026166) (lf 3959857203) (lf 3959857203)) (node (lf 745549) (lf 1130496975025029142) (lf 745549) (lf 745549)) (node (lf 3326223) (lf 8781650074967428808752) (lf 3326223) (lf 3326223))) (node (node (lf 102265185861787) (lf 1144000075715526684) (lf 102265185861787) (lf 102265185861787)) (node (lf 139650796011678) (lf 8265096220299510841420) (lf 139650796011678) (lf 139650796011678)) (node (lf 1603338648727339044) (lf 1130534359494672422) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211615)) (node (node (lf 29140078370853) (lf 8855464068462118993960) (lf 29140078370853) (lf 29140078370853)) (node (lf 118760544960648) (lf 9372062998708729348180) (lf 118760544960648) (lf 118760544960648)) (node (lf 1957999) (lf 7969849198544423469064) (lf 1957999) (lf 1957999)) (lf 963870384875814966)))) (node (node (node (node (lf 1204357) (lf 1035945568885194763) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 837764094731173932) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128656552321218) (lf 1053965465221333082) (lf 128656552321218) (lf 128656552321218)) (node (lf 131407411994831) (lf 855760901994168332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552966797) (lf 963872580610506776) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1008905279020679220) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 1130512367248523272) (lf 122610110882003) (lf 122610110882003)) (node (lf 1720444884563640414) (lf 8191237162221244547104) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 774704903854850076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104465886920854) (lf 8855473083357955145782) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025162959) (lf 1130512368456482842) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 1071965570347958342) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 8855211866882985787432) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 1130512370872401982) (lf 127008828350631) (lf 127008828350631)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 1080949679992307736) (lf 2483134469) (lf 2483134469)) (node (lf 819747502366670982) (lf 9371909854331165917228) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465227) (lf 1117024657037197402) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107185) (lf 7305631311597431685142) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113260302041222) (lf 1053958868151468056) (lf 113260302041222) (lf 113260302041222)) (node (lf 1062944631225090188) (lf 9150639001836842729524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348821) (lf 1130496974353940492) (lf 53332287348821) (lf 53332287348821)) (node (lf 1157564758855909600) (lf 765702103586127908) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 18143619768329) (lf 7527109337371195686940) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 9150539925943575281722) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 137999447359520) (lf 53332689952801) (lf 53332689952801)) (lf 3473723)) (node (node (lf 14966841503) (lf 8633895973994342301736) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 9150548947436481200212) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 1130522267282505802) (lf 66528037642281) (lf 66528037642281)) (lf 3187075))) (node (node (node (lf 319495) (lf 954857684640038936) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 9372062976718496792620) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 9372063005305799114848) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 137455329886418) (lf 7453367393773962166294) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 11879456905) (lf 136347495645208) (lf 11879456905) (lf 11879456905)) (node (lf 7583703085) (lf 918834385582129206) (lf 7583703085) (lf 7583703085)) (node (lf 15101272277) (lf 1130507970007253012) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 8191237171017337569328) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 8412670146501176623132) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705591) (lf 8634112156672061128762) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 137999715991588) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 1335331) (lf 9150539916047970631720) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 8855464092651374805076) (lf 15503843527) (lf 15503843527)) (node (lf 9224444022773874507946) (lf 7969669054559328321544) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1053934680841994280))) (node (node (node (lf 106507) (lf 1080962874132037656) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 8486421107193269551156) (lf 58827026571307) (lf 58827026571307)) (node (lf 5704933445) (lf 9372063010803357253738) (lf 5704933445) (lf 5704933445)) (node (lf 140754200461528) (lf 720660609754202138) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801155093) (lf 1080992560946429976) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 9150548930943806783542) (lf 3557072917) (lf 3557072917)) (node (lf 794653) (lf 1130512368188047382) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 8781541996272953114686) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 8486529180390187106332) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228259873) (lf 8855392030659290234956) (lf 4228259873) (lf 4228259873)) (node (lf 125909316706469) (lf 1130512369530224682) (lf 125909316706469) (lf 125909316706469)) (lf 3490145)) (node (node (lf 88253503491431971867082756) (lf 8855491090059883266088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50032947060803) (lf 1080981565830021206) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929839) (lf 6493929530858903093260) (lf 62129856929839) (lf 62129856929839)) (lf 1116992772206690358)))) (node (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 918828888023990316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436448843) (lf 1035953265466703962) (lf 5436448843) (lf 5436448843)) (node (lf 1144046262788374758) (lf 891789699013197836) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 918828892453732493) (lf 954875276826345496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 1080962874132348980) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 1130522262853320712) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358887615) (lf 8191246169420499304480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84023517546408279781031942) (lf 810733700873879580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450585) (lf 9371999931821271629878) (lf 450585) (lf 450585)) (node (lf 140202833862815) (lf 137999044902938) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 122052770775120) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 7822230227550390878248) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 9150611993433217990732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008761233574) (lf 1130525565012131902) (lf 127008761233574) (lf 127008761233574)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 819747494782369816) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 1080958476085837868) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 8855464099248444571744) (lf 5302214727) (lf 5302214727)) (node (lf 132507124990128) (lf 720658410730946582) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 117653784674328) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 7822257256844736544822) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 1130512367516958732) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 792724800862027814) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 9150422815860589019164) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 9371909862027747311674) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 1130534359092019232) (lf 123710025179297) (lf 123710025179297)) (lf 3522881)) (node (node (lf 53328528777241) (lf 8264979106917989695528) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 1035944469373599828) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 138003608223824) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1116987273641295896) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 8264961099116549947444) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298487312) (lf 9150639028225121796196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007221) (lf 891795196571336726) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 1053965465221333016) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 8633995060882726027318) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570708) (lf 137998642053140) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260685) (lf 891809490222497840) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 9150539909450900865052) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251522628260181950494) (lf 8855491099955487916090) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 1130507971215212582) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 11208532131) (lf 1116985074618417192) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8855473099850629562452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 7010483398720960593928) (lf 15906726061) (lf 15906726061)) (lf 98965106933812))) (node (node (node (lf 1155085) (lf 918834384642424856) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9371864822732938641460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 1103464381204840456) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754200461528) (lf 7231916398394055458848) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 117108525670547) (lf 1144046255204073496) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1053942375477100598) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130522263792844822) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 8191327250706466537534) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 8855473069064303984668) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 9150548943038434689100) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1130525563669954602) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424613)) (node (node (lf 125905692565667) (lf 9372062974519473537064) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 8486511197877514797142) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 675616916899020812) (lf 69826438324303) (lf 69826438324303)) (lf 102260621656071))))) (node (node (node (node (node (lf 286725) (lf 1008922873824018516) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 8264952087519248678956) (lf 125906229469349) (lf 125906229469349)) (node (lf 113813212455107) (lf 9371972927815693402198) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090855) (lf 720652913172807692) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000834017446539126980612) (lf 1026920777309929496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8486457135990288580660) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002984002601856041108) (lf 1103472077786349576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 7231979448788838760480) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 756690505345335324) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 9150593966940080570422) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 1130491477735243802) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326235) (lf 891820483728162884) (lf 3326235) (lf 3326235))) (node (node (lf 87971467575444) (lf 9371999917527620468764) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161584323) (lf 1080976068271882316) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1130514568956166192) (lf 61029942616103) (lf 61029942616103)) (lf 3391851))) (node (node (node (lf 873787397950718084) (lf 819740897712504856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120682653817520134) (lf 8412670155297269645356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 1053968763756265562) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 6493947550754970746902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044590002182) (lf 1080976068271767576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8634085131775761973300) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976533143) (lf 1130534357481406472) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 999887084515360800) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 963857191810515078) (lf 6863008536317934354460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434201) (lf 8633995063081749282874) (lf 434201) (lf 434201)) (node (lf 1144037465621446814) (lf 1130500274231050272) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3391789)) (node (node (lf 12819112095) (lf 8855247895680004816936) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 9150666036628746534988) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 1130534361507938372) (lf 57731273498665) (lf 57731273498665)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1026913080728420376) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 9150593961442522431532) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 792716004769005590) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 1080981565829988376) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8486340043499488362550) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 1130485979774369812) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 792726999885283370) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 8486421093999130017820) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1080966172667232314) (lf 1564735) (lf 1564735)) (node (lf 140752589619360) (lf 1130511269615927332) (lf 140752589619360) (lf 140752589619360)) (lf 3211591)) (node (node (lf 123705863954589) (lf 8412634124301227360296) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 8412724220483030745172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 138003608305758) (lf 131407411962059) (lf 131407411962059)) (lf 100064618266648))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768366002340) (lf 7822257255745224917044) (lf 96768366002340) (lf 96768366002340)) (node (lf 6107619411) (lf 9150639029324633423974) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 1071939182069088278) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1053967664244621336) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 8265096208204882935862) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12765570287405265141786) (lf 1130491477466808342) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 999895880608383024) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 1053928081825939484) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015844192414) (lf 9372062984415078187066) (lf 105015844192414) (lf 105015844192414)) (node (lf 55531981545509) (lf 1130522264866586662) (lf 55531981545509) (lf 55531981545509)) (lf 3490135)) (node (node (lf 15235113123) (lf 8855446054063609479208) (lf 15235113123) (lf 15235113123)) (node (lf 14497136836) (lf 9371999948313946046548) (lf 14497136836) (lf 14497136836)) (node (lf 15906676909) (lf 6494001586253917896712) (lf 15906676909) (lf 15906676909)) (lf 1144013270459334708)))) (node (node (node (node (lf 548883) (lf 1008923973335646294) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 8633895976193365557292) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532354) (lf 9372062999808240975958) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507192058063) (lf 792710505600253964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552868493) (lf 1116992771199516696) (lf 112711552868493) (lf 112711552868493)) (node (lf 128655344107691) (lf 9371900851529957670964) (lf 128655344107691) (lf 128655344107691)) (node (lf 48934106488855) (lf 1130500272620437512) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754267570412) (lf 8781505950983259668512) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 954862087519248516) (lf 6641602571436743295004) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12752183462) (lf 9150611981338590085174) (lf 12752183462) (lf 12752183462)) (node (lf 105784551419033653416149022) (lf 1130500273828397082) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 909835981749305414) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 774711500924616744) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 138000521297968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539307))) (node (node (node (lf 2483101701) (lf 1008892084880637976) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774371) (lf 963864884297777196) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062962225558880396) (lf 1080992560946430042) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662138928) (lf 6125039690877872898070) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1302663) (lf 1008922871206674456) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 9150611980239078457396) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917878962077846) (lf 1130491476795719692) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17249018097) (lf 8781650066171335786528) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619768341) (lf 8264961085922410414108) (lf 18143619768341) (lf 18143619768341)) (node (lf 991273) (lf 8265096210403906191418) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 1130512368859136032) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 14966579355) (lf 7822239234749645635624) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 8486466160781729382484) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642341) (lf 138001997692998) (lf 66528037642341) (lf 66528037642341)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 1116985074618007576) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 9150638997438796218412) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 9371999954911015813216) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 8191210135125922136086) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 125351037190168) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 9371783759039157452854) (lf 3288719401) (lf 3288719401)) (node (lf 15101272279) (lf 1130494775867523092) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 8781650071668893925418) (lf 3211529) (lf 3211529))) (node (node (lf 5972893705) (lf 9371864809538799108124) (lf 5972893705) (lf 5972893705)) (node (lf 4228309039) (lf 8634103149472806371386) (lf 4228309039) (lf 4228309039)) (node (lf 7181492323) (lf 1103500666968145956) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 123156108132508) (lf 8265096200508301541416) (lf 123156108132508) (lf 123156108132508)) (node (lf 14430036163) (lf 9150593983432754987092) (lf 14430036163) (lf 14430036163)) (node (lf 9224444023324234498250) (lf 5903624711100845686792) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 123154362794008))) (node (node (node (lf 11342520453) (lf 1026919677798285336) (lf 11342520453) (lf 11342520453)) (node (lf 96768365985928) (lf 7822338320538517733428) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430134467) (lf 9372063008604333998182) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7453205266386399789082) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1080990361923141656) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 9371900852629469298742) (lf 3959873587) (lf 3959873587)) (node (lf 745501) (lf 1130500273559961622) (lf 745501) (lf 745501)) (node (lf 3178773) (lf 1071953475720249392) (lf 3178773) (lf 3178773))) (node (node (lf 102265051635858) (lf 8412724189696705167388) (lf 102265051635858) (lf 102265051635858)) (node (lf 1144019321196298398) (lf 8412670172889455689804) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1603336999258325028) (lf 1130500274902138922) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151)) (node (node (lf 55528357437477) (lf 9150611973642008690728) (lf 55528357437477) (lf 55528357437477)) (node (lf 14497136776) (lf 1026938369496268886) (lf 14497136776) (lf 14497136776)) (node (lf 62129856929895) (lf 855758702970912776) (lf 62129856929895) (lf 62129856929895)) (lf 100064618561590)))) (node (node (node (node (lf 1335429) (lf 126452897726554) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 8412553061706957799468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128656686538946) (lf 1080987063388209242) (lf 128656686538946) (lf 128656686538946)) (node (lf 140203773485263) (lf 8781505939988143390732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 774704907479523460) (lf 102260621656088) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 1026919677798596660) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 1130514566271811592) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 882793494874718240) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517438318590189256710) (lf 9150359765465805717532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 450613) (lf 9371981917422762115126) (lf 450613) (lf 450613)) (node (lf 140202833862871) (lf 1130514567479771162) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227943) (lf 999907975907491910) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 9150359772062875484200) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 9371954907919625748556) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 1116978477548142616) (lf 4630618117) (lf 4630618117)) (node (lf 1035920284480454790) (lf 1008900880974168108) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465223) (lf 1144046255204073562) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 720658409120333846) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187857) (lf 1080980466318344216) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 9371999930721760002100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882133) (lf 1130500272888872972) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 792723701350400036) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 837755298638151708) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 9371900854828492554298) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 1130522264463933472) (lf 6510223393) (lf 6510223393)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 9150404808059149271080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 9371909876321398472788) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 1130525565817438282) (lf 1925227) (lf 1925227)) (lf 3219847))) (node (node (node (lf 581639) (lf 963864884028997656) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 7527091336166825705524) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 8855473108646722584676) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 882787995705966614) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 139646433181720) (lf 11879587985) (lf 11879587985)) (node (lf 7583703081) (lf 8265060179407863906358) (lf 7583703081) (lf 7583703081)) (node (lf 136904298930389) (lf 1130511268542185492) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 7453376415266868084784) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 8486457122796149047324) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705583) (lf 8855473085556978401338) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 2617548835) (lf 1008898681950912552) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 9150611997831264501844) (lf 15503909063) (lf 15503909063)) (node (lf 16175177963) (lf 8191029983444245594120) (lf 16175177963) (lf 16175177963)) (lf 94564040146951))) (node (node (node (lf 221195) (lf 1116991671687872536) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8633995059783214399540) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973385285) (lf 9372063014101892137072) (lf 5973385285) (lf 5973385285)) (node (lf 17181909236) (lf 8781370839695903424538) (lf 17181909236) (lf 17181909236))) (node (node (lf 46732801187861) (lf 1117021358502264856) (lf 46732801187861) (lf 46732801187861)) (node (lf 16376045732) (lf 9371909859828724056118) (lf 16376045732) (lf 16376045732)) (node (lf 696397) (lf 1130514567211335702) (lf 696397) (lf 696397)) (node (lf 3227927) (lf 909831585313407038) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 8855464061865049227292) (lf 18143888236557) (lf 18143888236557)) (node (lf 401441) (lf 9150539935839179931724) (lf 401441) (lf 401441)) (node (lf 130307497435301) (lf 1130514568553513002) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 99517145063587) (lf 9371999924124690235432) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829040083011) (lf 1117010363385856086) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574823) (lf 7231799293808627335180) (lf 69826572574823) (lf 69826572574823)) (lf 1144014369970962486)))) (node (node (node (node (lf 1597575) (lf 1144040757645852683) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1053967664244621402) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 8191264172823892541452) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828892453707908) (lf 112156226453528) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351106279510458404) (lf 1116991671688183860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441649815) (lf 1103503963624030216) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358756543) (lf 8781541979780278698016) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 100615985488019) (lf 8264952078723155656732) (lf 100615985488019) (lf 100615985488019)) (node (lf 991287) (lf 9372026953419035902006) (lf 991287) (lf 991287)) (node (lf 140202699579599) (lf 1130534358689366042) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244331) (lf 999917871512141912) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 8264952085320225423400) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 8634112166567665778764) (lf 13758931139) (lf 13758931139)) (node (lf 130857387475110) (lf 138001460822078) (lf 130857387475110) (lf 130857387475110)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 954855485616750616) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1116987273641672748) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837104) (lf 8781370837496880168982) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957261) (lf 1008923970718318616) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 7896044233139708969014) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 1130514566540247052) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 8191210143922015158310) (lf 3227907) (lf 3227907))) (node (node (lf 5972893719) (lf 7822338307344378200092) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1008908577555562554) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441441) (lf 1130494776941264932) (lf 141302345441441) (lf 141302345441441)) (lf 3547567)) (node (node (lf 6509830173) (lf 8633913988392851816488) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172895966150788) (lf 1053958868151517268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 16845176912) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408255))) (node (node (node (lf 1630343) (lf 1144008871808172056) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 8633895980591412068404) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716473473078771728) (lf 9371999957110039068772) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 909809593470238742) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 1080987063388209176) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 9150503894947532996662) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087627) (lf 1130525562193559572) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 8781541988576371720240) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 9371900838335818137628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 9150639005135377612858) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 1130511269750145062) (lf 15772442819) (lf 15772442819)) (lf 3293521)) (node (node (lf 11476967587) (lf 1144006672785293352) (lf 11476967587) (lf 11476967587)) (node (lf 14564253893) (lf 9150621005030519259220) (lf 14564253893) (lf 14564253893)) (node (lf 16175177957) (lf 7305631303900850290696) (lf 16175177957) (lf 16175177957)) (lf 1008905281637974068))) (node (node (node (lf 24740152582149) (lf 954863182198259736) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267570048622602) (lf 7896161325630509187124) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112149942421) (lf 1130485978969063432) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 7305703374689027883040) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283283) (lf 1144050653250650136) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 1080963973643976758) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 1103503964563554326) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 972881980096708670) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 9150620974244193681436) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1008918473160212556) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 138000118644778) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 125906229436579) (lf 6715425585324827770924) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 8634085150467459645526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 7305604284502109274124) (lf 69826438324271) (lf 69826438324271)) (lf 1008908577555300359))))) (node (node (node (node (node (lf 548869) (lf 1035944471588290644) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 8633886968994110799916) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206509478091) (lf 9150621006130030886998) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735787) (lf 738667311682322444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017453136398098442) (lf 1035927976698888216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129205167022243) (lf 8634031088580233429044) (lf 129205167022243) (lf 129205167022243)) (node (lf 1098995421161226388) (lf 1130493675550572552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105589) (lf 855771895499833376) (lf 2105589) (lf 2105589))) (node (node (lf 810733704834072708) (lf 8264898035527627112476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161703) (lf 9371954895824997842998) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825364451415) (lf 1130493676758532122) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 891820485338775620) (lf 3178785) (lf 3178785))) (node (node (lf 87971467575436) (lf 9150666010240467468316) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235326147) (lf 1117004865827717196) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 138000521101360) (lf 57731273252903) (lf 57731273252903)) (lf 3441003))) (node (node (node (lf 1089541) (lf 918820090991050776) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 8855392013067104190508) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129756131049668) (lf 1080990361923141722) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856913457) (lf 693636811356061718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 1117004865827602456) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 999917878962176198) (lf 1130484879725854732) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 17249067257) (lf 87967910199328) (lf 17249067257) (lf 17249067257))) (node (node (lf 963870385950048390) (lf 7527091322972686172188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991285) (lf 9371864826031473524794) (lf 991285) (lf 991285)) (node (lf 1144037465621381278) (lf 1130507970812559392) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522861)) (node (node (lf 14966595743) (lf 9150395800859894513704) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 963886874530332756) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 1130514570432561222) (lf 66528037642343) (lf 66528037642343)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 1035920280117379096) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 9150611975841031946284) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 8781442895090918227990) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 1117010363385823256) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8633913996089433210934) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130488178797658132) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 8781505956480817807402) (lf 3350935) (lf 3350935))) (node (node (lf 2214797321) (lf 8633995046589074866204) (lf 2214797321) (lf 2214797321)) (node (lf 4228341815) (lf 1116994970223067194) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 1130512369127571492) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 123705863938193) (lf 8855355982071061905448) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504384708614) (lf 8486511196778003169364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407411962027) (lf 1130534363252768862) (lf 131407411962027) (lf 131407411962027)) (lf 116557292929048))) (node (node (node (lf 9740061023700435124228) (lf 963869282075574296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792726454291169416) (lf 837768492777685044) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 9371999958209550696550) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 6493974574551758274586) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1080989262411497496) (lf 14161207443) (lf 14161207443)) (node (lf 131953275011216) (lf 8412670160794827784246) (lf 131953275011216) (lf 131953275011216)) (node (lf 794715) (lf 1130493676490096662) (lf 794715) (lf 794715)) (node (lf 3260687) (lf 972874283515314224) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 1080949679992815644) (lf 102814874558611) (lf 102814874558611)) (node (lf 139650796044470) (lf 7896161338824648720460) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 1130525563401519142) (lf 57731139018789) (lf 57731139018789)) (lf 3490139)) (node (node (lf 1017906985415508131) (lf 9150593959243499175976) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 118760544960648) (lf 9150666041026793046100) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 747672311913824264) (lf 15906480301) (lf 15906480301)) (lf 837769590141796359)))) (node (node (node (node (lf 548899) (lf 1008923970718318603) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 9371765739143089799212) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053955576194228418) (lf 1026943867054456922) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140203907735759) (lf 792710507210866700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112710479093893) (lf 1144014369366392856) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204834) (lf 963869282344288308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 52232641372183) (lf 1130507969201946632) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 12752183446) (lf 9371972910223507357750) (lf 12752183446) (lf 12752183446)) (node (lf 105785658228184424664121374) (lf 1130507970409906202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293473) (lf 8781560015069509140550) (lf 3293473) (lf 3293473))) (node (node (lf 2214846491) (lf 8264916056523206393896) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8634085144969901506636) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 1130534360165761072) (lf 131407143526599) (lf 131407143526599)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1026906483658555416) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 8265105209906579554348) (lf 127005875314855) (lf 127005875314855)) (node (lf 129756131000460) (lf 1117021358502264922) (lf 129756131000460) (lf 129756131000460)) (node (lf 1657386792661942320) (lf 6493974572352735019030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695879) (lf 1026937269984591896) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 8855473082258443518004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 999917328870719638) (lf 1130493675819008012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018081) (lf 1071944679627227168) (lf 17249018081) (lf 17249018081))) (node (node (lf 13745439023113) (lf 9150404801462079504412) (lf 13745439023113) (lf 13745439023113)) (node (lf 991257) (lf 8412670162993851039802) (lf 991257) (lf 991257)) (node (lf 6510338129) (lf 1130514567882424352) (lf 6510338129) (lf 6510338129)) (lf 3326257)) (node (node (lf 12819095703) (lf 8264961092519480180776) (lf 12819095703) (lf 12819095703)) (node (lf 15369674949) (lf 8634040113371674230868) (lf 15369674949) (lf 15369674949)) (node (lf 62129454227497) (lf 1130534361642156102) (lf 62129454227497) (lf 62129454227497)) (lf 3473785))) (node (node (node (lf 73735) (lf 810742494416699416) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 9371999926323713490988) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 9150666047623862812768) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 855766399552307222) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 128649974726680) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 7822338321638029361206) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930391) (lf 1130496974890811412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 954848888949997596) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 9150611983537613340730) (lf 8523341879) (lf 8523341879)) (node (lf 15504023779) (lf 1103503965503078436) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 123156108132496) (lf 8486457129393218813992) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503777987) (lf 9371954912317672259668) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023324234498218) (lf 5903633718300100444168) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 136348502523928))) (node (node (node (lf 11342585993) (lf 1035926877187244056) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 918833286070501428) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 9150666053121420951658) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 720660608143589402) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1117019159478976536) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840787) (lf 963870381855916086) (lf 3959840787) (lf 3959840787)) (node (lf 794709) (lf 1130507970141470742) (lf 794709) (lf 794709)) (node (lf 3195157) (lf 8781532989073698357310) (lf 3195157) (lf 3195157))) (node (node (lf 102265185853586) (lf 8634085118581622439964) (lf 102265185853586) (lf 102265185853586)) (node (lf 516145) (lf 8486457149184428113996) (lf 516145) (lf 516145)) (node (lf 1603338648727093284) (lf 1130507971483648042) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3318163)) (node (node (lf 55528894308389) (lf 8855473075661373751336) (lf 55528894308389) (lf 55528894308389)) (node (lf 14497120392) (lf 1035945568885227606) (lf 14497120392) (lf 14497120392)) (node (lf 69826572574827) (lf 8781505937789120135176) (lf 69826572574827) (lf 69826572574827)) (lf 1008906381149601846)))) (node (node (node (node (lf 1597573) (lf 136348502523994) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 8633913990591875072044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1117015860944044122) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 7453376395475658784780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918820095555379332) (lf 1116994970222805016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 1035926877187555380) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748119) (lf 134699301863432) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563509310) (lf 7453376406470775062560) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517546404981246148614) (lf 6715425576528734748700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623157) (lf 8855491097756464660534) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162911) (lf 137999044706330) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260711) (lf 1071965570348154950) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9371720700947792756776) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 8486529206778466173004) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704518) (lf 138001460625470) (lf 130857387704518) (lf 130857387704518)) (lf 3408241))) (node (node (node (lf 2483200005) (lf 774711497837576216) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999046) (lf 1026915279752085548) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6376005711) (lf 1144050653250650202) (lf 6376005711) (lf 6376005711)) (node (lf 140753663541484) (lf 7969714098252183502870) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957193) (lf 1117009263874179096) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 9372062981116543303732) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 1130507969470382092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233367) (lf 8264979100320919928860) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629418) (lf 963872580879171642) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287299617) (lf 1130525562998865952) (lf 53332287299617) (lf 53332287299617)) (lf 3277119)) (node (node (lf 1318945) (lf 9371765736944066543656) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1008922871206723668) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 138002266128458) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 1122439) (lf 94564040146968) (lf 1122439) (lf 1122439)) (node (lf 7046832169) (lf 7822239241346715402292) (lf 7046832169) (lf 7046832169)) (node (lf 12396644407632502292496) (lf 9150621013826612281444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 882787997316579350) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1026943867054456856) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 8412634131997808754742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 1130512368053829652) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 891809488611885104) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 8634031075386093895708) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 9150620990736868098106) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772475619) (lf 1130496976098770982) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 2885984291) (lf 1026913080728829992) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 9371972926716181774420) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906726117) (lf 675614717875765256) (lf 15906726117) (lf 15906726117)) (lf 918833289090400308))) (node (node (node (lf 352267) (lf 1144013269854748696) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 8855355988668131672116) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544182333624451366932) (lf 1130480481410842632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140754200461528) (lf 792718202181648410) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 83417800140907063963435012) (lf 1144042956669141016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16376045716) (lf 1008906378532306998) (lf 16376045716) (lf 16376045716)) (node (lf 696349) (lf 134700241387542) (lf 696349) (lf 696349)) (node (lf 3277079) (lf 104460584615998) (lf 3277079) (lf 3277079))) (node (node (lf 2214830107) (lf 9150611967044938924060) (lf 2214830107) (lf 2214830107)) (node (lf 175926021586976) (lf 9371900864724097204300) (lf 175926021586976) (lf 175926021586976)) (node (lf 1099008066820260036) (lf 138000118448170) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375461)) (node (node (lf 125905424130211) (lf 9150666016837537234984) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829979623499) (lf 1144031961552732246) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 7453160222693544607756) (lf 69826438324327) (lf 69826438324327)) (lf 1144014369366392843)))) (node (node (node (node (lf 1335443) (lf 756690501989793816) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 7896161321232462676012) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 1080989262411497562) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788341966) (lf 972854492306014220) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 253969) (lf 1008918473160097816) (lf 253969) (lf 253969)) (node (lf 1351104630041640972) (lf 1144013269855060020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122609976631495) (lf 1130525561388253192) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773386943) (lf 909815091028377632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782145171) (lf 8412526031313100505116) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623145) (lf 9372062982216054931510) (lf 8120623145) (lf 8120623145)) (node (lf 140202699579551) (lf 1130493677161185312) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260715) (lf 1071975465952804952) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 8412526037910170271784) (lf 6375858207) (lf 6375858207)) (node (lf 14295802051) (lf 8855473095452583051340) (lf 14295802051) (lf 14295802051)) (node (lf 1071983720075411622) (lf 1130534361105285182) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539313))) (node (node (node (lf 11074084997) (lf 963862685005709336) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1144008871808548908) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 140753663541424) (lf 7231916392896497319958) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731785) (lf 1026938369496236056) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 837769592289312822) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 137998105182220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 999890383050244134) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 918820091930968092) (lf 18143619751945) (lf 18143619751945)) (node (lf 137451705688234) (lf 1026922976333479994) (lf 137451705688234) (lf 137451705688234)) (node (lf 140752589668568) (lf 1130496975964553252) (lf 140752589668568) (lf 140752589668568)) (lf 3178821)) (node (node (lf 53328528744465) (lf 7822338313941447966760) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1080980466318393428) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 138004682096720) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473791))) (node (node (node (lf 1122313) (lf 819754091852234776) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8855256909476329340980) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 9150666049822886068324) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 82470352060438) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1117015860944044056) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 9371864823832450269238) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087579) (lf 1130534358286712852) (lf 6376087579) (lf 6376087579)) (node (lf 3326221) (lf 909823887121399856) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1008892084881145884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866551) (lf 9371999934020294885434) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772442787) (lf 1130512369261789222) (lf 15772442787) (lf 15772442787)) (lf 3342673)) (node (node (lf 15235063971) (lf 8412724196293774934056) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 9371981933915436531796) (lf 13356277897) (lf 13356277897)) (node (lf 16175177933) (lf 7969714090555602108424) (lf 16175177933) (lf 16175177933)) (lf 1035926879402246196))) (node (node (node (lf 42334217805837) (lf 963870381587218456) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 954862083089530932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 1130488177992351752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 7453277327278972731424) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 6715371533333206204444) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 1116992771199811638) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034767) (lf 1130525562327777302) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 8781623061066245931070) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 9371981903129110954012) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1026932871938129996) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 1130534359763107882) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301)) (node (node (lf 99517413531813) (lf 7822230229749414133804) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 6493974566855176880140) (lf 69826438291535) (lf 69826438291535)) (lf 1053944574500093959))))) (node (node (node (node (node (lf 286731) (lf 1117009264881107028) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 9371756731943835041836) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 9371981935014948159574) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 765688909446594572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293082253) (lf 1053942375476805656) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266125508770) (lf 8855392017465150701620) (lf 102266125508770) (lf 102266125508770)) (node (lf 1098997070629994644) (lf 1130494775062216712) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2105581) (lf 7969849211738563002400) (lf 2105581) (lf 2105581))) (node (node (lf 954848892909928580) (lf 8412471988117571960860) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 1130494776270176282) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 8781560013969997512772) (lf 3211553) (lf 3211553))) (node (node (lf 86321998758028) (lf 9372026939125384740892) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 1144026463994593356) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1130522265537675312) (lf 61029808136231) (lf 61029808136231)) (lf 3457387))) (node (node (node (lf 872488965) (lf 954848888546885656) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 1117019159478976602) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856716849) (lf 693636812966674454) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 963886874261880856) (lf 1302673) (lf 1302673)) (node (lf 130303739125925) (lf 9150593965840568942644) (lf 130303739125925) (lf 130303739125925)) (node (lf 999917878962176150) (lf 1130485979237498892) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17249067249) (lf 1071944679627030560) (lf 17249067249) (lf 17249067249))) (node (node (lf 963870386419851398) (lf 7822239228152575868956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8120606745) (lf 7896161328929044070458) (lf 8120606745) (lf 8120606745)) (node (lf 9371954918370892693662) (lf 1103489671583268896) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178801)) (node (node (lf 10671579287) (lf 6863008542915004121128) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 8265105231896812109908) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243881) (lf 138001997496390) (lf 62129454243881) (lf 62129454243881)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 1053934678895296536) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 9150620983040286703660) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 8855491120846208843872) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 855766397941694486) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 1144031961552699416) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8855274924974350483510) (lf 7449600047) (lf 7449600047)) (node (lf 14564384981) (lf 1130491477332590612) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 8781541985277836836906) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233353) (lf 8855355975473992138780) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228341807) (lf 1144016568389943354) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 1130514568150859812) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 88521290514576) (lf 7896161319033439420456) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736550504854511622) (lf 8634085149367948017748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407411765419) (lf 138004682096744) (lf 131407411765419) (lf 131407411765419)) (lf 117656804573208))) (node (node (node (lf 9740061028098951421958) (lf 98962086723608) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 92919873962120) (lf 8264979113515059462196) (lf 92919873962120) (lf 92919873962120)) (node (lf 14295916739) (lf 9150666050922397696102) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 7231844337501482516506) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1117018059967332376) (lf 14161240211) (lf 14161240211)) (node (lf 131953274978448) (lf 8634031089679745056822) (lf 131953274978448) (lf 131953274978448)) (node (lf 745557) (lf 1130494776001740822) (lf 745557) (lf 745557)) (node (lf 3293455) (lf 999895881279586352) (lf 3293455) (lf 3293455))) (node (node (lf 86871888846994) (lf 1116978477548650524) (lf 86871888846994) (lf 86871888846994)) (node (lf 139650796044446) (lf 954875277229064268) (lf 139650796044446) (lf 139650796044446)) (node (lf 1603338648727339076) (lf 137999850209318) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3162463)) (node (node (lf 1351717) (lf 8486529186987256873000) (lf 1351717) (lf 1351717)) (node (lf 13289160840) (lf 9372026969911710318676) (lf 13289160840) (lf 13289160840)) (node (lf 8855504637150434525356) (lf 792708308187611144) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945571099918422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 7527109346167288709164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128656686547147) (lf 1035951066443415642) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203773485287) (lf 7453340366678639755276) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112711552835717) (lf 954865381221548056) (lf 112711552835717) (lf 112711552835717)) (node (lf 128655344099490) (lf 9371909858729212428340) (lf 128655344099490) (lf 128655344099490)) (node (lf 103367511432038939215151126) (lf 1103489669972656136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 882793493264105504) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 7822194192156302082076) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282282134) (lf 8634112154473037873206) (lf 12282282134) (lf 12282282134)) (node (lf 105785658223678075989245982) (lf 1130511268944838682) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178789) (lf 999907975236288582) (lf 3178789) (lf 3178789))) (node (node (lf 2214846487) (lf 8633850937998068514856) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8855446073854818779212) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 1130511271360757822) (lf 131407143526567) (lf 131407143526567)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 1035913683047514136) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 9150548925446248644652) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1144042956669141082) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 7010483406417541988374) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695903) (lf 1035944469373550616) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907596) (lf 9371981916323250487348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 17248952545) (lf 7969759141945038684196) (lf 17248952545) (lf 17248952545))) (node (node (lf 1677910037) (lf 9371765730346996776988) (lf 1677910037) (lf 1677910037)) (node (lf 8120508441) (lf 8855392020763685584954) (lf 8120508441) (lf 8120508441)) (node (lf 53332690018385) (lf 134700912476192) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 14966579351) (lf 8412535045109425029160) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 8855401042256591503444) (lf 14295801989) (lf 14295801989)) (node (lf 66527500738601) (lf 138002265931850) (lf 66527500738601) (lf 66527500738601)) (lf 3539321))) (node (node (node (lf 188423) (lf 918828887084204056) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 9150666019036560490540) (lf 7046766629) (lf 7046766629)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8781505945485701529622) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 131948912263192) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 7896125297933001785398) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 1130500273425743892) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 882802289357127728) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 8265096193911231774748) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 1130525563267301412) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 123156108116112) (lf 8855392010868080934952) (lf 123156108116112) (lf 123156108116112)) (node (lf 14430101703) (lf 8486529211176512684116) (lf 14430101703) (lf 14430101703)) (node (lf 9224435015574619766954) (lf 7010438362724686807048) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 139647037456408))) (node (node (node (lf 756683911430455428) (lf 1053941275965161496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 8265060178308352278580) (lf 32438747504683) (lf 32438747504683)) (node (lf 963886882651390098) (lf 9372026982006338224234) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1693419988264484952) (lf 8191075029336124031002) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46731190542357) (lf 1144040757645852696) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8265105215404137693238) (lf 1482805) (lf 1482805)) (node (lf 794701) (lf 1130511268676403222) (lf 794701) (lf 794701)) (node (lf 3162391) (lf 891817186803892286) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 516129) (lf 8634031101774372962380) (lf 516129) (lf 516129)) (node (lf 130307497681061) (lf 1130511270018580522) (lf 130307497681061) (lf 130307497681061)) (lf 3375457)) (node (node (lf 55528894341157) (lf 9150620980841263448104) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1053959967663145046) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 972852293282758664) (lf 62129856929871) (lf 62129856929871)) (lf 1035927978913873974)))) (node (node (node (node (lf 1204359) (lf 139647037456474) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 9150422824656682041388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1144037459110920282) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017742) (lf 891789697402585100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918828891648401540) (lf 1144016568389681176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 1053941275965472820) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881991) (lf 137997836746760) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884026638398) (lf 891800692518862880) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279848181766) (lf 7822230220953321111580) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 450601) (lf 9150639002936354357302) (lf 450601) (lf 450601)) (node (lf 140202833862863) (lf 1130525562596212762) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 8781650089261079969866) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 7527082322370501181480) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 8855464088253328293964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130857387704486) (lf 1130522266477199422) (lf 130857387704486) (lf 130857387704486)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 810740295393411096) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1053936877918961708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 8191075027137100775446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 1144030862041055256) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7527109351664846848054) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 1130511268005314572) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 8781623046772594769956) (lf 3195139) (lf 3195139))) (node (node (lf 1677910025) (lf 8633913981795782049820) (lf 1677910025) (lf 1677910025)) (node (lf 1414164371814629402) (lf 8265105217603160948794) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12986944728738332016672) (lf 137999447556128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3350935)) (node (node (lf 2214830105) (lf 837761895707918376) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311429) (lf 1026937269984641108) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 1130534361910591562) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359103))) (node (node (node (lf 1237127) (lf 1008900880973791256) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 819754094268170292) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716465226540220432) (lf 9371981942711529554020) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 891795194960723990) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 1035951066443415576) (lf 1543675923) (lf 1543675923)) (node (lf 97318390276241) (lf 8486421108292781178934) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950553) (lf 1130514567077117972) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 8191246178216592326704) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 8855392004271011168284) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 9371981919621785370682) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 2886000675) (lf 1080956277062582312) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 8634112170965712289876) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 6125039683181291503624) (lf 15906726093) (lf 15906726093)) (lf 954862086109429812))) (node (node (node (lf 614411) (lf 837769590141796376) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 9150503893848021368884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 1130484879457419272) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712106200) (lf 8781505947684724785178) (lf 16712106200) (lf 16712106200))) (node (node (lf 99516339626131) (lf 1117024657037197336) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566636692) (lf 1035927976699183158) (lf 134152566636692) (lf 134152566636692)) (node (lf 630813) (lf 137998776270870) (lf 630813) (lf 630813)) (node (lf 3293463) (lf 1071961172301447230) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 9371972895929856196636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 963882476483821644) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1130522265135022122) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391845)) (node (node (lf 99517413499043) (lf 9372026945722454507560) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 8412724221582542372950) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 675616915288408076) (lf 61030076833871) (lf 61030076833871)) (lf 918836583665713159)))) (node (node (node (node (lf 1597587) (lf 774704900767711256) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 954857685043019820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448837) (lf 1117018059967332442) (lf 5436448837) (lf 5436448837)) (node (lf 1144045712696983758) (lf 5903633724897170210836) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 385035) (lf 1026932871938015256) (lf 385035) (lf 385035)) (node (lf 1351106279510409228) (lf 8412724202890844700724) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122609976631447) (lf 134699302060040) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061709118554334) (lf 909815092638990368) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 118209782210711) (lf 8486313007608072929308) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623129) (lf 918836584605384762) (lf 8120623129) (lf 8120623129)) (node (lf 1144037465621446862) (lf 1130494776672829472) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326251) (lf 1071978764487688286) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 8486313014205142695976) (lf 10805829787) (lf 10805829787)) (node (lf 15369543875) (lf 9150621000632472748108) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 1130512371275055172) (lf 62129454243941) (lf 62129454243941)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 92365016858648) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 8412724198492798189612) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8634112177562782056544) (lf 6375989319) (lf 6375989319)) (node (lf 140753663525040) (lf 7305703369191469744150) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 3288473609) (lf 1035945568885194776) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 8264979114614571089974) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 1130525561656688652) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 972868785957175334) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 8265060165114212745244) (lf 2214797333) (lf 2214797333)) (node (lf 137451705688218) (lf 1035930175722438714) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709958062240) (lf 1130500274499485732) (lf 123709958062240) (lf 123709958062240)) (lf 3227973)) (node (node (lf 6509830169) (lf 918826689000734760) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883331) (lf 1117009263874228308) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245291) (lf 1130525566756962392) (lf 131407546245291) (lf 131407546245291)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 837768490630152216) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 9150404814656219037748) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 9372063007504822370404) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1071939182068891670) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1144037459110920216) (lf 10403094675) (lf 10403094675)) (node (lf 97318323159184) (lf 7896161326730020814902) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107521051) (lf 1130488178931875862) (lf 6107521051) (lf 6107521051)) (node (lf 3162383) (lf 909823888732012592) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 1026906483659063324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866527) (lf 9150666026733141884986) (lf 140200551866527) (lf 140200551866527)) (node (lf 8634112179769926238370) (lf 1130514568285077542) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445)) (node (node (lf 11476983971) (lf 8486511172588747358248) (lf 11476983971) (lf 11476983971)) (node (lf 14564253833) (lf 8855491114249139077204) (lf 14564253833) (lf 14564253833)) (node (lf 16175177901) (lf 8191075019440519381000) (lf 16175177901) (lf 16175177901)) (lf 1053941277911760948))) (node (node (node (lf 80999653353768227677749252) (lf 100061598367768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8265096207105371308084) (lf 102815948431523) (lf 102815948431523)) (node (lf 1098997070630109380) (lf 1103469878763061256) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056379) (lf 792721500716531744) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670533) (lf 7527028272577902870556) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 1144014369366687798) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701915) (lf 137998776467478) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 8781650082664010203198) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 8855491083462813499420) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1035940071327088716) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 125905692598437) (lf 7896017206044386557996) (lf 125905692598437) (lf 125905692598437)) (node (lf 99740291233317385855918090) (lf 9150593984532266614870) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332567638062) (lf 7305631306099873546252) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1053944574500093963))))))
set_option maxRecDepth 524288 in
private def p39931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278403a82c11fde3e8c11c82491fe300e40374fef9a7e33946828d1d1a9e030c2218fe702663f0a7f3c16f02e2024c0208cc89f47093c3e989e1058201d40d181a9035a06c40c580a70d060ab47d18d231a1633ac6c484431f82322c01c809302de04cc7e18fdd818a36127e1c04f1f853f06027802b017a04c40308fad81463e767ce86c89f47093c3e989e103aa068c0d481ad0362062c34182ad05263eb433f867b06ca0be47d14fad8186031c6984fa3858201d433e83731a06338c69a80db009e110c35c80a31a5a1b8c5cb86bd1a561bcc246811893c3068c0d481ad0362062c33f867b1ad634246748d791a420aec03980db009e110c06180a30dc61af43798fdd06c91ae616080750cfa10f42da8a3704f21c6435c86e10146030c68184e11a690926124824d19151f4e33f867d1371093e341867f0cfa1f4c7d68fe3049e0ab44dcc1df051d093e33f867b06ca093c7f18f991a723e8c7d68d5305f20c1c680804f02663f9c08886ef0d6a1b244dc825f194600ac05e8060937336f417c8fe3060e34040278f991a723e8c0998fe702221bcc35e86e3049e1f4c7e082a31afa01d4340867f0cfa19ec0628367036237142a08f930a62028c4f0827513713fb62bf83c89fd719fc33d8fe983520d9a7f3c0d501b63efc68d424f9f5a354c1278dc69fcb062c1b34fe38cfe19ec7d481ad1f6d3f8625281229fbf0be41b24fdd85f204cc0884fad9f52068c7d68d389fb7064c0884fd782fa3f127d6cfc10fa60aa47d64fc780aa01ba7e0ccc10fa63f547cc8d39016e01c43418fd71afa0ac47e38fa9015606c40d681a91b8a340468d818502e63f04098812b1fb53f0606d804f1f263e8c33e867b1f82028c15e8d6904b608c417c81110dde1bc435a86b90e0a1bf40e0815d02b613fc13a89829fb733746518047173d3f1e7d48cc10fa63e6469c801d1f7e346c0b98fd71afa1a0c15881d91ad20af40288021016e3e8c038867d015e06c40d684131b8a34046db8f9301b613847e34fd98f661bf27ebccc10fa63f547cc8d39016e3e8c03882910cfe19f433d82a1051e354c00e802100623efc68d817300fe1b4c35a86fb06ce02bc0d881ad082637146808db701b613840ae4fd58d0619fc33e8fcf055d3f4e33f867b1fa3029c1b34fcf85663f360ed828e9f971ec43a04fc98866014c0cb80a30dbe1b8c35a86bd0eaa1d1422a84fb07813f1e0ae80a30dfa1ecc37047d38fa63e660d18fa88fa71f4c10c8d7d1a723e8c7d480a7036206b40d48dc51a02346c7c981331f2e3e6406d804f00ea19fc33e867b1f82028c137827116ba056c5a086fb09fe1ad438281c09f83036c0278fc09f673ecc3734fc58cfe05a27c7c05700b20c3c7c74fc381b6028c7e0c6df0dc21b8c35a86b90d7a1c1437e86f30382057427d81129f7f06a47bf4fbd81ba04827ddc6bd1f731b340334fb58dea3eae3c687149f3704440308a2d8dde1ec436447d39f521f4c5168fb48fa71f4c7d582191afa19f432680a7036206b40d481a31b8a340468d80db1f3636dc5cb8dad095a12345154fb7861e0d923cfc7b90f3d3ed633e867b0c9a06c40d681a91b8a340468d84e11b6e2e5c6d684ad091a28c27d9c21f0d861c5a516c6810cfa19340d881ad0352068c6e28d1b0a0a13fc2708db7172e12b42a08a2c9f631eec3c1c7b50f053ebe38b80a30d861b9a7d6c3731b193e8633f8fa0843319fc33e828a8423084400982189f57062c7d4c67f1f4f19ec1b34fa3831619fc0c6818f1f453e960eb821e9f47340468d8fa181c605b27cfc0a30e4e3e763d886de9f37346c69c8f971f2601cc33f867d09c228dc508827502ba1bf435c86e101463e660628dbc9f2f05bc0b8817319ba33047cac04101253e4e33e843f08763e466d68b971b6d3e3e33f867b01560daa7c6c0591f1707641184f898d021914339479980b2076411946c78d8e1e627c3c6830c96191401e803f0af53e1632d86931e4f3c9c3374f818c9a19147c04f83819e01ba7c0c3ad08fd3dfe33f816c9efb112c2944f7b8cfe19ec1b24f798cfe19f433d861f015e0d9a7bbc6a70c121a827b5c6571ed53dd60f086509ee7194c26a86709ee3195c3454f6f811210b27b6c65b0d293dae1d3847e9ed3196417a4f67899e19da7b2c6530d5619c233bc6530ced3d8e7a280229ec3010c1094f5f8cce1a527aec6530ce53d6e06982de8ec31ee43b0433f8cfe0cfa7acc01d003e157a7abc089038a06127aac1e305113d4e33584b9021e123a7a8c7b70f721e4a7a7c6a50ce53cce1a08ba383b60a225cfc05501a209840374b99870e3cca5cbc445070e104a5cacb95172e167c2d58b9e972f2e8c2d08b9c972b2e645cb85a5172919e63568678868319fc1a04f4d815202bc0e44f4b8e8e3d263c686f49e8f02b40114f4583ba19427a1c44708253d0606781a1038d3cfe31a844f01613cf6070846e870b0e0c1c28650839f037408341cb839e029c0e54f3b89ae19e233ac6530ce93ce633d867d0cfe2d7279bc7411e6b1ec43aa4f33888a102a798cc9309c23272291c659040615f228fc523015e147a797c20d03f6008a796c1df050d3cae3d387778f6a1dda794c1a703520c32324c64901fa0bd2793c7a51e4b1ee43db45f188ce11a401145ef8bde17c4051462f85a218ba791c2eb068a0cd2790c2d10535) (ReplayFast.packedGroup 6 0x9746a050b7852e0a546a082611afd403633f900d1a1a3e8467690b91a4a067c0b68fd701be32d466880b5025a42da85ccfa119da02f409890b69f43069c7d050b7a16a013414880610d921b2c3d887b30e221bb47d28d5901ea32d414b82951a82096c6bf40f58cfe42cc66880f502de05a40b580a70022024a859c67f216542d633f8027005232d466890b381be05fc0b5500d809a01d433d867f1fd60d9c0c581ad0362068c66f8d171a0602f409881110dea1e3437280a3132b10fc21d843520d6344a4c8c0cb1f45263e098812d198e3f5c65247b78f721edc7b64989859219ec33e909d1312093c8068995131e17b48048990a15f34242da8d12a01b0b244c48249047e09546b349898cf619fc4c483669e633cc463e4fb78cf6262e34086830cfa113c8314989a13a19ec33e864d015e06b40d881a30c3e3edc2c984ad201a42bc4ca898b0a0a2622858c0db20e542be12a83731a6d42b612a8dc2a13b19ec33f8365213a42ae33d867f21530c3c853c1ad06cd4296325867b0cfa428e2cc861ea1430ad415b8d54a13f000c032509d8592426e81390998cf619fc1b2822d1ef1425e01d908aa0eb10fc21d9074a12b092c69d509381924102848c0df1f7d423e0538f94a11b42348478ca502e232a2847c17902e63312846ccc71a0605dc655508b80aa19ec34086830cfa01bc05490638c7e186a7ffd06319be063467145fd9ffe17f283fc11101b6035c66245fd80a21b9438a80a30bfa089a82fd07f20be32c2844c0c900dd421e33e8d73172e35c2842c1d70b0e089a841cce9199a3224840c12d022141fe14c82951a7941f63d186cca0f719f46498b971921416e028824120b541e62da8d5ea0ef19f421e844120eb357c5cb8d5ca0e7013c0519007023141c633d8489091a14a46b2506f818e028a836c2ff161d41ae33e9069972e369a833c0c3017e3202832c1d30441418e0c781931a051ca638c872905a941860b7815ca0bf0a4c656505d8cfa19ec58c8b150be62c3a813d033204d416e0148060a0b319fc33d81a3061e0daa82bcd5f0b0e369282ac7b30da93e7e7cf82d4a0a719f46838d130b0e2e5c68850519e4a1dd2827cda7204636e23cfc5690c861e7c3ba504d8be617ac617504b8086024a824c325152d40168028712a047112c8115047831a05cc0518081208b1b7c3d886d2a087011404b50418072024a81fc67f0cfa19ec5ab85ed16a140f601c803b030d1ad601386c300ca0884364800d0d6a1d041e14ff7887a11046d246c58e96028c36286e88d871c4438b86b50d861b243a48ff6a0771b8c0514fef9fde0aec33f8ff31a1235c46ba8c890882189c6128b5302ae1af605186df0dc61ad435e86c90e8a3fde7fb8064a073028c81bc3c30dc640d63d18744a06706b47d45031854a0a2a817c05100a63572630c075057619fc33e902f086e189c6308c2516a609cc16a87270d6a1b7c38880a32056055c683502f8cf635846d3902b08821c5c361874907860f1c1be84891b5e111c294502d83a20a3a815c1d7044140a61be83c2a04f09247dbc67f0cf63eda812c37d091a0f22811c67b1fc940762c383c2a0230074147500b80a219fc33e821f1f4a07441478d6aa0073f5c6914fe5894614a27eec67d087a11044f8cd83172e360235cc5b506fa138420042498cfe19ec7f2824f13e24044124867f0cf6405c7ea867f0cf60d941b382f9060e06c40d486b91fba32ca35cc2c100ea08e480e8295017240348018443009e028c36f86e30d6a1af439386f305aa1ae4312900aa0432e5c6d449f184923f5410c824f19623e644f8501184923f5410c824f0cfe19ec8088cb1202e27c280fc6f30221406606a80db1f7e34224f8cd6b017201c415d867f0cf634841b28367060e062c0d881a919d235e44f88d08a023093c1248fd500b219fc33d8075058240647cc836506ce0be418380a7031606c40d4901d201a110c05c82952006013c160807501461b8c35e86f32022044435c80db1a2d40460978133198e404c80846b9809e19f408881170012036c24686b91a222e5c689501d9956329c65f8ca90186013c099844301b6400280dc06100020442394c7b30e51406612782490cfe19ec6598fdd202f068c1b35013807601ba7eec2c100ea19fc33d8d2306ca0d9c05b8307031606c40d48ceb1b12342c4f8c133088605cc7e1424984921f4c127867f0cf63f4c7d4818b036206b40d481a306ca0be44f8825d1fba338c1b98cea9fbb3f742218ff3009e404c6918d0b1ad6322c09980db058202f48005015a00e028a809cff305760dcc808c04f1a06320406d80bf026e400680080a29ffb1e8c3794fdda01a36224f8cffd0fa6076402c823313e23f72807c3731a5540361b98d3493e31a04341867d0c9618dc2ca8b9706e6348469b8d2d0c4a16d44f8500b99fe04cc69b50098d061a0431b50078de640163d186e29ffb1f4c02180591ffa3f72801c37319c540063728fff9e9204427fec23900de094c12a8ca09fbb3fcc6918d0b1ad633ac6c482c1009e036c099844302221bcc35e86e31fba028a395c6c30e553fee1298c7c9ff3064c0cb8cfc9fef00141e14ff58b6a33ca7f9c07300ea34227f7c0c7017e325a124c67f0cf609241b34fa383023e524f0c7b10ddd092634187d3055a016412780a7031606c40d681a90346)) (q (ReplayFast.packedGroup 6 0x191458482f515cd2c2619080f495cf03d432286810cfa21bc19790c4949b33f43478d00942b028c502cf9d00c5051e0088039031205aa09ac13519c6051c63d4135827204d464049f399f234cc0988c989377029c055901293630df41e049a187a612b2423c0a7033e0b7c1548188867303d433e83170652221a07ac6450cfa19fc07a83391376067c0b680df108e26c418982f51341211e423810d061a19fc19c89bb033e3e9a4ddc67b0cfa03d44f9867f13760d2419c90171a191ea63d587a8908f19f407a83390cfe26ec33d89f30692405c3e8cd0d1f4233b219cc67d0cfe03d44dd867b13e60d2433f80f5140a0ce46818fa1212206a47df816919c6331c00881890cfa1f444239089025a320219cc67d01ea211c19c8a050cfa03d43e8813f028a28547d08cc518fa00ec7e9806e942b337c8488cc28ec71d8c3b987be867319f407a8338940b34946868fa101ea19f467683398266211a07ac0f502560ce450a8a4d140a282e5058d249567104c6c94a0b86e635fa502cfa10cfa19fc0cf816d1fae007406f828f0c8a1a0c33e82af061a0bd45058313140929a61478d6c949b3e84399c30d0a1319f433f87330a123ce250ac12b1a160ce41b68d0c8fff014433e867f1f4a087c8168d08867304ac7f5909d1a1504ae07a867b0cfe04ac7f480f5025619ec33f836501ea04ac33d867f06ce06b4187867f0cf60d9c0d88d17035a337c0c58f991a06096c12f90990fa6341463e824f1a123fcc22182c11f8104ae09586450c9619ec341867d067234343ff82d90e660d24637830b04b608b468c857718ca167c62d47ff86723434095867b0cfa0d245264733868a19ec33e834916310ce67d0830d025619ec33e873305b229345058349067233b2399c30d025619ec33e873306920d1458c4733861a1914340867d19da0ce4505873303fe19cc6cd8b09162e16ac58a47338cfa19141798a5b0646221a386cae709da2c0219cc6450d0219f417f83130636356412d82f3218904ae322867d0cfe3ce450a82d902560ce47d0830d158a0d3467682ff06263564534825b05e5141e2cb859905db113430d412b8cfe19f45ac8f390cf60d941b380af035206b430d824f0e1a17cc1168b5081eb19ec33f82ed1fd20bb41488219025619fc33e80f50ffe1ff433d8d090a0e341c38682bd03ae06b413e836b0e360be43d187131f49141e322864b0d0619f433f825b1a0a0bcc2bb850714d11c3666f867d0cfe341c18782ff15890bb609580f505da0ce2284c34d15890ce66868f390c8a1a0433e867f069a2b14185825b05e619cc534832516b50bb632286810cfa19fc7d0830d158a0c6c3398b5a825703d4095833905d9141e0f78b4a86730a4410c8fa11e7219f433f830d158a0d346bf90c31ad90bb6095826fa1763432095d0270cf619fc1b28367213206b418740f58cf619fc1768fe90cfa04ac33d80f516320bb433f90a90c8a192c33d86830cfa426c12d8ab31a0904ae14882ed043234241378ff31f1e03d419c812b0e661cec3e0850705260a5c6858ca91f320334681903319be3ffc02781330e1a1db438b8fa51a0e097c63e80bd00563f04030842f0d9202c43d881b10dde345c28481168e1b3e646818cdf0266013c7ff80cd0cf619fc37b870d20fe045c020809302de1bac0e080bd06ca31f412f830e8dd7199428086948a0f0a4417682191a1209bc7f980f50cf619fc68290a70cf619fc1b38cdf0cfa062c0d881a31a2e340c09985070dd62be2283c04f0a0a141c08b86f50f1a1b9438a80a31f4a02f4683825d18f90bb607a83391a1a3e84676804f052208646b6826f1ef635647d287170eda1bdc33e831115f20bb48638f7f031606ac0cf8d991a4a14140998116a18f0ce407a8d0d1f4233b40278291043235b41378f7b1ab23e9438b876d0dee0bb409587330e761f0406a80df19a204bc08881150336199434a4f7b852208646b68fa1061a3dec6bf90c3852a32d41b983371a493dee322864b0d0619f412d8d4105e615dc52d81ef161103d619c8f7b01ea0be48618fa105fe33b2376cd93087a367207acfa105f2430c676804f052219f433f8d59218e350412e81d904b632341468d7f216a04dc6b680bf052a018465a86cb21661ecc66886ed01ae0c4c07a50c79f420be48618ced0522191433e867f03ce0bcc8638f7f033e0a2c6928d6d02660a5c65a90b319a20bc443750c78c8a079c17982f921861a0433e80df19a20bc418d90c58ce62ac2861c67b0cfe06a41b54f7b8672343417c8f7aa1830744146412b867204aa85ec0df02d90ce619c8345069242f285fc02d00c942f633d867d163242f468286450c9619ec341867d15670bcc559857703de316a85ec3430616096c85dc36d1a15403617d8d0686730d147d0834306920bb219bc19f1fad0bb633d867d061a2c62095c33706720bb417582e904de04aa375c30f2132096c124412b852240340958feb18fa42ec3758ca9052e0a5468282611a1542ee7cc8d031f52062c0d68cdf009e044437a878d0e2a3e941b98d0704be342a85cc67f06cd1bae33d867f0dd6429c66f46eb825e33144c881331a0504ae1488d0d191a3e8467690b7196a032482090b302fa3344692812b1f4233b4064904102fa34940c790b319a2013c08886ef0dea1ec43c686eb0e2a03d47d280351ab2) (q (ReplayFast.packedGroup 6 0x437c30d50e185fa364a86fc6810d0618fa816c2f911e206a4026902d05fa3fb2867c0af009a19f46a38b97082635141bb848d07813fb605780ab0cfa364c5cb84131b2200841bb848d1fda08da816c7d311e2053407a81a9205a16d4833c2fd1ad940b617c88f1035201348169067219e15fc81290d70b260bf46c850d785fa3672867c0af015619ec33e82370c3e07646a9506780ee1f4c478819f0352062c057867b0cfa433c30f80770fa601342bf90250b26364469590671ae1433e6ce8d391afa419e15f8fc0a05b02ac0268239046208d40ec857f204a3ed46a982511b8d3ed62c98d4504a236aa478cfa1035233b40cf884786de338a10ec57f046505e6298845a813f053407a819f035606a47d0818b015e013433d867d0cfe086c188809f043a338c6768cfd017a0b0c86488f1219e211c0518ca70dbe1b8437180270f621ecc3d186d30d6e1c4c7da823b19ca27cc67481d702f2089c0b5857f02de187c03f8d0104e61a3c5654fb58cfa19fc7d2821f205a33a2478cfa103520874676819f19c60dc4675421d833e017410e88f1131f02f48338d2291e3087404f8fa10352086c188814d01ea067c0d5818b015e01344788241047635fc6c48d231f9a430c3c690d921b923c604f819f03563e840c5804d21ae0b0c2f788f10262331c69a90b3195601c47cd87170eda263a7cdc67d0cfe3e9410f902d1a4117be02686d10eda1c5c10f800900063e6a10ec09f033e06ac0c5804d0cfa19fc10e90d705863ed42f78d3502621b443b687171f4a087c80dd02d1af11b4602686d10dee406a7dac21d21ae0b0c04f819f0316013405e80b5195642cc84b8cc71a4204b406b8fa51f6a04422f7c21d21ae0b0c04f818b015e013433d867d0bde1e343728715043e0894003857f0146187c577c4431f2517be10e90d70586027c7d081a904360c440a680f5033e062c057804d0cf619f486f90d915de26d43fa90e105b2186c58d8d390bd617bc802d0050449438633d867f1596086450682731a412bbe04f8fa10352086c188819f035602bc325867b0d0219f4347850509fe34e430f85990a820f4c57750df843a435c04f8fa10352086c18890dca1af027c7d081a904360c440cf81ab0316013433d867f216a34946cc80bd0262018436486cd0d9e1ec43d1878d0dde1c2486c8111022e2bfc06a850121ad08760d482471b36067c11d8247043a027c7d081a904360c440a680f50356062c057804d21aa430c3c690dd033e06ac69b90d91b85437633d867f15fe0d2455e50db9a5a2e5c69550d98e161bd40c5804d0cfe04c4088811701aa13ec86bc16b02de070286acd5113e635ea869cd2113e6347210ec0bd1a6d027e0d4821d0606027c868c2471b3508760cf81a91f42338c676821d06e2431210ecfa1035633f486481a919da0b0c0cf8ce3017a062c057804d0cfa19fc86780a30dbe1ec43698847194e009c10e88f11986037c0b5816f010210542078cf3083633da10ecfa1108e329c01381ab19fa43240d48ced0586067c67180bd0316013486780a30dc21ecc35b86df0f621b24369814d01ea029c33f8061047208740bc816b02de01fc1f9c29105bd05e67d0819f19c602bc33e801f01aa037c209800f198633cc1f981790101211e7d081ab19fa43240d48ced0586067c67180bd0316013486780a30dbe1ec436490b3198600a409e8061047208ec67288471611433e03a807119d2433684b8ca6a19319f421d843f19e62e5c678409f833e06a4026867d0cfe0c0c85a8d25017a04c403086c90d961ec43d986df0dde1b54864809f056e0af46bf8d6d0432425c1478291196a007403f816f02d543260d4819f1a4a04c405e81ab1b32062c026867d2192334406b8113091a36445cb8d9300ee432e21d80a2a19306a40cf8d25017a06ac6cc818b009a42cc65a80710146431e21d8435087e41ac6c950c59afe0c0c67548479f42211c67250c3857a075c03a867b0cfa1b9438a80a3044e15fc2fb861f1f263712853c0db032601d4199830302b63efc7fe86fe9f9b19f433f8d3f1f9a35aa84ed09d1a3527ce0ed89f2a13b0ccc6be509b8826360a39fc7a30e7d426639b874aa12f19f433f82a30515424682280a2a097028c8258454a0ff028c22d904b9e6a1b7a19bc0bd016a347c19b8caea06735ac1998d7e93e719f433f82a1051923c609688f0826b04d44f945078c9619ec33e8506a0270ccc0ad4feb809a02d47f54ca5804e00a46648ca51612333a7fdc0a705bd3fae03f806320fa1b5a7dfc0db02213e9e19982769f3b182c7bdc6810d0618d2662c67f05be029c06681691efe037c0c44143828604e46614b158d0619f433f8ae7851e0ac24c7c6e7014610d421d843f20d634b2397c7b50e5d25fe33f81691efe037c0c480791f42263c66188f1827a338a07ac0f51f420ce433d867f1fd20c3207ac0f51ef6342c7fd8b151a063dec6858ae7198a03d411c86810d0619f402a803b2112061484b8d151a3618ec31388f1036e25fa58acae7198a03d411c8b1518fa3e3e02a803b1f053dee5738cc501ea08e47bd8055007603440374f7b962a31f279cc6f50f1a1d1c1e34d338f461d141e14c6f8eba319639b86dc962b2c5468c46db8eda1b6a62dc027005632a45adcd051697033415482de962b096407a4b09819a0aa48254ae781d6) (ReplayFast.packedGroup 6 0xd941818d0d01b604340d9813103160134295851f0912044c37787b10d92263e0da809f030a05bc33f867b05f20d941818d0d021a06cc27c8131017a01340318067005608e4120898f21891c1e33d86ff0dfa1e8c3d986f30e0e044c2fbc1c105971224295851e84e319fc33d822305f20d9417e8d58844704c405e810d013e062c02682710446341c0398fbf0dde1bd43d8878d0da61b2437285f701460b2c69d86d98056093403042cb817a029c02682cb00c200940138caf1612024c6ab82a521410b2e04f8d0700e602f405382390596355c58482df195e0a44368c027180117de057864b0cf619f483b90751ad2359430f81b10622356486e850907ee357c5cb8598844704c405e809f0316356c2fb8d0b044634144f98d09057a17bc1238d18844704c405e809f031602bc026867b0cfa08ec0e985ef0da20b143b68d1b0e2e088a2fbc18b1ab61b6409880bd009a01cc7df86ef0dea1ec43c686c90dca1c542fb8cb316b6009c11d80609ab704c405e8241056e17ba2fbc04d0262062c7df86f50f1a1c5437787b10d9202f4057867b0cfa17dc6ad85ef00c20b14001802b11e2088e111857f0c3d356e11d824721a930060b9807e91e335f44f98d528bef0134098818b1f7e1bd43c6871d0e2a1b9403980bd015e029c33d867d03ae0af405185ef044e08e42bf82df0c3e0a4413c8277218617dc19981b11b391b6609880bd0316013436c80731f7e1bbc37a87b10f1a1b24372871511e208e4120823b048e2d6c5a58d5096b7062c057867b0cfa3f340eb82bd0146089c7ee857f066f187c6c64271836a027c0c282710db201cc0da809f030a0134098818b0db23efc37787b10d921bd43c6871511e208ec12082390de61e8c37f80db02de0cdc0ae815b09c2263c7e68d8904da06c4819498fa12e2d2c6a78d3d0362429c6a048f1826202f40c580af009a19ec33e85ef00c20adc15e82c5000600ac7e68223212e15fc30f8d7c8db304c405e809f03160d1c2f782b7057a342c84b8d08868f027c11c824104760d2a19bc16f026202f404f818b009a19ec33e83370f1a1bd43858fbf022e070468984890a562e5c28f8d11091a345a19bc131017a1b3c19b834686972d6c68543378dca06d404f8185017a062c057804d0cfa19fc0168337172e103c21180911b3e368414584331ade0af405143378056351c1a5823904820cda1a5c131017a062c2f782c31fc6364a1a3c04d00c50cde5a58d8284e306d404f818502de04c405e810d031602bc026867d1a0e01cc06d8fbf0dde1bd437987b10f1a1e8c36486e50dfe056c0ae82711abe103c21190e31ab509c6039818b09c235940d883111ab214241a383f70145027e057867d0cfe3e840d481ab033e027c478834b04e20c4419b8d591aca347c87490eb1aaa08641478291003a00840b5841302de357c03b837121ba355c86c90970f1a32bc36c807e84e323c40cf81ab1f4202bc33d867d0fa643d440690e104e12036340867d0c9a01d403b8d211ae6421c5cb848d095a15046ba8531101909c687a87d3069623c40cf81ab03523e840c5804d04e235b469080bd0262300405186e3131e1e8c000901e98031f4c69080af0cf61a0433e867f0c9a0b1c6be861f0b2615046ba84ad1ae214c42468c0106a62cda4c7c8f1033e1f4c6908131017a06a46b690f50696062c053804d0cfe1b7c37187b10f461b4c36486f300c2044411c80d506e205ac6b5816f05be43f4148807e84e323c409b90fb069623c40d4818b009a09c400090b502220afc80a4271a1f643d41a588f10352062c05780ab009a19f433f827102d6007400f80d50826044437786f50f621e3436486e50e8e01840518239057e0b041198d931b3a15fc2c990251b2109c60cf805d04e2263c0d4827121fe05bc87a834b11e2053407a819f0316013405186df0dc61b9487e87b10f461e347f587050de61cd414a8273022e348c6bf81c10a020d6287fc2bf056a35fa138c16f21ea23c40a680f5033e06ac0d48fa1031602bc026867b0d0219f433f864d04e243ec87e80a3057e0b0413a8d251b3a187c2c985411b2a12b46c88531091a2cda87ec34b11e2067c0d48fa10316013433d86df0dc61b943d887a30f1a1c143798111022e035c87e90d9038214041868afea1fb32ac8598cc6a1f7067c87cc0bd21ef0304698427182de053407a819f0316013405a8feb052209c405186df0f621b240308239198943d60cf81ab03523664879c36f1a690d2e47881ab03520d2c17e8d98a1e302bc33d867d087210f46d48dc521df164c30f502d8b6a36ca1a5c09f033e06a40c580af009a19f433f902d066e356468f907521d243ac6aa8219051e0a4400e802102d6104c0b78d5f00ee0d2c3d986d500fe32bc84b90ed86e2355a1a5c6e10696028a875c09f21d241d4478819f1a3e04c40d48d59066e062c0268075057e2852874c027005232bc8598ccaa1cf0134871c02d00c541d633e9074a05b02bc33d867d205a43862218435087e3e4c30f85931b4d40b6478819f0352013481687410f621b24870802b21c6349405e813100c209446cd50e5858e35f2871c2fd11e1438647881a921c20bf46a050e1835223c43e9906705f2053407a80af015619ec34086830cfa0764118823704b6438c87085b520c6435a871c0af0c9619ec33e8b970b2a)))) (q (q (ReplayFast.packedGroup 6 0x1384147823b0a1e00747cd848905f20492368c4431f56062c026807301461b8c3d1874502ea3ebc372878d0ed61b7c3d886c90da61e840d081ad013e19f433f904b20ee1a3c82c84e11ae60a2c84b82910da232ea83bc0730cfa19fc6b6828b212e0a443688cb4a0b33eac3d081a1031614342988d75013e19ec84b89f3030a25a40dc81730e1232b2825c67b1ab2357c6aa868f09c2425c0c28caf02e625a280fc67b1ada35cc34784e118513ebe057804d0cfa19fc1f7841300420ddc1478d55203a421a0bac4431f56062c026807301461b843d9874f0dfa1e840d081ad0c9619f40ba8b970b3a02bc33e87a1035a0684221818b009a01cc05186e10f661bf43a7817508260ddc5cb86e30f461d147d78d1f203a34aa7d7c9bf0f42068434085410cfa02bc0d684430316013403980a30dc21ecc37e874f02ea103c20a86df0f621d5433d867f1f5e1a3c1998b57169214c483585871ac13ebe6ca853108a905d6039844303162c147d78d9309c216d40ba4faf8cf619fc347833309ba2d1a582c67d0cfe2c146924fad8b6a2d027d5c7a1034243e2582cd2d066616d42708b408f4326fc09a809f0316013433e867f19be339c67e80730f4243245828ce9051e076c672823b1f5634041628fad1a6602fc05a90cd19d53eb62c18cfe9f5704d404f8cdf137e33f4057867d0cfe2c14674828f0042104c67984e119ce076c672823b051643243d080730316013433d86810c3e186c2bf8d5b1a660b0c15b8ced19d6416416c8ce319ee150429889d29a673ebc1104b05826a26fc67e90c919ce1e8404f8cdf00e6062c057804d0cf619f415e8b051a02187c2bf8d3304421c5c3b686e70146356e0608cf69a67091c67f4b05826a339c15e89bf19fa432404f8cdf00e6062c026867b0cfa2c1467984e10b6a30bc3478ced20b2338c05e80a30dc21ecc37e874f02eb1004005817502b92c163d080af009a19f45cb841319e20ddc2c383c30e921db438b824304412afe1bb8d32937f04d40d781b119da069442349b58862028a3d0c67d0cfe07440eb828f19d10d1e33e843d0882436a111c28f1a4104d6111810d013e04d427e83471a1a416468144fd834a06c469243479ab6090c0868223026a0d1c6ad84fd06220bfc4da46438f6a1e8432149b5931e036c039818b009a19f44da821f0e2e1db437386f7023212346c88b971b2610ec05180c11b2926d6057867b0d0619f433f82b7057a0b146bf8d6d1b3a0a3c14590970c36008465a82d9082636542148d93083626a227ec0db1ab6088c08680af009a19ec341867d0cfe41641b282f909fa34b427089b5056e0af41628d231a4234e410c90970c3632ac16c8d310852106c4df49b5809a036c27e8d2d087601cc0c58f9b0e2e1db437390f7014513f60c580af0cfa19fc5cb84131a560084246828f0232348437a82bd1f563e921a3cd9920b234d209acd5b0446043404f818b009a19ec341867d0cfe0d0c161830306224374284834709fa01cc09a81b30a0626d46c480bf0bde04b466d8abf15960ccc0aa8d79125e0a3c145818103b60aca55fc18b015e19f455f82250e2e1db437380a307ee17e46d98dc5172e429255fc0af0cf619f458249b58a060c0c161818b015e013433d867d0cfe26d45658abf0eda1c5c1128b058afe17d430f8dc4957f013437b81371f7d26d603982c3009a19f433f833302aa35e4147828b212e07441488cbf043e02d401386db80fe1b6c38b49a18cf619fc4da8349134d140e1238dc2826b01cc18182c3021a062c053804d00ba069428181351f7e1bd43c687150e3a3e6c11c82410476348c86982df0fff075c19987f5852209da281c1a501b601cc2818d2b1a6206940c580a7009a19ec0608433014641cc36f86e309121ec43d1851f0eaa1c4c2958f9b08b608e4120862105ce348a281c1a500e6062c026867b0cfa2e5c24b8d2d0a3e0fdc1fa852b1a62030482544fd9a2e069468143478a120c0c86e82c3021a027c057867b0cfa19fc32684f909fa0d1c34783490a0a346c55d89a10c3d0d1e04f818b009a19ec341867d0fea2c1424685031a222e5c55f8d1301460fd43718add0f4610a438983470ffd2c1633d87f509f2043404f818b009a1a0c33e864d15e612b45cb8d1308760fd456e8abf014641cc37180090f461c4c10f834708512afe04f80c11a2913f61a1810d013e13e40d990dd031619ec33e864d00e6036c2708abf0692055449781c3160a13ec27e8af320e612b40608da1972e36ba55fc4f9021a19ec33f864d159613fc2828abf1576132c2534d5b8446043404f80af0cf619f433f864d1a0e347c82c81a5062235646b28c0109c2357c5cb84131aba12b4010848d051e35541998abb069a2ce2600c67b0cfe43741a2834d168d2d6e148908e8e13013411d802b00c109c606d80730e0e056a111c131017a043404f818b014e013433d867f04460be41b28271060634340398709131e36543598025004e00ac0168cb51a82363c04a8b09084643146c98241056e10c47d680668d67027c68680db00e606d408681b3026202f40c580af009a19ec340867d00c61b243d886b30dde003c08983770912104c28f8d930a860dec1be8d8f07b636424c7c67d0cfe07440eb8a688e1304c405e818b02de2d6c0e087090f461b344c74b5b836a027c33f867b05f2) (q (ReplayFast.packedGroup 6 0x15fc0c586b31b36068c0d681b11a6e33fc21f8dc28d6702bc33e867b0c3e15fc0c5804d0d662acc79c8d25034233b406d848d078e1d1c3c686f5203704dc0894f39831601340d181ad19c604dc12c80db091a019c5168112956713f46cc81a31a691ace057867d0cf6186c310861f0afe062c0268ab309f206c43d08d950262036c35983c30e821d1c3d8878d0eaa1bd422d82cb02251ace002800d0d652ace057867b0cfa187c2bf804d1566051412c80670d921ec43a083c306fa110a559c0af0cfa19ec30d86210c3e15fc0c5804d156606b479c843f81b610fa559c0af0cfa3654298845b0eb21e8c3a283c306ee0df45594f39815e19f433d861b0c42013467b8531028a096422d806720fa1d6221fc04d02623ce219bc135013e062c057804d0cf619f480d8d0b066e35fc0d181ad036209246918ceb1b12187c853813101b615fc6c0843f1e73123479c8112866f406c057867b0d021a0c33e83371fba418c6c64337826a1f4c80d8d6b013e342c19980af0cfa19fc19b8d81172e360c8538d8d0b6a430e26f8b40a14f19ec33e90eea1370afc199800b001a05841fc827c866f027c09a87d31fe6406c6b582bf0316013405186e30f461d14057867d1b160cdc1e1837706fa426a19bc0af0cf619f42bf8581066d41d61b78d22a04312343478b38a03702bc33d86810d0619f4831901a84af095c35ec04d0d790d1e21e8346a037013404f813506e609243e9817506da406a221c0af009a19f46d98b97082636a41bb83c2868f19f41a384432041416634780db09c20574278850ca04311040d28faea03b2e5c6d9501b8fa63fcc0c584fd1a4a34346ce8d6d1b3206848638ced0146036c37087b30dfa1d3c7f685b509c205747fbc4f707fd3fb60c590c701461b8c3d187450cfa364c7f68b9705f236447e4c48d20e52afe09a87d31ada027c7f980af009a19f401581d5001e09e41bb85b5156526fe0988fbe932b3fdc6d684391b6d1e866cc81af19d9140e026806682eb43fc15c8d6c826b1e840d081351a3e02f404f8d0700e62afc0c5804d137e359483a80a30dbe1ec43aa80af0cfa19ec0ba861b0c4205e46b04135957e02bc33d867d02ea187c2bf87a1034226fc04f804d026a345c69a8073017a140c4ca8d51815e19f433d861f0c9616646dc8b97086236ca281c135137e140a4cac18b01461b8c3d187130cfa19fc699902b203504d655f80af0cf619f40ba861f0afe1e840d0809f0316013433f8d51026a340c05e899504460a3c01081d1082634cc03b8d1284473fcc68481d71a6504d66a88abf015e19ec33e81750c3e15fc3d081a1031601340398135044643dc699843b087e436a111c67d0cfe07440eb8222826b01cc6a88135157e02bc33d867d02ea187c2bf818b009a192c33f80bd0b320ef45cb8fc903a2002400181d7051e421c21d84e101461b7c37086e30dca1ec43d987a30f1a1b2437e87130ed601840b0815d044a0d440dc850c9f9334cc21a8fab887636ba6a8c13502ea1e840d089bf013e090411d82471a6e34646c580af0cfa19ec30f864b0d0219fc2cc8d510a8236ec5cb89f30a6236d46bd84e11f270ccc59d4135957e02bc33d867d02ea187c2bf87a1034206b44df8135031601343e88d25131e366403980bd218e43446994abf815e19f433d81750c361e840d081ad137e04d404f86810cfe3e4c16182b7057a1f446928d991ada35fc145909705b2366c0c28cb50a8236541238abe9f2702bc33e867b02ea186c3d081a1035a26fc04f86810cfe341c68f8d591aca0afc15c8d551aae0a2c84b89f305b2359c0c28caf1a7615046b08251157f05cc298890482eb1e840d681750da31b4416282c71ab11b466b482c31b3905d67d587a1034206b44df809f0316013433e867f02ea35a468d8d391b3a37147c9807301461b7c3d886c90da235f414781db1aa6051438446d1813e346c039818b009a3e4c05186e10f661c6437e80af014e19f419981d704ee0a447cb815b02be002c2708db7172e103c6d684151f9236f20bacfab0f4206b44df809f0cfa05d46b28d991a2e1b446bc8333157e10f42208fafa04236ca55fc6d11af2075c04f8d1700e6062c057804d0cfa028c37086e30f661e8c38c874504fa16d46d98b97082636a41bb901c8da3027c68b8073031602bc026867d0cfe0a3c01081db0826353c6d9823b005610f482541759f561e840d081ad0316013422186d102ea2afc03980a30dc61e8c3a28faf20b2347c8768d58a0b3429c82c824104763f32853c1ad034219f433f81d103a6263c1478fcd20ef0dc469050598886062c026807301461b943c6876b0dc61e8c38986df0f621c9c0d681a11a66087c2c382f920ee416469690a189c2300283bc57f0886062c05780ab0cfa19fc6c98d911ada35fc270828f0516008414883d905aa12242f9850ea0b30dc460084e11b052afe3d081ad0342027c55f41758f4206b40d086d1013e05d455fcd0d1a060dc468546d188863eac04f818b015e013433e86d101ea341c82c8ff31a1242bc05185b5172e104c3719053157e344282cc09f0316013484b89f31952341403880270476412e0518f9b8dbe1ec436480648da3110c7d587a1034206b40c580ab009a19f433f807301461b8c37287a30f1a1d14389876b02ea3ebc3688d1f1a4a34b469090d30d1e) (ReplayFast.packedGroup 6 0x19ec33f90d91982408465350eb8fa6431c12d8b091f16436466082f90d1e0d62872c64d077a12b433d867f00f205dc86c8cdd2042330a65bc0ab014e062c09a809f0fa63fcc19b8f39069e431c02680a319a62d6c0d081a521da436c37187a30e8a1b843d98719068602bc341867d1a5243d487290f721d6433c148908f196e438c21450cf813e04d43e98ff304ee09ec0ea8d531a9e16d486750f5815604d419b834f0686027c3e98ff31e72062c02690c70146334c5ad81a11a52029c340868300f20ac431a82e4a1db19341de84ad0cf619fc6be8ce9204235e2694c25b061a3e2a669cf39069e04d404f80af015619f486a841320fe0e046874b5b813e04d43e98ff31e72062c026834f218e028c372878d0ed61b8c3d186f316b634a46be8d751a42334c1388d790d1e14c42864d2996b6027c09a87d31fe63ce40c5804d069e431c05186e10f661c6437e83331a52056a669cb5b013e04d43e98ff31e72062c026834f218e028c37187a30de61b7c3d88755015e19f46ba8d2104e235e427085311ae61154652c415081d2d6e04f81350fa63fcc79c818b009a0d3c86380a30dc21ecc38c86fd066e029c055816f16b632948468fe70666436c0b0800901b209dc669829121bb01140494fe79a4205c46664ca596b6027c09a87d31fe63ce40c5804d069e431c05186e10f661c6437e8ca506660584694c00904ee0a447f34ca582de027c09a87d31fe63ce40c5804d069e431c05186df0f621d543648337014e35d4690817319622c2402080951a7a105401584550372018a5adc16f013e04d43e98ff31e72062c026834f218e028c37087b30e320cdc164815521ba43b469480030056329469e8cad16b609da694c09f026a1f4c7f98f39031601341a790c701461b7c3d886c90d0234a42a081af220243d46718cc7220704b403150f582e243d466151018d0234a42a081af0a5604d43e9809f1fe60d3c8638f390316013405186e10f661c640aa833721ba43b40b786df0f621d5405390e521ee43d46988cab012a43ee20a8454a1eb027c09a87d31fe63ce40c5804d069e431c05186df0f621b2409880629a5304d43e9809f1fe60d3c8638f390316013405186e10f661c640aa83370dc61e8c86e90ed02a605bc379867b1a5206bc28f848921ea43ec6718cc721fb04b408950fb82e243bc66150f5813e04d43e98ff3031643dc8778cab1a4243d468e50f799d2329c67290f5a11e1fd60ea87f4a1df01340988112a1db05cc6908d1d03aa0a5c13b4d29866e0d3c04f815521ba05bc1a181b31a5205c40b990ed0cf619fc66c8cdd19b614c43478b48a1db191406e90e505e60412875c0af014e19f420780951976138465f50e5826a1f4c1a790c71e720cdc04f8ff30316029c0558049008232c486d8cb69a5304d43e9834f218e0d0c79c8337013e3fcc0c580af014e02ac33e8d391a4234d486d8b051a52438e1c08412a1bb04d41de80ab0c96076412d90dca1c308e403250dd8b2a08ca7f3c09f026a1f4c7f98f39031601341a790c701461b843d986fd0dbe1ec43648337014e0b7c11c825b00ca0004013802b02b634747f38caca1b7013405186e30f461d1437087b30e321b7c3d886c9005a0de41e180650afe08e411981d107e609da83ec04d0026009483e50d999fa336c65f80db02ee056a86ac1350fa6027c869c0f5215e346a866c5b5080109c604f81350fa634240c5804d035e33a40988fbf068a09c24b4c67b0d1e13844b450c9831606840d28ce91af2123434784e10a1d431e15f90e4a0ff1b8c3d187450dbe1ec436483770042013401680650786087611c821ca0fb019411c82329e730d3c22084331b79110e0988270869f0ef4057805d0cfa0d3c21c84331b5e10fe209835787020f9a1a7c0af0cfa19ec30d86210c3e15fc09a809f0fa63fcc0c5804d087e0d3c6bd8dbb057e028c69b86e308ae1e8c20a8745081e0f0c1be8db4869f10fc057867d0cf6186c310861f0afe027c09a87d31fe6062c0268d371e72110c1a783c7078612341bb837d082633cc0d08d2c869f3fcc0c580af0cf619f433f87450e8e1e8c3c686e30dea028c15f8d211a1235d40d0845719d2105406d848d081e04646b98357069e13845a34443809a02bc0c581350fa6027c7f9867b0cfa187c2bf843f1a6e186c310907d034a35e42218db8a0fb3ce402680af031604d43e9809f1fe619ec33e861f0afe10fc69b861b0c4234846988443857e116c051852b0dd242642214f39809a02bc0c581350fa6027c7f9867b0cfa187c2bf843f1a6e186c3108f3920fa116c29584430e8a1d1c3d1878d0dc61bd405182bf1a1235e40d7851f19d2122409880db0225110e026867b078e0f0c244837d0a3e110a83ecf39087e0cdc057867d0cf6187c2bf809f026a1f4c7f9818b009a36e46ba8d15035e0ccc15f8cf70d7a04c412882711a9205bc0b98b0919793ce602680af031604d43e9809f1fe619ec33e861f0afe10fc69b861b0c4205e46ba82bf04b21af269bc67d0eb21d743d187370e8a1ba41e180a306ee0df415f84131ae52cde7f98d091a2a0afc359c53120fd10fe057867d0cf6187c2bf8135077a027c3e98ff303161a0433f864d087e03d46868d091a3234540d181ad0362340c2a084ad19be345c12c8531091a1af413a8b36887f02bc33e867b0c3e))) (q (ReplayFast.packedGroup 6 0xd1a7dccd01087a33ca221c04d08851c1e0d781b10132027c09a87d31fe6062c0268d2b19e23ee406d81310e0d1c163e98d71214e3ed22fbc5f7057e0b046c890a71b3917de3e98d6d1ae2429c863415989d61ae40d781b10132027c09a87d31fe6062c057804d0cfa028c37087b30dfa1c647dc8b97214e09c40ac815b0012036c13e8ff51a01056635c84eb04e21b8c3d186f30dbe1ec438281b109f2062c33d8159066617dc69242718dc61e8c37981b1026a1f4c6b682711a413ee66788d711b22036c8094347868e34e235dc7a30d753ed6843843d1af93e460b78099066e027c09a87d31fe602bc026867b0cfa187c8538d2b19e235c40b981310fea32e438d8b090f463ed47dc4f39a18e43223fac16f1a5605c40b98cd519722c2484787f51a892c1604f81350fa63fcc0c5804d01461b8c3d186f31a4233a409890671f7d1ae604c809f026a1f4c7f9818b009a19ec33f815119a61ae40d98d29049e0b0405186e30f461bcc5828cfd203634d2582cb05026a1f4c04c8151013e1ae40d98d29049e0b046698ff3031619f42708f91172e34b479c8cf29f23026404f81350fa63fcc0c58d2b19e23ce60988fc2960b027c09a87d31fe60264669818b009a054435c81b31a52093c16080a30dc21ecc38c867d02de055479c8b051b513ce60aa816f013e04d43e98ff3066e0264669818b009a054435c81b31a52093c16080a30dc61e8c37987450dc21ecc38c867d09c23ce45cb8d2d19e605c40b98cd719762c248478291219d3ce60a98155031619ec340867f1a5633c487784fb0a0a15045a44d29826a026466980af009a429c27e8d2b19e236ac3ac813104b23eea35cc1350132334c3e98151013e3fcc0c5804d035a0d3c19982bf01461ae437087b30dfa1c640ad8001001209dc148809f026a1f4c7f9818b009a028c36f87b10d920cdc05390e105bd334e057867d16b62bbc6d490f120392d6e8538da9086a369a35cc16f026a1f4c04c8151035a0d3c15f8333013e3fcc0c5804d0cfa028c36f86e10f621ecc3aa871909fa1ae46d48dc5160b34d45cb817102e636cc66d8cbf0b6a423c148827a8d730d3c33e84e10bf60dbc6958b97160917ee33e8f9089fb026409a80af0cf619f430d90a70c4236a469581791b4d0d3e33e8d911b322e5c2708d9282a3421c2708d788133027c09a87d31fe6062c026834f1e72026468d8d0919a60b04051409981320d3c09a87d30cfa19fc2fd815109fa2d0435c81b11ada36747f68abf8b6a364a35cc5fb02a219f433f84fd168219ec5a386b9069e0ef404f864b0366093c2fa8595167d13f62fd81510d7202640c5804d157e2d6c0d884fd088633b25adc5fb0d723ce41a7809f026a1f4c7f9818b009a06cc1278b5b01460b0483f8cef81b633a25adcabf0bf62d6c06d8cee957f17ec35c8f39069e054c55f81b120fe34a22fdc6b901320d3c1de81350fa619f432681b5034606945598d6d1b3a3fb467684ad091a364c2da84e117dd05460a886b901323ce41a7809f026a1f4c7f9818b009a439487580a321b20ef433d867d0c9a12b40d985fb049d43ae35c809f026a1f4c7f9818b009a1b7c37087b10f661b2437e815d0002036c671814500c543960a886b901323ce41a7809f026a1f4c7f9818b009a05645ad80a320fe43660d890c99ada0b046ce507f826a1f4c04f818b015e013433e81b3049e0b046908ce91af2123427090ef1ae61bd4209878d06ee1d1c1e04b5b8132062c33d86df0dc61ec43d187050de62d6c27c81b109fa17de3d081310bee43ba5adc6e30f461bcc35c8099013e062c026867b0cfe06cc5ad8cef203704c47efcfdf1f7d33be35c8f39026a02bc055867d19fa1384679841320fe0e0467746b981323ce41a7809f026a1f4c7f9818b009a04340d687a11ada367416080a30dc21ecc3a78fed0d72364a7f6c09f026a1f4c7f98f390316013404c834f1b3a35b416080a3015e02ac33e8fc1882641fc1c08d8e82a302641a783bd013e04d43e98ff3009a19f4326815502a23f040da81a1034606945598ced095a35b46ce848d05822fbc2da8fec9f832afc0d8834f157e093c0d683bd026a1f4c33d867d0c9a12b469485fb858233a46bc848d17de17ec5fa4d29957e06b419b813502de026479c809f0fa63fcc0c5804d01461b7c37187b10f461b243798b5b02e61b64877848d197e2c246a78cb7849a3f0236cc04d194e051458486d919c92d6e0c5804d1566338c246901a957f05bc04c8f39069e0cdc04f81350fa63fcc0c5804d1ada367469282c102e205cc0518cd1196a1b84584908f0f66350414886b70e322afa04ccf39069e0cdc04f81350fa63fcc0c580ab009a0d0c86380a30dc21b8c37287b30f461e3437e87190e8a1dac6698b5b034206945268099196e056c876800901b2036c13b8cc3052234a44c88ce5052e329a65bc1a5034204d43e9809f015e013433e909d066643246748d791ae612342098377078129367f9867b0cfe32dc5a3816101b6293265bd09d066633a46bc868f091a143a04cc16f013e04d43e98ff31e72062c026834f218e028c6698b5b034a0684372878d0e6a1b8c3d187450dc21ecc38c86fd066e02ac0aa90ed196e439487590d901320a4413b90cf03aa339204cc0af014e1a0c33e80930132005402284130849436632683bd095a) (q (ReplayFast.packedGroup 6 0x2e5c34086830c6a3fd2810c5811af5406e05f80b5018235d46c290971979261e01380829307261c4c185eb12f940662c3823b0d79404e1b68d829fef16046da4ff58cf619f433f8b5d0c962d842f5859516ad3fb66db864b0cf619fc2ce905716ad2d266d7867b0d0219fc2a08d2d0a622d22098c04d0cfa19fc3e9828f1abe076c16281309fbf0bec6af4fc38cfa13747dd8b970892103c2098da9082a0ddc6dc8433018219ec33e861b0c3e18842bf84571e6e3eca7dfc5851b85095e05f843904ad3eee26e84df1b653ee61238d329f6b10c402690289a5319ec33e861f0afe10c40608073009a0afc05186e10dc61ecc3d186fd0e321d14389909b1f6636a48538d651a52370a7d9c04d07853e6e1489042813f013433e867f0fa60a3c6b281db0586027c6a74f97817e02d46594f958eaa115a7c8c2411a65356e1b88d2c9a53091c8154cef886a0304026845b09f60f1a669c3c1196f1224091421d809a0744006800303ae0f0c032821d1abd05c60b780a902e205cc66b8f9519752afe6d7843502691fd600d80b08e670d9c6c946d983ae090c7d980a282b319fc33e828f004211242094135809a19f433f8d731b5e1f4c060828f1abe076c16181319a8e027e051823b00563e6a04cc09f0132030468a8099018204d4057867d0cfe04c40d181a502b241ac36c84430e661fd46cc8db31b8a0ccc7d647f58e661b6404c80c102b241ac09881a30cf619f433f87f516822d1c65b868f157d32de0578135013203040ac8b05888636f23fac13103460264060873306663652399c13501320304383c7d31ae91b660ac8099018241ac6d781590262069405781350132030422186b90fa605440d1834f034216d43994443a14e369a1accdc5091a34021a3c64d077a12b433d8d6d19d235e46be848d0d1e2fd219bc67b0cfe40820acc64d026206940d083bd095a068c04c80c1026a1f4c6ad8d7502b219fc6ca8db90666123459a415982620264057867d034a0ef406080b500ba36e465e84e11b5e103c21183e6826343e404cc135013e02bc33e8099026234445cb90a721a904c604c809f026a1f4c7f9818b015e01340ac81310342068c0d285f719a6028c37086e50f661e3437e87190e9e1dac1ac90a7068e057419b8cee868f19f41ac8b9708860d1c58280db02c20ccc6c985b51fed0d1e68083471b39110e6b6908719d235e482c8d7c86b333c46b88d91068f036c138c33302c104c60ac8099013e04d43e98ff3031602bc026867b0cfa19fc1a381b1035e17dc1ac81310e0e2e5c13883370dfa1ecc37080a31f721bb41998b471682110c2fc8d38866f05740af80db066633b2138c0af026a02640d885f7013e1f4c7f9818b009a3ed413880a282630d641a381af0362056404c809f026a1f4c7f9818b009a19ec33e867f0db20cdc3fa8b971f721bb406d8333168e2d040b085f90dfe34e43d181310de6435c7df47f59b5a265421b906a866f1b641ac80af026a02641a381b10bee06bc0ac8337013e1f4c7f9818b014e013433e80a30dbe1b843d887b30d921bf438c874f09fa1fd45cb8b0501b605841998d251b2604c47dd90cc960b33b4679909b21991fd66c883330fe91b661ac80af026a02641a381b10bee06bc3e98fb516090d66057813501320d1c0d885f7035e1f4c8538d710e0e36441998f90868f056404c809f026a1f4c7f9818b015e013433d867f068e0d642fb81ad049e0b046908ce9203204c436c815d0dfe1e8c3798fde8db304d43e98359068e02bc04c85f7049e0b0469081ad19d204c419b818b009a19ec33f816f02e632c45848d3d0056093403086c90f621bbc7ef4359868e04d419b809919a6056404f87d31fe6062c026867d01461b843d986fd0e9e0d640d6824f0db2057400580db19e233a45cb90cd19e51b6633e8f97172e0cdc694809f026a1f4c7f9818b009a028c37087b30e9e1b7c3d886c902b21b646718d2d026e3f0c86646d98cfa2e5c0b7809f026a1f4c7f9818b009a028c37087b30e9e1b7c3d886c902b20cdc0b986d902623f0c8668cbb161232dc6a34fc3809a3eee00280629f2f05bc04c8337013e04d43e98ff3031634ac678817319722c2465b8d449a5305bc04f81350fa63fcc0c58d2119d205cc6588b09196e34f21acc6e50f1a1dac37087b30e9e1c6437e8ff3031619f41ac815f02ba002c69483331b2236745cb90cd1b2534a6372878d0ed635b46908d791afa1a3c28685311ae90d660c580a70cfa05bc1ac84fd1a5236446928b9702e205cc6c98cd1196a16d402083ff082a0252694c67b0cfa19fc19987f5168e2d045cb87358d1e40b227ecd391b3a3e5c199829102c2002413b43599ada34846bc8d7d0d1e06ec2864347826a0264669809f0fa63fcc0c580af009a13f4694875d035a1cdc2fb86e90145056604c809f026a1f4c7f9818b015e013433e81590342068c0d2834f0bee0544669833301461b8437287b30f1a1bf439a834706b22e5c38284eb01b6056a382ccfd09c233ca35ccdc509c217ea1acc7d302a20ccc6d68da919e21a3c17e8358868f027c09a87d31fe602bc04c8159034617dc0c5804d034a334c05186df0f621d5433d867d0c36429c3108da91b4e138422b8ca51b49056604c8135031602bc33e86b9036206bc27585f702b21c143838b97214e1bb41998fb90886) (ReplayFast.packedGroup 6 0x36c406d813902261bd43c6871d04fa429c6db84371b5d09f6679842f057e0d0c04c867b0cfe357c18881d7060609f456585ef0bf209046db91051b052c1626e817121da10bc21e843107ee2c141a1809921ee369a882c64b0cf619f430f8fc30b3105c60a982bf032a13740398099009a19ec05186e30f461bcc0b884df1b4a408c2258cf30a52036c2448497022604e46d84ff78cf60264292852b2201370633d8099043a14a4244804d1b5a3fdc24b80db022604e46e051018cf619f4221861b0c42116a851d04f19ed3fde6d690231a0126fe0ca8073137d3ee602d8fc29a77013433d867d0c3e15fc7dc8dba843b112c2278dac82e3054c15f8073032a013405186e30f461d1437087b30666137404c867b02e214a424483c10dfa01cc00584eb02b505c60a982bf00e6065402680a30dc21ecc38c8d3b09be428c02c86e30f461d1436f87b10eaa1b241998daf043a09dc14881711b06189c274845682e301cc0ca804d01461b8c3d187450dc21ecc37e86df0f621d5436481711fee3eca0b8c0a900e60134002800b00ca056c11c816f02e20b8c696862121b23d32851cd3b077a054c15f8073032a013426f8d5f20ae075c1218d329a77054c15f8073032a013405186df0f621d5426e80990cf619f48518d3b1b6e113c30d85250c4236bc86cc52b08b534ee02c8153057e01cc0ca804d01461b8c3d187450dc21ecc38c86fd0dbe1ec43aa86c90666137404c867b213634ec7da9021078215fc20a83f50836122483e827b0a520a44054844f012e3302851c3bd09ba192c33d867d21b236dc22790a2a1b3054c15f8073032a013405186e30f461d1437087b30e321bf436f87b10eaa0ccc26e909b1a760264026867b20420f041fa848904fa14a40eb844f1ad134ee04c804d0cf634ec86ac44f1b794086026867b07820b2c22a415389ba19f433f8153088e104c0109021051e0fbc84384331ae94086223867d0826008433f828f204140c602683c0a04319ec04c84470a4a14ac33e841306ee103c20a83ef210e361c3a087b10eaa11546ba4153a1aa054c21b843d1b5d054e86a82c7032a13740398099009a19ec05186e30f461d1437981530fa635cc1f88d712046112c674852901b6122424b8113027235da6c3c099009a19ec69d43f18fa635d48108fb482a743541638073032a013405186e30f461bcc26e80990cf643d40a983f11ac6137c6d29023089640c46794d638132013433d8d5d2046112c673852901b6122424b81130272358a08bc04d218a361c6758139022d0fc61638073032a013405186e30f461c4c33e867f077a092c6af905721b2360a125c073009a028c1f8824b1aad34ee29484890781092e36f87b10d92013433e867f051e076c69d802b049601921f8c04d01461b8c3d187450cfa19fc2c38fb5051e36140e88f9082a701cc02680a309ba026433e867f13e6425c145828f052200640e881531f860fc46d24fc38cf61a0422585291f86149287cc0d30a850fc637087b30d6e1b7c3d886d300e601346a28cb900560fc20a9c073009a028c37087b30d6e1b7c3d886d321f200ac87d8d5f195e0df40a950fb809a161c11d8d32a1f31b843d986b70dbe1ec43698073009a351c656837d004e054e0a9807ea1eb0b1c0398195009a028c37187a30e8a026433d8d731aaa43d46b89023089640c467450f58b0e3ed46ba50d589ba43541a180991afa36dc3e990f5132a0fdc87bd0230622142287acd7d0fa635a41a186d1032a01cc02680a30dbe1ec436490d71b1a354e1208d52a06314a406d8303091241ca6a9c04d0cfa19fc0328027005633048188d52a1af1b8c3d187131afa1f4c6b483430da20264026867d0cfe23c411d81d3051e087c00c801d05f20c0c0908d00a1ab065403980990cf619f422785250a5643543e990a70c3635c4878862121ae1d043d8875508b635d2878d0ed1b4a43be2188da6a1db10e42198daea1d70ae41618d56a1ab026486a8fb6a1cb19ec34086830cfa418a870c04d0cfa19fc6ae8d711b024366147824103a2088286bc67b0132113c2948489009a26c409a50d58cf6113c867c5290a4a192c340867d0c3e166480dc05b1f87125c2a18fbb81a602c24dfc0db0db30c0c83944dd8cfa3f0c26e8fbb172e36a480d90cf1fea366436c818d1f3234d236ccdc5058211040398099009a19ec33f80a30dc61e8c37986d91aca0dac7cc82f9060e34d44df8cfc8db30b0422086d89feb433c039819506663fd2867c0c11b712d8633d86810d0619f433f86270c762d842fa8b589feb19f45cb8dc51b521104160804d01461b7c3d886e30f461d1437087b30e321d546dc8ff51f6616046e14ff5858219f41bb800d082209f420a8ff50bda115a80dcfc309ba371433e8fbb172e36a422080731af2406c6ce8d99032a027a864c59d1f53161c5a846d980e60264026867b0cfe3e641b58d3505f2063436c4d9d81323ea21f8c98700fe0fc40a9c153001d17fe6ce86270bfe42fe026867d211e17ac85f508f809a19f484750bf88b6115c27d841507820ddc208508f9f660f1c1bb84fb21f6104283fcf991a61419e04c867b0cfe0d9c6ac5043870240b6066842c8feb1fd42094d9d809a19f428284ff078211541bb84150821093e1278d9c930719ec33e8982a05301346b48d8d1b46090485f4ff58cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x32ba826c6e30f461d142198153077a192c2ce83bf1f6635a4807c5851b8d0efe33d837d077e36cc6db8fef8d1e30a20dcc04d08660ef485286e30f461d1463286e10f661d3c37e86df0f621d5436481950c9616740a9867b0cfa3e4c0dc840f082610541bb8457209a3eca0dcc6810a8210cc1de815300e606e47d990570b0e10046b28d1f0bd605e27c9c6810a82054c33f8dc51a72435c2988f928373054c039804d000a002c1be83bf00c6057469681b9181d31961de83c1078e0ddc1be903120ae36da09ac433077a054c039804d0c9619ec33e81351b3235640cb8c65049e1b442ce8587014630a461186df0dc617b43d887a30eaa1d1422d8501078d3196219815300e601342248d9306fa31947da8fe78b0a366a632c7430e8a1ecc3d1874f0dc60fec051841b057a293665a90971ad904d621983bd00e602640268195026a1b4422880a318ca12244c38073032a013405186e50f1a1dac37087b30dfa054c0a6867d0cfe29341ac809f13e60a3c2468ce503a243ec6734c658dc61e8c3a286e10f661bf436f87b10eaa1b240ca80a90866054c0398099009a19f41e083c706ee0014005841100c605840ae8415066605bc22a90d70a5606e42c381c91a3d04d60ca80ad086601cc04c804d0cfa19fc09a848918ca028c15f82c31aca3554246828f19ce00740914c65826a1224224843301321b8437187b30f461bf43a284091f661ccc4c3c0ad0e970c2c0934135889206542198073009a19f433f8cff01460afc16181351aaa0df484b828b078232bc148874b083631944c34cff809a1b8437187b30f461bf43a2840907811cce39985851aca123467347339b86123467f4129815a1ccc18581288e670654039867d0cfe007406a80dd051e05840ae83331fcd10260ca815300e6002c1be8161066604d20a9c153081202f4060906a89bb403c6c044099b3a054c6ca81530e66137433d80990a5214942048fef2222093c21b87d3091201cc340867f221a0dac7cc82f9060e3ffc2a184971ae233c416090b0a21b054c39984dd0cf60264294852508123fbc888824f086e17dc8865111813219ec33f864d214e36441b58307221f132c2544fef89ba026439981531fde093c21b910f2221444e3aa845aa2231b44886510f8cf6149429486810cfe3e641b5854309320c3a886c40909ba19ec04c87330a5212240a98073009a441e6c89023092e33b46cb80db032604e4867c0a3200e044a7f7c73309ba19ec34086830cfa418c5b0c67b0132433a204c73302a6441c2048fef21ca09246ca46e986ee0df48188dae8813441c26e867b01321ccc292852b0a5212240a98073009a10cc20487d321ee093c1248d6d1afe0b04313845b0eb21d743d187370e8a1ba41e380a302ae2d827ffc14d0cf619fc0c68fff1a4a442e183836aa213132c2a151078e66137433d80990a5214947f786812192132c87c50f7886619ec33e861b0c3e188479bc57f1e6d3fbe1de873302a61374039804d214a093c22084091fde361c3a287a30dc6028c0c6906ba0ce41fc69250679f3236526c3c441077a19ec04c8529091201346c3837706fa40c482b83c6a06319f42094fef858a35826c3c4411b0d10260a983bd0e664294127844109ba19ec04c85250a5614a42448073009a40c42048fef0b0e41ac6ac82c11f32028c0c68d1e9fdf013439984dd0cf6026429484890a4a14ac0a983bd214a093c81884090882192c2ce80731fde419a835c3bd0cfa19fc82b858708263554010828ea0cf110481f8f37878e3cdc22d440988820ef433e86df0dc61ec43d187550e8a11541e083c7082a0ddc2049056a063054c1de8733214a093c220864b0b3a137433d80990a4a14ac294848900e601341be83c10e821d143d887a30eaa1b8c22d845507ea31847f7c15701460b148334c618c4219ec33e867f16ba17cc5914b53813201346c18d5f20ae09046304b258dc61e8c3a286df0f621d54026867b06fa3ed41e085870912355c28f862721b11cce26e844702a6026433d867f09be1cca591c67f207e2d4a125cb2300e601341258d831abe09043138f9e96470aec1628d569643013402e8d6b1aaa09042c38fee8eaf1a0c03c841b085219ec33e867f16462c942fa8b2087cb009c1be841b01021b5c36a87a30f661d143ab902082a7137404c8153016602fc05a80c11b0a40b419983e50bf243248359030a1db0c0c827c5b5158940c62fc834309f219f433f8da71b5e413c8518d6100b60c441819105158a16d46de45f98896369a1f2c4dd02a602f405a80c1197a02fc6c2902d066602cc04c805d0cf619f41de85f90a4a4324818840f1a62108c29c83e4a193016405845f989ba111c2fc5031877a42940b8cdaf1b7a16d40b8502d997a425c6ba4db19afa425c66045f982a6030426f8dae82e30ef4325867d0cfe43246b0415389ba026433e817107de2e5c22381530bf209f46d38b058cf61a04341867d086e418c2fd45f982a6137433d809902e2111c34086830cfa11042198dbd04fa418a0a9c4dd0cf602640b884470a4a14ac29484890cfa104c1bb840f082a054c15f819500e6013405186df0dc61ec43d187550e8a40c422a906a84fb19f420983810036103c341902d016105c60a98333032a13740398099009a19ec0b8842f0a5212248768b051b4a016c811849719e6) (q (ReplayFast.packedGroup 6 0x35e21dfc67b0cfa19fc59d8c17182209d41a98d6c83e31b8c3d187450dc21ecc37e8fb51f6610246c9409f813219ec85c809e82634014051409f813e04c46ca41b9849e0df42c390388263027c0a98099026210bc0dc83bf03e21c246d341f1888236f20dcc42f0cfa06e45778dc5088210f480e911c837310bc33e90a5172e3eac6dc4131832a027c0398099009a04c40dc83bf0da2028c37187a30e8a1bcc0f88d871ac604c404f81b9032a01cc0268099077e1b4405186e30f461d1437981f11b0e19ec294848909f226fc8514709a0460c4460041f18cf602642948489009a31946e041b982a6192c33d867f0896113c86a85f91ac216742c38b3f069230a2098c09f1ac20654039809f037207c40a9867b0cfa19fc3848b971b7a04c41998b410e6a2d1a098c67d172e0ef40ca80731b72204c09890869027016c04c80b1029a0334069902d1a6206140b989688e1f016c32583770b2e0f62384c09f02a60264325867b0cfa19fc2ce911d1b7a161c4098c23167e30a4199868f0bda35e48888c2483e3026433d867d214a186c02d91111ac235d416181d71a7506e60ca809f02a601cc026867b0cfa19fc0dc86d101461b7c3d886d30d921c3c6dc8d611b7a1a3c5a383331aea40b44f9828f0516009c6a48013003a0744148823b0e1207c403f82ef01da05bc0828cd89b3f0ccc65bd09b16c3057c27b83fa8373065404f8073009a11242268daf1ac2369c1be82c301461b8c3d18745078604d62c28dba813f027c09a842f086610dc2188b610bf504d609a8d59013e054c0398099009a19ec0dc85290a4a2d84244852b0da2093c883864b0cf619f41de87ff0b0e16743a08c2918461ec42f691128373054c039844b089e111c6c8824f1b26161c1be8fb51a8a1d0c3d9874e826b027c04c8135085e10cc21b8431077e17ea09ac09f013219ec34081350a5214941df86d1203619ec04c852909120efc0398195009a028c37187a30e8a1ffc37087b30e9e1c6437e86df0f621d5436485250a5619f46ae8dad08aa10540dc840f1b4906e60a980730372106c8668cb9212e35c23ffc04d18c90efe7dc90a4826b065404f815300e60134225844f088e1b4405186df0dc21b8c3d887b30f461d543a78745026a35746af8d6906fa42c4810413580e6065402680a30dc21ecc3a787190dfa1b7c3d886c9089e192c225859d088e02b40a981351b4a0efc0dc83fa826b01cc0ca804d01461b8c3d187450dc21ecc37e8153013219fc09a833302c22cfc06a800b01b6161c1e08cb71a0104d60398195009a028c37187a30e8a435c87a858713e61af47da823b1a8d027e0a98073009a19f409a809f209a367c6cc8d591b22065c02d8b971b264454368824f01461b7c37087b10f661b243a787ff1a89445604c867b0cfa186c30f91110afe35b415e9118a09b19f421a84311f5d367e0ca809f026a054c0398099009a446c36880a30dca1e343b5911d00b6367c6b28d690d1e14342988fbb1a3d367e0398195009a028c37087b30dfa1b7c3d886c9032a054c039804d209a445419981610002367a88ac67d172e016c372878d0ed61b843d9874f032a054c03980990cf6435c88a868f0a1a14bc88f813122220fec2298c32a23f421c6bb83fb07b6105c6b7511d8c9619ec33e867f1b5236b42ce868f18522d1c61788170bd60ccc61991111ae1446e0ca815300e60264026867b0cfa19fc852861b0c3e016c310857f2222446c6b28d55057e0ccc0518b470dbe0f4c3d88b350eaa140422d511b832a01cc16191198486445e02680a30dbe1ec43648065000634ca888c67d0cfe0a2c868c2db0161027e09a815300e6013433e842f013e36646c88197172e11346c986d1049e028c36f86e10f621ecc369874f1a8a00148688d6d07ff16d420c83fea1a319f433f9097051632d4148841b0105351686683fb1ada106c84b8cb48fff013400290d100c9027e217813502a601cc04c804d0cfa06543ff86d101461b8437287b30f1a1bf43b58d45172e027c88851159b6635e41fd9097083632fa886c6e10f661c6437e819500e617ec86b909b221944460ca842f00e635946af8d6921f6122482c898719cd027e33e8b970dc21ecc3a781530cf61a04341904d221a027c3478c2f07a230a42f586351865027e0ca842f02a601cc04f510d8dc21ecc3a786fd032a10bc054815300e617ec86b83fb0666105420b841b02be368c660816f008a025204fc09f1b6643346bc50fb8d1e143a826c6df0f621b2402680051b3f090c0324d4582a6192c33d867d0cfe36a46ae8dad0b3a1a3c5a38c2f18520ccc2f58d71186627cc14582d91a8a08ec4ed47ff832a10bc039867d0cfe11242268da51aba0b0c05186df0dc21ec43d986d30dfa1c643a783bf07f6001484d8d71212e0a2c65c829101050efe16180a900e6105420b841b1b3e32e484b80451ae21ffc04b41b9832a01cc0268005213601946b8823b13e6351209ac15300e60134325867b0cfa0ef42198135214a1b442ce81b91b32356412781970b0e028c6148c230dbe1b8c2f687b10f461d543a2845b0a0231920dcc3bd026a4294368843300e60264026867d032a028c37187a30e8a31940dc80d30fea1b8c3d187450dc21ecc3a783bd0c961674219815300e60efc7d9904d20ae161c1fd90b1a19a106c835cd55212e) (ReplayFast.packedGroup 6 0x10f413e45f795de054c04c84091f86369a21fc00b085e10e413ec27d1b5d002e2178433086e10c42fd90a704fa3692002c09f01320014005819520ce3ffa005c0990cf619fc1b3800b000a027c3e9815300e6013412684430bee028c37187a30de6365421f8d7507fe36f2126c5f9049a35d41f88d9508120ffe33d867f06661a3c5a343f19b7a09362268da680173674002809f0fa601cc026824d07e23ce40518d95001601cc04f87d3000a09341ff83f1809a19ec33e861f1aea15fc6ca86e9057e40e2126c005013e1f4c039804d049a1b3479c80a31b2a1b843d9874f000a1b3404f87d302a601cc1f88703088e43541f98dae8d9b113c6dc424d800a027c3e98153009a09346ca800507ff054c33d867f07fe0ccc5a3868f1b790ffe0028707013d093603984491b5e36546ba837d057e0ccc05186e10f661bf43a78b60800b027c02c8099000a09340ca8fbb1ffd09c6294910f0a4909366ce8005013e01640398099009a09342fb80a30dbe1b8c3d887a30eaa1bcc13883ff087e36647e18d90887f1f4c02c8153013219ec33e867f081214a46e0827d02720ccc5a085b51f86369209cc489009a35c4251849719d235dc06d81390225102633e867f1b5235e46e28b9706663eb46d943ffa14e3fdc6d4427180e60134002809f049a17dc05186e10f661d3c36f87b10eaa1f4c0a9867d04e21b341ff4271800a027c02c8099214e44042988fbb1a550936002809f0fa6054c0398099009a102421f8f3901461b843d9874f001635b412783f304fa364a005c6e30f461d1437087b30e9e1bf404f87d302a601cc04c804d0cf61c0c294848904fa0f04126800b04e11c0e0a980731b8a35e47fa83f31b6510fe1de809f0fa61bec21f8d988df70264026867b0a521494244852b21ed10fe02e867d1af234a421f8db28813001404f87d300b2054c039804d0cfa102479c80a30dc21ecc3a786cd1ada093c1f98fc11b251b36002809f00b202647dd86e50f1a1dac27c809f0fa6054c33d867f1f261a3c5a3850d066614c46904409800a027c3e9805902a601cc04c804d0cf619f430d862108121af47dd8d248d7b13e41df86b28813027c002867b0cfa187c2bf861b0c421f4c02c80991f760ef4039804d00ba19f42048709014610fc0f844099a6e05e2002c0990cf619fc1b3800487e70df486640678cf619fc5a38b3b0a022cd2002c00500ce065413a844b1b21019e002809f0fa6019c79c815300e6013433e80a30dc21ecc3a783f307ff35b46c8824f172e0ffc6c943f3813e1f4c0338f3900e6013405186e50f1a1dac37087b30dfa00140548153013219ec34086830cfa19fc886814f03920ccc5a08b470bda18d45a141c99af2112c6b8414f8fa60164039867b0cfe1a3c87d8b470a1a1224199852b0a62421c82c8d2119d2048c0e480d520c10016033809f0fa6054c0398099009a19f433f8005032a3ffc13a8d6d049e111c6c9837d0b6a35145a08751029e1e8c1f289630d9a32d40c08cd1005205040314005813e1f4c0338f3902a601cc02680a3000a1b843d9874f07e6366412784471b260df46a243f3813e1f4c0338f3900e6013405186e10f661c6437e86df0f621b2400280a902a60fc4199816100020024032827704720fca1f8c7d31af2111c126c6e30f461d143e990d707e235ca002c067013e054c039804d01461b8c3d187450812093c37d80050b02366a002c04d01461b8c3d187450dbe1ec436480590d7a3ecc1268377000a0de46a080631b1e076402581410046037466846fb89f20ef433d867d0c9a12b4676848d17de0f1c2fa8bf4881301cc02680a30dc21ecc37e83bd09f21144054809f00b2054c33d867d0cfe10241998b4721b6057c0b0868f1b4605bc06a80d9070233742088049074e041a204c6e50f1a1dac0a990d70d1e1006296850c80cf027c3e9815300e601342278449089a09d40338d911ae2369419982bf01461b843d986fd0e321d3c65b4275832a065c6cc4067889e027c3e98073009a1cd4051840900e6013439a80a30892113c04f87d300b2054c04c867b0cfa0efc3848703057e364c1be87670c3218846cd825900ce1ec43a086fb0e9a0f042008489091a09d4676816101aa048a033c04d0d921d54033806508b60504013852b19a232d40c08f4c8ecf0df415f815300e601342bf8fb51b361d043a182590f621ecc36486fd0e9e0194200800104ea0582381c09f0fa601cc02687350146054c22783bf0e12112405480990cf619f46b68abf102618643108d7b04b21c0c29581cc8e0701cc026845b0eb21d743aa87a30e6e1ec436687030ece0194286800106a605821dfc681036a14c42a083be90271f4c026857f1f6a35ec3a082590f621b240338065028a04dc0a58141004a009c016870919d235dc6668cb11ade060423e81ce8e6b1124227809f0fa601640a98073009a19ec33e86df0dc207c43d887b30afe1b243aa86fd0c3241f4310845708b61cd46cc8d791b860ccc12c81610002019239ac4150cf619f422481f10afe186437187a30e8a02a40a9804d102625a46c98d9b06fa106c12c83c1196a140439a496982a619ec33f8cff066614045a34813882a19ec33e844903e215fc30c80a902a601cc6b68abf1af633fc20d82590a0232c439ac9db05b2025a384cd25057e3482204cd99057e))) (q (ReplayFast.packedGroup 6 0x1a0c31d809f02a601cc026867d0cfe07c41278d5908a6189c39a82410afe3e7c6998291218107c613e8117000a1a04341863b02a619ec33f81f10c4e30cc1a48b4283e309f43688073009a028c36f87b10d92045c6b4824100ca000c211414f822e0014340868304fa18ec04f815303e21f4c79c8453032a053a229c67d049e36446b68627172e17e20a7c073009a028c372878d0ed61b843d987190dfa1b7c3d886c90fa602a400286810d0609f431d809f02a6053404c8453089610240a780019afa427400044538cfe36b46b8862706662d0a0f8c117000a1a04341827d0c76027c0a983f3089609d433e8153013e09f400286810d0618ec08b83f3172e1b44039804d0cfe07c41278d591b26189c1208c2b1f3e16d4148828b1ad907c60a9809f04fa001434086830c760fcc225867d0cfe07c414781d1084635a420c8d64884701cc02680a30dc61e8c38981530482087c17c8c0083e301cc02680a30dc21ecc38c86fd0dbe1ec436480050d021a0c13e863b013e054c0a68409083235f484e81f0883319ec313868f18650fce3258dad0b3a1cd208bc0050d021a0c13e863b013e054c039804d0cf619f46bf8d811b1a108c0ca8b97058e1f4c6c180a31aae1b8c3d186f30832045c6c4868f07e6114a08bc0990cf614a42518489092e045a229c19500e6013416380a30dce1db43c786e50f1a1dac37087b30e9e09f40a990fb0d1e1224286860108a61c3c1fd4419800a1f4c6ab826d058e06540a98073009a19ec33e867f08960a3c7e68d8903a208ec3478d3307e730bc2f58c3284fb367404f800502a601cc026827d07e61f4c8728175089e112422682751b4a36446b880a30dc21ecc37e87190e9e426c20c83fa8dd33f9467643f3800a027c13e90e5000a054c039804d0cf619f433f844f089a09d46ae8d910586090405186e30f461c4c1f9857f0c3218847cf829118020a2c17c8fa51ae10fce6ae804d2056438213ec0051b021134872409f800a09f481380050d021a0c13e863b013e054c04c804d0cf61ba43e9842307e6065413a824f0a5214943138735091214ac79b43f384fa1ba43e98f3902a6001434086830c76108c04f8073009a19f405186df0dc21ec43d987550e9e1c0c1278d6d0c4e0fcc22b8ca51b251c0e13e86e90fa63ce4039804d01461b843d987190dfa1b7c3d887550d92054c00286810d0618ec211809f01321c0c19980008e0719ec6be86271866116c347852b0a4a35e2374c0050d021a0c13e863b013e0ef40a98073009a192c368859d0dd2028c0ca824f0e6a35fa374c3bd0c96167436886810d0618ec04c867b0dbe1b8c3d887a30d921d1438987ff091214a4374873506b2015c38147358c4e17da381c489013201346b4835904820194001821f05f2049a374c3bd0c96167433d8d7f1aae36346c4868f0b0e30a213ec005013e43920f8c0050d021a0c31f8000813f00140a986810d0619f404f87d303e2092431d842304fa065413a824f1ada111c31385f99b2616d4615427d82a6001404f87d303e2092434086830c76108c79c8073009a028c36f86e10dc61ec43d987a30d921d5437e87190e8a09f40008333049e189c22d84ef08ad00060a98073009a19fc0b08b430002002403282cf04ed108e33d867d0cfe40cc6c68b41168e0ae62f68b4284fb1a04341863b0cf619f46b68d6b1afa189c6198c2b0d1e17d46bc8fb5088e35ca0f8c09f013219ec33f844f03e209d48858ff883e3026433d867f06ce07c2125cd89091a33aa0f8c449000a01cc026867b0d021a0c33e824b21fe07c2125c449013e1f4c0028073009a19ec34086830cfa35b46b582b903e1027e1de800502a6053432586810d0619f404f863b0b3a108c1258195032e093c2fb86271afe355c6c4827d0b0e111c61185b516a517de33d867d186630ac2fa8c2484fb01346ab8fcd04fa161c11d86c284973f8c002809f0846092c1368073009a028c1de864b0b3a1a04341863b02a617dc37485f91aca35646b4844706662c9482b8b228dd30ef4325859d0cfe355c8198d8d0b0e2cfa2fbc26d000a108c0a985f70bf235641ff8d688bf301cc02680a30dc21ecc37e86df0f621b240a9814d0482445c03285870002093c84e81608bef35fc1ff8d8c88473f8c368424b8d06001433e867f029a027c2fc828b051e076c1598291004201cc02680a30dbe1ec436487550bee108c1258d531ad1108e33e8411082a108c22b8627205117e61de864b0b3a1a04341863b164235f22fbcd571f9a40646c6409f813219ec33f844f013e0d9c13a409f8cfe026433d8367013d09f604c867b0cfe0dac17c8d571f9a08ec805409f889e0014039809f1aca36246cc82c304823efc88b409f88920014039804d0cfa19fc13e809f051e076c2fb8d591afe350415b82410056412a2fbc00500e6013433d86810d0619f487581f1814607c42bf843f8c7e186213ec44901520014039804d0cf619f487f80a30dbe07c43d8857f0eaa1864310845b08ae25a420a8d591b2635fc20d841704823e7c65a8f9b1b1d027e22480a9000a054c0398099009a19ec33e8d6b1ada355415c82410146445c36f86e119fe15fc3d887b30912123430c86c90e4e1bf4674862100ca0b54094802700520a446588fa31999001604c809f00b21f4c002842f001610fc22185f7049e) (q (ReplayFast.packedGroup 6 0x5b406f8cd1025a42d4026842f0892113c2268d931b3236441be80628017000404c867f008a2c84022809906a60b6c852800b00b63f0c82642db8cfa19ec30d80010132429c8648d1101a60b7416d8cc4801719f433d80450c36187c2bf800b1026000404c804d214a016c7e19111033a30041888fa11a0e3464161824704450d4e33e867b0c36204c1de8433214a1bec000819d0fa618844098099009a432406982dd05b6331468b8b371a05011600588130002026433d867f0c9a10bc224844f089a067438180451a2a1b346d78fa102da01dc67b84ad01aa12345fa8b3506a6114a381c001089e0674226842f015a204c04c804d0cfe1c1c6888075057e3e840b680a319e2035406f86df0dc633543d887a3025a1b24379811114ca0c0c6ae40458002113c0ce844d089210bc0058813013219ec33f864d008a1ba46898db300ea0afc7d0816d19e612b406a848d17ea2cd4229c35120e5011638187d30002113c0ce842f015a204c04c804d0cfe01147d0816d003a035406f82510afe3ed40028747057e1e346bc8ce9199a1bd41a5c48d21f909461868236808b01dc38187d30002113c0ce842f0152204c164804d0cf619f468482bf08a600140518415082e106c2bf86df1a1e32a430c87b1008a025c36482d91a32316c1a5825100c91c0e000844f033a11242178813013219fc3998d5f0dd2344c6d982c300ea1c0a399c001089e067421780990cfa19fc3ff8fa102da00741478733057e2c961618d548e670df403b8813009a001405186e30f461d1439983c08fff0004227819d085e204c68382c3000a04d62c28d188017204c00080990cfe002c6868fc502da005c06f84a300021f44686867f013205b406f8cd1025a42d407a804d085e1124227844d1b2636643ff8d908017204c00080990cfe04d40058b219a2a25a67e2816d002e037c251c9690161002e40981350002026433f84a30016429c6888fc502da432406f8968801719f44098135214a2e5c02d84a30cf6186c30f857f00160afc03a800101320134882819d209a028c36f87b10eaa2c8488c8d5e96431884409800101ea0fd422b44a38cfa19ec40981350c36188430f857f00160afc03a8001009a10cc37d819d0146128c36f86e30f621e8c3aa874519de115c6528db29027000404c80bd016a03046988cbd1fae345209ac001089e06742268449085e02b400582bf00ea0264026867f01461b7c37187b10f461b24379813514ca204c68a86cd1f4205b467b80d501be2afe24690fd19b129960008099009a19fc6888fa102da33c400e80d501be3354014812d13e3018408889db84720be4118481380020264026867f0946344c6d98fa102da33cc06a80df091a43f466b4135801601d415f8001089e0674217804d01461b843d986b7089a1124409870f1ac204d46d7481380ea000407a8099009a19fc6888d5d1b4a05b40eb83f901aa037c007802919a91c3e000844f033a112421780990cfe128c6898db31abe1c0e7d0816d19e603541818fc88017000404c867f0e1e1c0c3e98d751a12002c7e2816d01be204c8648969819a034c0c44813800234247d08ce90cfe02640b680df199a04b401480f5009a1124227844d0dd235e438387ff87f2018e24680630ecf0f043a6cfcb0d9117e600080990cfa19fc68685f91ad91c0e3878001013219ec33e8703214a187c30d805b077a15fc88890871aea355403b843105863f0c0ce91188e071c3c0008449089e113438187070dd2067416181348e1f02d4060902c826b01dc2178001009a028c37187a30e8a128c68a86cd026a3e848128cf68e0f000404c867d0cfe34442fc8d708e07000404c867d0cfe341c2fc8d548dd3000404c867d0cfe344c6b985f9a02205b2251c00101ea0fd4229419d8332067467e8fa11a2d114e03b804d0cf619f400280a30afe1b7c30c87b10c423e52193cd7313e6351a002c04d00ee1b147da4001800a000406080bd20fd054e6ac824f0c9619f42ce8d910b0e308a02fcfd90e85001600080c1016a02fc0a986450d0219fc6c28d95205a0ccc002805f136e096c1798673057329945a283271125017e00081530cfe017c44940059b2a19fc6b0830b05f62af2000c005000104e633e8fae800304e4000867d1b7a110421e827d9b42369a0f8cfdd1b19001609c8005085e439209ccd9d0002365409c827d000200140a983330cf619fc5a3867d16821a04341863b057236f209cc13903e21f4c1b68d6c84fb000413e8073009a04e400281f10fa605d405186e10f661c6437e87071b2a0004002815300e60ccc0b0815f001203640b7827705220a541498cd9197a352487280470152024a211d0791ad10fce14682911f3d09f60ca8d9483e300040a98d95029f0c2c6004139800200146c24001800a1a0434180010c7e10dc21984310bf610bc33d867d0c35045e19983031579027e33e89f08003001413e9027000a1a04341827d0c76027c0a980730132013433d867f022e053c0f887d31e72114c0ca80a30dc61e8c37980010c4e10645a18409066604e4294400184fa07c43e98f3900e601340a9809f000a1a04341863b022e114c0ca80a30dc21ecc38c86fd0dbe1ec4364814d000107c60a78117000a1a04341827d0c76027c0a980990cf60fcc0f8819503261ba413a41f184fa1b4408b80050d02) (ReplayFast.packedGroup 6 0x3c0148ccf198609041818fa4805719fc04c816d01be3e846b58ccd19d208ec6aa400b80160014872400b800a000404c804d0cfa19fc056842f089e1134409819d00163e840b6801d01aa037c1478175005636046d28cf119aa01dc014812d01461b7c37187b10f461b24379905b00c204444ed8d5c8057001433f867d0132002c0b6801d051e05d406f8fa10002113c0ce80ad005609442bf825682eb43fc0ba8d6a84af1ad46dd8d751b5e361403a82568583204c0268ccd19d201760149102805719fc33e8099000a002c0b6801d051e037c06a8fa10002113c0ce8813085e0134875805d00ea028c36f87b10d9200ac4098d6119ee33646c2823b825a416a015c00521d60004227819d102619fc33e8099001605b400e828f1f42035406f805d00ea0c443878c008017000485d4005800203d404c804d0cfa19fc00580051a1a1f44127816d216a007c06f8cd1025a00ac03a82c10b6a364c209842f088e204c6cc819b142900ae2fc800580160264341867d005600143e982c704fa103c2099043219100160158001013219f433f800504762e5c2098d11003e05b211dc00500161b440158099058e08ea182c04d1a0235f46b4819906061b6437a878d0e2a3e941238dc6816b19fc04c816d01be03547d0800101ea013403b843d0b6a35546668ce9025a0c0c08886f50f1a1b9405180bd016a34847eb8cb0860300040ce867f013205b406f80d51f4201346be8dc50db201d457786f50f1a1b941f880a28477000407a8099009a19ec33e867f1a22346c6838d1304fa016c03b843d13e6425c14591111f86341465480b1033a345c0e9823b016a0b5c3478d330bd627da002c00b0da200ac0008099009a19ec33e867f000a14a4244870307de103c20984150042007c1bb83811efe343c68d8d0720a600b422083c90e821d0c3a487b10f661db439e86b70e2e0e641cb828f000203d42a4804d1fe634240eb902b210a003c123823b060a0c04230879e8e0700ac33d8099000a14a42448525077a002c368864d0e063e848874703877a2654000804d1a36341c689827d0b0e0df44f983c91a0a1d240e9823b0eda1c5c11040058016192c1de859d0da200ac0008099009a19ec33e819d000a0fbc209801f06ee3dfc68d8d1720a6110434783c310361d143d186e31026028a002c02b013200141638702884719fc04c816d01aa3e84000819d1a020d646b4830320e60fc605e80b5094500160058001033a1b440158099058e03041de89950002346c6838d130b0e0012163c67f12d109f600090d28057000407a867d00560b1c3e9842307e235d42da827c884702b400587031f42108a381c0011a290b1e000802b0df6067400580990cfa19fc36882c71a2a3e840b6801d01aa037c147906910261ba237dc00101ea026433e867f21aa111c68a8daf02da16d400e828f1ae90b1e005864b077a167401580010cf619346de8d151ac236e42c38fa10d1e33dc256848d180d018e32583bd0b3a35e416d82c6805702b400580010132192c33e867f00c61c0c0ce86fb0fa6431c0158fa102da00741288707172e1652383c3d108a11bee00080630e06067400586d10df51c0e056800101ea026410e8fc3088e1c1c2da8da48df703042178099009a19f433f802b1f4205b400e80d501be0a3c37483ef172e421c6ae8cf119aa01d4181812d20011ba6217800101ea013402e807501461b8c3d186f30db216d46af8cf3068e335a36cc04d1a0233741a38d6880bb10bc026805d0dd2355467480770606028c803908280570304217800101ea013433e867f1a22346c5cb90af1a2627cc84b828b00ee34146548291014600ac20d904501051ad6060842f009a001437485fd99e6335c229c075005204b450a40638016018c7d08045015a108e33f809902da007432583bd0b2a0942042c30d0461011633f867d013205b400e828f01be03547d0800101ea0c440228447010a10060cc8d0119e60d4e2da8ce8810b431c060842f000203d4026808505b601d405186e30f461bcc211804d0b0e340466e834786064202042c3bd0c961674060842f009a19ec0028db71abe1ba46798cd703ae01d41a940459f420c441de864b0b3a19fc33e809902da007414790c701be035400f8fc502de0304217800101ea0134326819d08a212b42088415080201141a3807501461b7c3d886d30eaa115c22a852b0a62019c139808508a617ac251cd391fae3302229c67b185214045f64401800206741de864b0b3a431c026867b1b8a35e46b28cfd19b601d42c381d706a70c0c09685fd1625011686380c1000203d4026804505b601d405186df0dc61ec43d187550e8a115485f84fb1a021b646b442db9afa161c6aa4045877a192c2ce90c701820134163807500890b1e33d8d7d1aaa33a434783031625018e060842f000203d40268d1b058e018c3e98ff3215e111c0ce8d1701461a3c36f86e30dca1ec43d1878d0eaa1d143b590bf0801018e0008d1b058e0ef4060842f01ea192c33d859d1a0e161c16d90af088e345c0318fee85b7000402689f3212e3414654823b0d69018e0008d1b1a0e161c1de864b0b3a0b1c060842f009a19ec0ce84511a2e1a3c40d804581461b7c37187b10f461d543a2908e8017000404c867f1026002c6868fc502da005c06f84a300021f44686867f0132)))) (q (q (ReplayFast.packedGroup 6 0x19fc04c816d01be33440968fc502de001411d90b51afe416c36587b30daa002c0c78d251b2a3f5c65a841b0101002e00280071afe00043e88d0d0cfe02640b680df19a204b411d905b0d921ec437786df056e01dc06a804d0cf6028c089842f087612242948d98800f00140008099009a19ec33e800b172e001c02c87d302ea00ac014809d0142067422385292062103c163848906ee10547d08d0b1a22346c1e08d150e823cd403040298cfa2e5c1f780010132013433d86810d0619fc32680290bf6027c6889087017e3e840b68075003e104c208842f088e10540518da70c7604e425686df0c4e106434787b118121d5427d8458805319f45cb8099009a19fc3268045005a3f140b6823b003e035406f8413082210bc2238415095a00a402e80b5014601d40388ce91af232c47eb880c816b013436f86e30f621e8c3aa86f300c233dc55f8db880c3189c22b405d809a35f4680845319b900a60b7800101ea19ec6c48ceb0496333c6b58d8d0d1e0cdc014812d00ea09cc7f58a31012232ca016c0010132013433d8d0b19be3fcc68d80bf0882028c36f86e30dce1ec43d1876d0eaa1d143c7802d20620ddc1e08489091a14a468b4045800202640268fa11a163fcc68d80bf0882028c36f86e30dce1ec43d1876d0eaa1d143c7802d2062007c1bb8cd2805b000468d84411a1602fc3408683088e345431d8d170bfe1062015c44921c9001e33e800b172e00140008099009a19ec003809d01420674223852920620b1c244837707023e846878d0b1a22341c01682410ece0192003c00521d619f40058b9707de000404c867f000e027c6888d5d017e3e840b6824101be0e62003c005001643ac015867d172e026433d867f0c9a001c7d0816d0622007c2098045088e33dc6b08dbd1b7212b4181868f091a2bca003d0eb00560fbc000804d1a36342c6839053088202fc12091170d86001c110402b8cfa2e5c0008099009a11240ac9031003e0e047bf8d0f1a1634446838d09005a02fc12080650d921ec438881352055002e00080f5001601843e9827d1f42100400580610fa609f433f809902da037c002823b1f42431c015804d00ba33cc66b8d73005204b403a80b5014610bc5828dae816b0134502405d801601843e9827d0cfe02640b680df000a08ec7d090c7009a01dc02e82c10145017600080f50fa609c402686df0f621b2405a85b500ba333205ac6df0f621b24026805d19b90186015800b000a000404c867b0d021a0c33f86d104ae3e840b680df00c206640c8819d19d634046788cf319c6112c2948fd7092e18ec67b8429194e33e4313841b0286228a030c005001600ac36882570cfe02640b680df04763e8403083f1013d018600586d1000a00ac12b8fa1062202d403082c1887a10c46de406184320a4403b867f013205b406f80d51f8a05bc11d8fa1009a028c36f86e30f621e8c36986c90de61b64160830121d2339c665807f025a32bc03082a521290c0603b804d01461b8c3d187130dbe1ec439386d30522000407a824105aa17ac6008d33044a0fd400181d30606020c67282a5194d0b060268ceb199e0d1c6ab40b58cfe02640b680df01aa3e8405a830484af000404c8d1b04fa342c6898d111a0e01dc21e8257033206748118cde84af090405f800101ea013433e867f01461b7c37187b10f461b24389825719be0c0c098821f0bd607441f94257848202fc33e867f2022026402d804d02420be484f821e8057002c002800101ea00ac3e9827d1f4208ec031840104fa19fc04c816d01be3e8486383bd132a013412b82c10bfa35ca160c67f013205b406a8fa1218e0ef400080f5009a19ec326807704e2028c37187a30de60b042948525091212a429c897f02250b06863804d00ee028c36f87b10d92000407a8fa10cfe02640b680df1f8a05bc37d82c107ca16d41b884a284af09f433f809902da037c06a8fa1077a265400080f5009a095c03b80a30dc61e8c3798271060216d41ac90fd19b90c060268ccd069635e2138c3531a01095e0268d7319e6335c6d98075025a123486740639b0635ac2da8d8c80570ef4005800500021b441aa8fa10056067416380450df500ae002800b0da20d5433f809902da037c06a801d1f4208ec1de867b0c9a1184138800b0da200141aa8fa1047619fc04c816d003a035406f8461077a2654026842301461b8c3d186f304ae002c00286d106aa3e84211867f013205b406a831104760ef44ca802b00c608641488300884719341de84ad0c96167403b8db719e636cc82b848d10210c0612083bd0c96167402684231f3e161c81f83450261018e6c190c519d6092c03b907280570d547d0823b0cfe02640b6801d01aa037c23083bd132a013401580630602360c03a81d720ae3e42230c67d0cfe0a3c3744355877a192c2ce8995000219ec34086831a36342c6898d070b0e118431d8d151646189c1aa8c6888c3161c03b80011a16090405f804d05f604c21ccccf1073233521f8cd5f19e6335c1208399860604b42f742c78002026433d864d033206440ce8ce30a52149429c84a88477026405e80bf20063e5a015c37d087201dc875867f013205b406f80d51f42013405186df0dc21b8c3d887b30f461b2435b86f30e2600ac11d825799ce332c83890fc847719fc04c816d01be03547d0804d03ae) (q (ReplayFast.packedGroup 6 0x434c04c81bd004a364c6ac824f19da16d417f824084970ef41a7812c8483036c0eb8051077a19ec33e8af9069e112c294848902321bd43c68715044e160c6cd4025862200a433d867d0cfe0ccc0128d5f19e636dc02881d701b60c0c5658ac50d1e17d46d98227089614a438b8489043b1db437b8118804b0c4401483bd066606e4068802503930bec11d414380f610241ff814280f7138438283031ac90096199867b0cfa19fc3f28abd158a0fdc27082710b6a0fe406d8d691b8a08740eb8529091226fc08c86f50de61e343d186bf0e3a1bfc007827702b6009403d829102de024c66041bd813200b400383110c9619f42ce81bd1b2635646c8824f19da161c2da906c837b00b4325859d0132434c00383110cfe0ccc0de8d5f19e636dc82b8303158506f604c802d21a6001c1888333037a192c2ce81c904770bf467341c98cfa19fc1818cf11a0209c47d441bd8c96167433e867f158a2b0c2da8d69201e36b20dcc0010cfa19fc6438c7b21da328a04cc02d21a6001c1888d6d1ae635546748d7d060602641de81130002322402a8fc2822f0f7421241138cf635e40a8868f15fd02663258d710b3a0b6c26f8af6805b001c1888001005a34346898c7d00aa034404c8d0719be0c0c32680051a2212b468b848d09b62bb2016c0070cf619f4016811700b6113430f811307a614a2089c09f0225045e188864d000a12b408981171b2635646c88d9919da123427082ff15d9045e3268005095a19fc1998c010e0a045c6af8da51b660c0c2468aba822f193425686830cfa19fc38284e11aca36a41818ac515760fd42458ab71b7e0f8421241138622000433f8c8718f632347988116805b0c440008c891ada35cc6aa8ce900aa0344181802d01331134058402d99d219340028d71095a35e424684e115d9001e04c800721a600b4089412d9b323494340867d0a8236542988c108253371434081288227044c0688057016104a62a081291b7900b6003812d005a0f3c01680a908a214440e641718b6a05666308b5882870bec6b4412d8132001c21780291fe604b4811902f0286364c6af8da5017e36dc05186e30f461c4c7ef90848287001c7f98099025a408c81784f9085e00a40a18d591b2202840dc4143a05e10bc054810d0cfa19fc199814309be2d042da8d39018a028c37087b30dfa1c6427e815e828705c4851412d88a20ef40968d931b6636dc199868f169104b63408541025a366409ac4df081104b633e84e1049a04a4692824f0a6216d460841298cfe0ccc1ff8b3b0a6234e2089c0010c9619f433f8c87191a324c65183330b6a2d0479890230b3a3ea4648400780ae001c06980b1089a113c00380d30c9a00b4252806789960732016c0570e95001e02b80290002001c63e8d151a0603440164007813200a47f9867b0cfa001c852861f204615fc0338d651b6634d46dc8dc300a2075c21880f5848a03146994067a046015c0008067013e3cc2033c6812046150402b800100ce0ccc646809f81a202c2033c057000219fc59d80670162126c0688c990a5e325a003c09900523fcc217844f089a001c05080bf013e34d406286cc817f36bc0628d2c813f0ccc81786810a8219ec33f84e1013e2d1c59d87b30a021d0c44981bd136234aa050cd95018a349204fc74f0e321bf42708d9e813b000464080c5192d026602b80291fe6000433d8c891ae634246aa8051013235f421e80a1013a028c04f90230a5235c46ba848906fa0b6c05d83c919621d2401c90890eda2e7c11c871720ca34f204fcd091ae601846b6409d9ae635f421e8d5500a219ec37186e50f461e343a2876b013e02746bc409f800232246b98d7d087a34246b6867b0d1e138404f850d0a1e234c25c83df1aed02866be8d551ada192c3408683014213e481181c90b3a35d416d830b0c6a35ec17d80b58c462c42050cd79013e0f3c4c3409f9afa192c6b8859d05b6407a04ed0230a5235c4244837d05b60f2204cc0011912034402b80b11ae634246b6844f00c335e402ec4e1029d00b60628007016100a601482bf057a3562014cb251ad9001e226902f089e10bc7f980a3000e00b4014900d1a1900a6217844d205e028c37187a30e26113c0148239008a35646c88fe72055011617c8c011fbe138417d8d64805310bc226902f01461b843d987190dfa1b7c3d88755089e02a417382df0c420a4401483331b2a34940bc8d98805b10bc226902f01461b8c3d18713005a341c68881d7026a089a016c42f089a40bc05186e30f461c4c37087b30e321bf4227830b005a08e47d28d591abe42846b2402d889a40bc22780a905be0a4401483331ab236446cd81d70b0a089a014c2770012075c0b08d5f09c23592005c5070c31001e372878d0ed61b843d986fd085e35b46b98d091aea35e469084e10a62142c2448128800b113c85240019b3a000404c804d0cfa19fc00280071a1a35fc3e88fa102da08ec00e801f01aa037c0058d93172e104c2088d91085e112422384150bf20a3c79c824f1b3201d40cd80b50145002e00080070fa2343433f809902da037c668812d01aa005c00e8005047642d407a867b00ee002c6ac87d31ada05d42da824f005600a40cd898b1b3100a60268029014500ae2178439214e3642014c04d0dbe1b8c3d887a30d921bcc4f8400b80ee000400387d11a1a) (ReplayFast.packedGroup 6 0xc4400386d102a600940d2864b0d021a0c33e867f058e18d42cb8129066605c43418d691a020c0c07a41299afa355419b85831af5044e0228311000e054c1de811304da425c1de864b0b2e0b6a089c1130666050c09441139afa35546748303022504a633e867f158a2af42da86b8808b00140d781a1000e054c1de8683061604a484b8429030a01140984129860a04d403dc4e107fe04a2003c15300e600140c580af0cf619f430f861b0afe18840038d5f1b6a0144161807b062233cc06d8303043a0ccc0eb8151044e36cc38b81a50eda34b437b8701022206dc0ad421d8cfa19fc6b98327051608f416c89a082a30c0c06d82c300a219ec33f833303ae2af456582270a0a087438b407b9b5e0ef40c581a1035e34b405f8db3209a1aca003c0050d06001c188815113e6425c2148c0100f606940c2813104760c0c1a28346826330040dc8155037901ee27080af0cf619f430f857f00e6062c6a78241197e01ec6a88d651b72370c11e804f058602ec0984151800e0c4400280af0cf619f430f857f02a601cc0c580a700021a0c0148151034a0b1c19b833305f6339c6438d611a3e013c06d80390862031405186e10f661bf40ad816f012b045c04a42fb834a0bec0eb8051015e19ec33e861f0afe062c341867f03722b1455e8227084a0fdc38b876d0dce028c1ee809c866f0694039818b014e02ac0008c891aea34846aa8ce9007210c40628051060604c411c806e858f1a0c33f8429030a0cdc19981b9068e0c0c6b08d1f058e32ba1a3c67f19c633dc1638ca6866f35d46908d55196233a420d8173060624920a8c0070622054c1de80010d063004798815100f60ccc07ac1170371001e00280af0cfa19ec30d80a7015619fc0d081af01ea27cc84b828b051e0b64009806f00e600046438c75193a325c640809d190a0144161843b0836001a07ac005035e06840a983bd00e600a41858305214235940eb8051035e0684057867b0cfa187c2bf818b1aa234d46dc80f51b850c1634085410cf619fc6ba8d2102a235e42988af5182e0d4459d43018cfe32fc69a8db9058f05cc20d8930857b1a042a080010cfe3cc464e8c97190214c459d41b98cfa19fc5628abd07ea2ada0a9c073000a062c057902f214a265436881b91b2635641278d91131e0df42c3815319da036c15e85b51ada29344f98d410062003c35b87b30dc21d0c0519025016e2aca15ec15319da0c446ac80af214a093c6c885870c96167433e906c82a7356405790a5049e36442c3864b0b3a04340d087a11a4a13840a985b51ada293484b8173030a25820dcc005015e4294325859d0cf619fc1268d5f1b6e415c0dc80af214a36dc82b864b0b3a19ec0d081af1b661a3c7f68c29066605546b9897d212e0612126c30b09be30020dcc31119e60c0c5618349162504e6199904e804b000464483330371001e0189046800b000433d86830cfa19fc0039097051e006400280251a1a344c63e8d071a3632a406880b102723f0c1e88d151a2e10a468c841b0d1e160c5d04139800a192c2ce80251a36341c6898d0d000e425c341830b08520bec15e4025800a19fc003867d051e006400086810d0604e4646824f01a202c401283bd1f860f441a78d950c6a366c31185f6804b001c1368139149a27cc6a080311ab2014400286ed1b2601cc368867f0cfa0a3c0e88d9106fa009467680db0326003c35b87b30dc2028c05d8d94827301cc002867f000e19f4147801905160a4484b89f304da19ec3408683032a09341de8fc3058e034401280b106220f4431a82db1b6a357c6db8daf0272188c2c1868f18d10b6e34086830c6a10a412082db04ae01ec18185f71ac2188c6b342578cf6095c82e85f50bd62c6a16dcd69060636f46d886b908362b42163c001192602660008ca3087a321c0288098849b001400390970c961a0c2ce8025062210a41268d5f19e636dc82b830315ee13a456b424d8d06425c214867d0cfe0a2c148828f0c96167481781d104da093415e823b0d0610a433d830319ee329c678841b0eae161c1a88ba0857b425c136867b0cfa095c163906b057a358212bc67d04ae2bda163c67b0cfa161c6d38cb9057b106c56c85f515b9095e58783f515ad09360398d011b7a36c44788dad01b609320dec67b0cfe24bc1a48922804b19fc003867d037a0a3a002c67f000e19f414790970d0619342148025089e11340028d171a2234346898d071a2a32a40de841b0622337c2568303091a2b3a002c007004a11342278683212e10a433f867d051e09b432680051b2636545268d991b2206f420d84e119da12b42468b76804b19fc33e828f003219ec888861a800b01cc012867d000e19fc1479097000a43c40de82571abe33cc6d28daf197636cc161830301b609f624680bb20e5095e0028311205e01cc84b867f0cfa0a3c0e8828b052227cc12080db214236e46d48d4f197e09361be8031083602ec041800f0d761b5a120c683085219ec33f870519ee329c20d8b1f170e0d4456841bd803a00641858120813300046438c97190a31d41618031083602ec016d0910105001e325867d0cfe001c01290d3032a064c13a8d931ab235b41278ced204616d42ce8d9102a6161c0ab8b50804b00b46868199033a009466f402d832a064c13a8ced004b408c002400780523fcc0038311005a))) (q (ReplayFast.packedGroup 6 0x348469a833309c22d1419589b682530dbc698412781461b843d987190dfa1b7c3d8875521e6138409381791a41049e1998fa70012058206cc2bf0e1235e46ba84e1077d0256217843916b5019e34085410cfe014c6b88da91b4e34ac19985310ff5009622690a6800f0004644833305790016003800504dd001e00280010d021a0c0398007191a364c6ac8d7f00a20adc0948025049e1bb403381a51b2a18ec0638627012a04e406c4095849e3564325819319da408c2ce8d910e6a161c0ab8b22804b35646bf82b700a201cc325867b0d021a0c33e8067034a113c012819319da408c04a4025834a365406384310002323406c86df0f621d54012813480cf35fc6ac830b047e366413a8001191a0adc02880731b2a050c37187a30e26019c67682ff131e087a033c0cf00aa1a040d08127039a019c29e4129800e001450540258c52366a003c073000a00040ca90eb000e009409481a5049a324c6af8d831b6e36bc0288437018e189c05181398dbe1ec43aa8135819e43640e641318cf606e41a48adc825300148098005026101760008c891e620ffc64e4025800a053c02e8005000e19f433f8135035e04a4145802502720db4691413986e20c44600867b0cfe355c6c690c50a1213a409c8acb0bda437c5634139980219ec0aa8349037a024456e4129862219f433f809906e2347c6908d3919c60c0c09c409980c6142202ec005029e0014003836d0d0243ac0ca80730cf6355c0f88d8d00ba36240898051089636146c0809906fa161c81b40258d0619f433f8fcf0515001e0028025000e404a012c683000a19f433d86810251001e34180050cfa009433f828b051e076c159800701960064058844f02630db40984007800a053c34080050d0619f4012867b000e04a60579062800f1a0c33e867f05160a3c0ed82b300320004094844f0162032400341518cf61a0433f8d231b1213842a08d850a622cec1a48c16829f356c6c140258cfa19ec01280af0c36001486f4025800a00948094143818e10d40514135800a04a60988129029d04c602e8d888253138403ec3711a6901860008007800e322a012c005004a0db46ab4025800a009403e8fb700c10366218906e812b18fc2cc861680c301448758195012a018419981d700ba36e421880cf00e6362406380a30dc21ecc37e871904ee0a44820899102de336c06c815a812b1a0c33f82af085202541998131025236146dc829509c22842098c05d197d04a633f841b141e2c7c14a84e11b11025633d867f196235e46ba84e108362c7c5c3835106162b4203ec005004a43ac33d868100fa025422781138a4a44242944095819201440ca8073008a0ccc0eb80b50dc21ecc37e871904ee0a44820809502de057c0ad80db0e0902d604c8d851a6236e406190ca813310c405180c7018a348a04ac03901920154341864d2082025c0c1842501ba0f841ee8fe080fb1a04002867b0d0610a40c2807d089e1494294854309320c44163407d8d060abc340867f0a820114199830109c224cc58f8b3b142201f40dd8caa808b41dc6b54025a1d606540398001190e325c6448c8b00a2031c218833303ae028c37087b30dfa1c6413b8291052a0a4c63a8c85008600944c880cb18ee024c06c816f02b50096000800786e23202002c67d0cfe00140c580071a1a344c683807700a20b0c01290d31a3627cc84b828b087a341465482910062011401680bb1a29011620d8d14804b341c16180511a2601dc0c580af0cf619f433f861f1a3234542bf8431004a27cc84b828f1a0a32a40e8823d013100966898d15086202bc33d867d0c3e15fc68c90a51a0e000463e818b0156192c3268025017603146548d03007202540d080b4804b0b0c02882450445001e002818b00e6001c6ac8051131e0094368824f0dda01146b68a4d13e635046cd8583047a365404cc0bb1a6501160038025049e00146ac8d9302a6192c33e85b5008a0c4467685971b36160c8364045834206bc1254025800e35646c98001191a054c00280af0c8a192c33d86830cfa19fc30d8d951b36009413689f3212e0a2c5268d410aee10a416c841b047a270c1ee85651b1d00960038d931b2a10c400280af0cf619f430f857f1b3635644c7805100e6062c0148025034a028402240258052001c0128005015e19ec33e861f0afe366c6ca8d591b26000464681530156192c32681b3013232d401c8095016b06045cf80e9079a079401140958072029c3418094813310c44c7805100e6062c05d8045848a34ca012c0071b2636542188005015e19f433d861b0c42366c6ac8153077a01cc341867f021a06840d787a11a4a02841a7802504da27cc84b828b149a3504214818505b2106c0b9823d11fd00966ac805103161af2003c64b000e00946af8db7008a0c4467983030132165c6da8583043a02d46d740999b6e192c33d867d0cfe0ccc5658ac50bea165c5614045800e00946db8005034206bc1858d2d1b661a3c02283331ae6425c65d818502e63f7c0de40458cf619fc7ef8aca804b19fc002867d004a0a2c1488113034a425c0c289f304da0114188800702a601cc0c586450c961a043418099085218d42cb857707be19c407a825702520d1c1818d610eae41aa094c18506a2260c0aa8c0081eb1a0434186351b7a33046e3841b172900960028113008a) (q (ReplayFast.packedGroup 6 0xb7c1588039211101861fa813080bb00147d08311000e00c601e8b9e8013013c0288ce6800f053419c8fa1000219ec33e867f190e324c6408c7b00a20b0c03b81910606001c651843d0b6a322410c89f3212e0a3c1488c8518ea007405b8031005a3dfc1fa81ab15fe1a3c64e400780ee0144000867d0cfe325c04e843101461b8c3d18713000e089c0e881d7051e3222003c0010cf619f42bf861f089a32842c28c90800b001c13780071a2600143e990d3004a34441be84391a1a342415f800118fa3fcc02c825f01a2345400480611a050026029867b0cfa064406280a30dbe1b8c3d887a30eaa1d141e1857f0c32187c310844f02f2345a003c0050fa6000432286810d06001c02e8c8d1b2635b40318d7f00f609743398d41055a0bcc149807d09c236647db824f0b6a002203eca01064a28ea03dc05d000a001c0008c8d00b2030c1868001191a033c033c0590462004c03740638002323406787d300b21a0c03e405d800a1f4c32286810d0601740338333013201ec12e8673202602d431f8fb706da19f433f8d8b00c636346c2862316b102d632282f306660db46c484e1017d0266033833300ba001c00287d300b201ec061830d016a0262061cf41207a3e0a05ac30d18023edc809867f09c2030c6c490ad134d01ee02e800106da322a033c0050fa601741b68d6a80bb001c00287d300b21a0c069806700f6017403ec25f00fa02d47f882b0816b097c7ad405d86661f4c02c80010c961a04341867d0cfe324c651805d0b6a06947e186350b2a056203dc00701a600143e980590002322412f8ff1000a001c00087d3191201f412f80d30d0602d2033c00701a6001402c800100ce03d46494067800a001c069805900ce01ec07ac25f00c33fc403040c385fa1c1205ac2b105bd018612f80d30fa60164341807d05620b8c0308013046208cc1868f9d034202c203ec25f00b200f47c1407b8666009409480d3000219143408c9100fa0df405a825b0ce60bcc03d80bf8cfe0ae205ac02500023244650805306660afc06987d31fe61914325867b0d0619f433f82df16960a44642857703aa3e9c38d87a30e8a0f0c2bf861f089e3cc44db85a3167901f60008c9701a61a0c33f8c750852106c58f807b9e62069422790c880cf001400387d300021a0c6448d7500ce00ec01e8039207a3e1c01f8ccd1a7a10a46588d6f083605dc6bd85651281019e00087d31912018612f80d300b201ba004c24f0fa635b46bf8001191a1a04341867d04ba18dc6cd8d41055a18941498a48800f00240038a0a8013001c004814e808b07641094009801200140038061032a1f4c0ba868300f60114199806700fa097415680bf058202d40648683022e025a05ac0050fa6001c02283330d0619f433f8429016a1fe43fe83f50fed02d600287d3000e1a04030807d04ba1914339823900120114199819502ea3fcc05a822d01330db404c40bf8c8a0bcc34182ad0d0219cc11c80671fe6192c4ca8595017e02d4064867b0d021a0c3268097208210940c183e1074e04242a180dd026902d632586450d0615dc21480f5016a16d4630407d800a001c03087d300120114199806700f60164037867b0d02029c054811280f7011403d807d1b1102d605a80c31a4602e465540c3818602dc65940bf80a6137205ac0a30dbe1ec436980b51a4634fc659817300620a5c03f40b5a0be3e7a033c6830cfa19fc01d8039207a00fc846842b126624dc1fa89308013001401280070d0206543e981751fe619ec341867d21ca113c022806702a202d437086e30f661e8c37e87190e8a426c21f87d3004a019c0ca857f02520f0c6d48da71a5636ac27080c70c521af2003c009000a001c00080bf1919002600480011926001400380be8013001c00280bf001104d6254851e825b0f4c25440bf8d021a0c31a80d104be0b9a004c7d3000219f433f8ca3191216d419990c2800f001c00280010cf619f422780250c36187c310857f001232346c98d25005636540508d9100a60df41e187410f621d5422d84570a6a105c6cb83e11b1d0026002867b0cfa001c227861f0afe186c31080250fa63fcc0ca80091ae636bc05f8da5057e014c21980a30dbe1b8c3d887a30eaa1d1422d82cb078d00260ca80050cf619f4003844f0c3e15fc30d8621004a1f4c7f9812704be034409482df052204b415f8135001204e46988d2b01760df465583c316961d0c68e87b303aa1c647d34139857e0a4401281290cf619f430f857f018a02dc221813906fa07547d3871f21320f0a004c333057e0a4409481950c42028c36f86e10f621ecc3aa86fd0e3209ec7d38009000607540b083f5005a115c09ccd49055232f209ac025089e013c0298cf1035e4322096c1290fa634846ba8d71018a014c1be83c30e821ec43aa845b08ae14d420b8d7707c235ba094c43921dd049e0008c89013a325c64882bf0862014c1be9038800f00143e98ff304ea001c6c98d6d1b321384093824f0b6a04b2093cd990876000464680d104be34943e98059004a36540508d91077e014c1be80a30dc21ecc3a783fb082e363c01f806e800f001c06cc36f1a59001e00287d3000e43cc270809507fe0dbc69c409586de3482003c275000a1f4c7f986450d0219fc00380d1004a019c04a80d904be0b7c17382910c4219cc0948127018a) (ReplayFast.packedGroup 6 0x14f21b8c10102250dbe3d4878486b315242de43558022083a1a9c40f08260e042164351a0aa1d0a026c23d0e9a01321a7c555022d0d2e05c841d0066020a1a3c0b9083a00cc016433d8bca10aa19cc5550c35085e3288f450046154410b4337817600cc2108082860b1aa4182407d8aba01f2199c58d0ca10c9e2af8650860b132c180c5130a790bf61c583890ca10bee306815685ef015c0d680b085eb1aa4289815485e706bc09042f18bae0542171c54f029d0b6e2ee868a859706c41b142c786820d9a160cf690429042e06c810a857f187430d855502a10af626384651ed50ae630380b0856f174c0a842ab85561a2a156cf45042509f607b81f3004509ee1bf806084f30de411e4277835a01fa0aec2b50e52057213ac5d70d1509c634e836884df00747b4821684af176415742518d4a19d2127c6a90a26055a037c18100dd00b6038802c849b014c361424b88764092032c6531e7501360268064810701c4041415d80ea09e2039c07302b9058603981608483014c1e2423d80a60f0a03bc07707f908ee02983c08443014c1e3405180a20882112c051044904660278118822b013c08a4111809e044211bc07707f50206038808080c7194c03142358f561de2119c7b50e4508c639d8738844f1cec39242238ee61dc210fc7730ec908763cd878683e31e6c3bd41d58f721e020e9c7b90efd074639b879083931cdc3ae41bd8eda1e3a0dcc78d0e1506ce06d804f1fb5067606480391f8d066633d8f76832b194c7a741918ca619e20bcc6550aed05d633e85cc82e3016411b415f80b208ca0adc0590469056633d86a082af19ec34f41558cf61a8a0a9c6570901054633e85ce8243015c090412580ae0492091c0570245053e32a8574828f19542be41438caa15e209cc6550af504d632b84868263195c241412b8cae11fa094c6570909049e33e85d0822f19f42e541138cb20bda07ac67f067900ae1f7802a8003000483d40d98cb20bca06bc001193903160008c988187000464940bf8002322a05bc001191102d60008c808147000463d40a1800231d204ec001191902660008ca0812b1aa43454085834201fe02b8fbc80fb156c011407b8d621a2a037c0cb038d018e267867080c3016c1ec405d834a14a2015c0050cf619fc0158364805f1404515402ba1560012014c7370ea5001e1cd8424800b001c00290131b250016002814d1f420c3419c8007000219fc03b805d033e3f5c7e2816d02de05ec00e801700521f446468d7f196a334402780cf017200bc03087d31ada16d414a824f00fe009401586d7016208dc6c887a3089e15fc3a290251b310186002805d033e3f5c0148cb51f8a05ec668802f029a1f4402780071afe19fc0b6801d02de01dc33e8d5905fe08fc53482b701723e9414a86da805300147d0800700ba067c7eb814d061a0ce4031802905fa0182031c36d19d501760038a0b000e0db483a40298d0610a2003c0051f42053400080070fa6017411c812b04be0c346468c9318f6322401482bf0b6a0bf40cf8fd701a601ec651405d800e01640028fa10cfe01740cf816d003a021202ec00700b20014000805d191a0344031806e80bb001c3e98059000a3e840a68683061a331419c8f8b04620ac40148013211100a600387d3000a00046498c89005216d46514035803e0eea014c0011902064403b87d300b23e8433d867d0cfe0094093857f0c3e09440578009803a05b2003c0051f42053400086450cfe0c44003819f1fae3f140b6817b003a01f4014803500121f446468d59196a33446b68261216e0bd46a08b1505fe0252004c67f033e05b400e807d01aa3f140bd80d31fae053419c8fa1039201ec0e486830852002402e8cf3025e335a04ac2f113f501f633e867f051d00d60028007033e3f5c0a68fa106221a0c01a87d11b26356465a82ff1b2a10a420d8d9b048a26a201ac67f033e05b4008801701a63f5c0a683391f4201bc01a400980121a0c214805d1ae636dc6798daf197601d40cc8111086e02ec80a407b8cfe05b406a8017029a0ce47d08683016210a4217844f089a06740308d7319e636bc65d8db31b4a01d413e406180c2300201acc0100021a0c6438c9318f60c0c1fa84290261001e0028fa10012053400080070fa232346c98d591a4a063c03b8035047209846a08d9b05fe074c03d826d0432293416c80b700161b4412786ed0b0634ca03dc0771ab200a46b68fa50e2e1db43738d95014226d201ac001191a018c007c0d11f8d001e002814d1f420c4419c8007212e1a0c21480d900f63002003c0051f420c44003803504c208e40074035800a3e84188803500f9018e01d806280fb001c06886810d0618d417340638cfe051a02ecc0104e20fd409883031aaa16d46b44035800a3e84188800700ba08e4130800b05b20864007c0051f420c4401480d90c96079460080551f4200240a683390d0601dc1fb83f907ea0254423819905fa04c42148425216600e403e81d71f4a1c5c3b686c100c60e6c01180d5001e04cc66380351a3901f61b78d1e80c71b9c37b80a30222035c66380c519b1002e33d867d001501760028fa10622053419c867b0d0619f433f805d04da425c1478429003a3dfc057861b1802018c03dc3f5108e0bf409840639abe3f7c10e8db480bb00147d08311000e034402a868300ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29723b6c5ab0c551dae224861a8ecf139454d47658d6e104a3afc1ff028d00b6029802c8ebb2f7c2f98bd68eaf17b42fa8c408eab17b42fa8bd88ea711b432847518d5e18d23a7c50517f11d3606e830e8e97266c1958aa68e8b11b408e84ac8e7f0d7c39f44198ca610623a0c6af0a811cfe35381548e7b0c4c3f8473b8bd62f7239cc5ed0b5617ba39bc1db02711cd62ff866f0cbe2a3a399c4d70a791cc60ed81788e5317b47c2472786262c02392c31b15c9087610e87bd0d251c8e1d483e68e3f17cc2b5471d833e02c238dc3b708591c661b786448e2f0c6c48a47158636296a389c4b7114d1c46439831b10b91c3e18d8a608e1719fc345427d840209f2137c0dd04dd0c0e2cf8302846f0dec11b4161832e058235ac32d0d6918ee32b863a8aef06942bb47098d5e18fa382c5dd0c7d092e029824a88eb06ac23a47038342048a380c59f08fd0196356806482d719fc0b5801f0cfa05a405784130352001237fc4c90dbd133635684cc8ce31a9c33845c58b8a3d5237ec38102511bee34383768def07bc14e46f5898e04aa379c54f0baa05e2377c25b1f1909061bc82408ddb113c0d8869d0a491ba635481548dcf19a432f866518d51b9645484eb104d0e5647288a3072a22ca371c0cd05520b9236dc54d0b290a861a082a11e65127624e8f7c8da717dc31546d183b6084a365c651070a19ae2ac80228bdf196c79386908b0b0efc288812283bf077c1444475888e1492230c5d70ab6101c08b42e785be177c17340d381a6073416f82e7044b1abc112433983b205c2181c54708fe17cc23042ff896a12e425d8bca858b1f2c02d8057096212f43e387cd095613e400142c388de1942138c14f0c9e04a2126c2731e45091e02d80570c9e12b2112c5df0d15030e01580c2827b15340bc40a58c9e12a2028c6590d1501362f280910859000e37184cf05fe09c409b82710156029417f81cd0dc612bc19c805b00aa0894001813d09aa0f9c36583930da20036335845f0bde11d2001c0c1015a02ac02d805900ae38dc71c8e311c56149c12384330b0a093400182c300a1000e00680030099089619c8271018202ac05282ff039a02b402d805900ae1b4c71b8e391c6238ac293824708661614126822505870b141618e3b0d3a38ba138c0ab015a015c02a82710dce374a138c0ab014a0bfc0e686e300b6016402a86e905f2043c40586d109aa1b6c6f08dd71bb6161418186e504e23762374c0ab014a073405680550dd21b9c6ef46e985fe1b4e36086d28dcf065429342ff832a1b0405583690dc602b402c8057099e149c3e787c3069a0bfa35ec5db029d0d4602b80550d7902061a880808dcb201427688188dc7016c02a83ea84e309c42cd46e186860c4236fc05b00ae119425446db8156029402a81bf039a377a19cc3390ced1b6609d8dcc8d7b050435e813f0daf04cc6e446bd80ae050402a85cf9b9a04bc6e54141828a050409b8e1e86731b5c26a80ab032a02b42678527095e1b0419c86d9015602b4293805700aa1fbc40c8805101e173c22f81b50d791b6602d80591e323c3c2c28ebc867302b402d80591eba16642cd86ab06711b5e36087c30f9606543e780ad0156016402b8369069a0bfc29384c909da1f1236ac2310f811b4e0df87ec8d7b14dc35e8f528da306fc40546cd80b2015c1ae83108d971f140df88028d87082406c46c180b2015c18746bf8a9a166235ec7610edd019e12f8066872f171c2e48594846f10c420b8237072e1cfc3a842fb8d4e0bea35dc833064a2082270c6110aaa16520b0c4e102c11ae60c980db02311ade235863d871e194231cc6390d0e18f235ac32906462692359c4cb0a791a8e19688888d43061485e81888d3f144c35484c50a791a3e09183108cf322142d088828ce71e9c3bb85668ce318240ab46458cba19ba31dc4650ca118de26a8f6a8c2f15242b345ff8cb619ba2fec54d029d10163438405085117ee2f5854b0b6d17e61cf83b1004500d600880348bef08d43cb45ef8ebe1d8424745d18ba237dc20b8df28ba3106c20e8e5285ff392c17f8eba8b9f043c71b81451ba5133626686748b9b176c34545cb8bd21a4a2dec4c507e116ee2a485688b170874398458783be057a2c1d0e7145a04422c0c1d904b6057a2bec1e30ca115ee34286810af319440f183408aef14e42934575882e1084707456b8cc61a4a29ac1a3016114be06981a50161143e150850d83b60a1a121c01f092e17c4083423f847e379c1218eb884a7033c01e8fc6847f095411f82531bc914263db87a48a0f0f2c01144fd8a9215aa26fc62b0d8e1eb203bc5b500ed13762eb81748947012c01144978aae1942245c0a90d3a186a243c4410b0208f21b1c1a906760d8a242c5b909070d0c13680f4890309cc2f68ec488ff151c2b444618b16074e0e9877488b30d347af44538b5e19ba221c6ab1eb910fe2f6869288770e9c09a44358c9e053a217c5d30d15108e2b382350f091066355868a8813176c31f44018f16089c79043ff89a2054a1fec209022504c61d6846502610fee1d6813487f3034c29e81a51e7d0fde357868a87e71abc2a143f188ca054a16dc6af05b50f96268812a87b30ecc09c43cf8bda16ea1e4c551029d0f1e07f8128878b154c2a88022878718341e0c541077f07140e180b08733080c06c437789a2) (ReplayFast.packedGroup 6 0x19fc1f78af9158e2c0452b83ef0dee0e4c3c5834301ea09b41ac8785046a13f40f78a3b09ca290a3c5cb0509ca31445578c428def0fbc094842d00f205fc1a0833f04da0d0c1ac878b044e2c1427286f714852c166138aaf1869295e60f8c5f1876295c62a4b018ab21942563c5dd076627ee39b8129085a05fc1a0496f983e139461d491984fe1c62478c50509fe2ffa38cc719182a13ac4b7471989ca13c44b3427f84fe103c17d8718900b1cc427284ef0fcb0cb444d473194de13a4548471984fe10441c0838d0042103c05784530cae19fc4fd832504fe10441c0838d08a60fbc398871912351dee196886c8e33195c542812b095e1c6440c8b0084ff114c32b85dd04fe108e353870a84ff114c3bd801d0042104c057842304fe1fec40244238ef6114c1928acf084624622bdc1df01e9108e0108413089202bc2ee8b9707de2bfc3f2891b0af60e4c2118b01158e077c2cd44238a9223c42d084228af72bfc32b870b0042104c22480af172e10b42bd864f160a2c042ce87f703be1e8a582c3ef0e322abc2578343026a05fc19f47f78c9e1fda2bdc12902fe15ea580caa109ca2a523f2c5dd0766154c0a7477b88a617740568b010fca2464048877b08591ffe3ff80df06812c062298af912312bfe54e84e515512be62ee80ad15ba059457785f1076b02341da842c95df0f1c0118381085a05fc0944add85120d0248dca9309ca2a7a48cc453064a2b3c48c891b09d62a4248cc4e509e22462542cadd09ca13bc5c349fb8d5e1d04542812902f61a2c2ef828913f52b765c984e9182d2b66795866e95af17a42cd825f0c712b3e2ee8657108d2b1e2ac80f506d21fde117859c8ef71dec3fb4a85815e2a12562c50517ed2afe2a981f502f12af62ed85fc83f3154c0fc8178950b02a40e3874092932a144a484ef12dd2a1627b84f1172129a653484ef09e22502534cb8909ee25aa398c5db0e6127de1928a8488a729a42ee89f708a52ace5dc84e916d92abe2fa88f11f6215aa534c45308220e34532c38f14b929865e084e916e92976329867f0ca11cde39b8288929f2b842728ae2929b253427284eb129d25365da84f11299295e27f8a008eff176c5cb854d0db6053c22483a30825114e229877f14ae0c8c45a4a5b89d22dca52bc3250efd240e5df84e517951dfe2298a570d5e29f452d85dd0e821dfc1a98903012213ac48b477f8bba1dfa38cc8f10b421c6252dc45314fa29662748a6a94af114c52aca7f09ca29f2500c8f11f622802526c31315f1282e2738c2c8e7f1394616445388a61cfc33f82fb081e1ede2ee84188e7f1cfc22986a7149a17743db87411416240a526c4530d4e206c27384f315a20c6c5c24a498d4e18d2518c1b506e928562ef870a8e7f114c4e18a0b015a104c1c089a70bba1cfc7b780b0934f13d44d347b78bba1a9c3db4a0b8bba1a9c3bf47338ee22a9a229c453142a1ccc5054a2d89ce13cc5be4a0b945a114c2ee8a0a945b114c2ee84e709e629b250ac4530bba270a508c31515a11e8e1b480f488a727dc2298a0f0f462ac2507c3250f011cde2a98736940b139c2768c1088a7114c4fbc67f0831269e27384ed12b9114e4fb86af134e114a4dbc4e709e62e1a229c45313ee1abc3a0890308921d42481c0ad08260d4c00a80cb0782024a3d4c32d10e9114e4fb86af09ea0fbc4db8a05141614f425786350bd211241a9809109ce257c4b385490cb616dc3c287a908a6240c16c87089417139c19289f0940b27dc35784f509ce13cc48c8a6d01221dfc1a94a018bea198c34849fb858e0cfa4fbc9db064a27ce27684e7182927c62798b8493b7139c2768a909387139c27984ed16f526de4db89b0937f139c2768c16936f0c944dac4e7186926c62738a9c93530c9461684e51891269e398877f08251ffe1a087ff02cd26962f4863880cf0f9c0688066934313cc4a447338d0e1cca4cbc4f314e10dbe1b785b6932b0b7431f498f864622b24c5c323116d261e2788a7e930719541d4842d029e051c3278043042d25fe276896e92fb13b448d496985ba02c24b0c1df061524de27b8b6a925f13cc4a0492389ae3d9231ec38d0c7923c62a585f50b6d172e2e5863491c7238c478893b09de253a478c4f109ee2da2471c4f309da13d449f48a792b213dc5b948938f36203e4078a888f370c943cd4889979a0d34571488586262c0a437c5a10c89203611685988e971d2c192880c90bb0cac4cb48478d5e1c2a40dc35d02a9206633f849690270f8c01f83ea9023112430f480f86262ba2406c32113c9202e1898afc900b059c1a047ff86b603d23fec38d01ce3d1c20947fb874e01323fcc67b0ca11fde2f8812b02a60e043f7c0f900451dee1c0847d004605940c345fb8bf60dbc3bd46fd865a238a082c023020a1bf23f2c3b5011f023c21647d3815e0da23e8c32d11991ee62808bea878f0ed41e347b7815a0bec0aa841306be0e04058808b08591ed619589988f6717d460c47b18c8a2aba3d5c32311f502b600d80ac8f470c8c47947a18ca61ab4345479f88d6008a3b3c767154d1e6e18d8a548f2f0c6c52b4791845a166a3c7c163030902b605684128f1b0e3c2094787865a21aa3c0c32d10dd1cc61c78381029d078e0f187308eff112431a477b8b4a19123bcc64f09491dce1d485fc8ee30c6c52c476f8636)) (q (ReplayFast.packedGroup 6 0x3cba577caf506322322547c46b0ff129be1f7842494db111c2074a6b88d6194234dc17f0225091e2f0869b02ca1e8c123814f02f20e8c7974a5f87de0e4c2124a439e6603623d1c0fd041a044a320cbbd05a2287a0f1c77306b1023602d83590bc20234320816303c61e8a046c08d0bc20ea40a786c1048d29061b4833e93f70b44315479389e62e3a355c5eb188919062f083a91485018e3558062890b1e543c987831e4a1a4434b8641090925be1d48424879f1e543c987831e4a0f3c241896e938713b42778a6a923329fc2798a6e902f13bc5b9480589e62e42055c0ab0fc7016c1ac47c58a9a1f123efc60d0c691f761e983ea8f9315340a147c587a6165239bc5db02791c461e9859886b3270c1ac40cb8306061c065809686b30d6427784e516cd1a6e3888f3302f10f2632a854d0ca109fe1028146848f154c2a88ace815717841d483c9099209fc055808d0e6e053c2a980f5159e1a6c123471b972e1292046c5e1011a1c6a13fc0ab09921ac41d4827e8e23154c56e44538642212a1a8ca650e2109fe2f08a430bc2016c13f8475084909fe0b285e10caa19fc229842b011a053c0a3864f048e085a055c3a90155078e0f18288827313945df40ab8bc2016c1e4842d027202340448017015604240e683510f92139c3e241398bc210b409c808d04fe2b3a3ecc65b0cc21974589421f89ca22a209cc64f08de04e40b28f3280b70eb402d88170ece016c10f87d910121ff439947db90e60c6452f47d9923227ea3eac32d10c91d9e0808f6880b7016c398c4d51ee604ac343843480f701ec54e84fb151d01ee28084ff1519016e37a821f00f6016c08088050ecd0fd6196886880b704a423484670c9e01ec10f814307ea3cbc02a805b07cd0fd63fe8730815b16c42d48aac80f701ec28f821f0bb62af4056814f0c9e154c2a88129082203e407f810100463d1c3ec87e30faa1f7c3ed87dd0c3e13fc2fa83f51e2d1ec62ff87b08ffb13bc2728a6c815b176c52080ad020a0f640fd820d02023ccc3fe8128959f008c563c16515b915ee4d48165135215ec0b18122843f087c0ca821f1012299619283130646222a4fdc5e113f5295e0c181870196073244ec5e1029d205e3528f728af70d742bd831090130d743bf480186ba0c3213fc6550cfe154c328421f843e22741d6827f15091bd623286f484ff09fc2f0842b09ca02342f08817159d087e1d6821e8dff152c2fa84850ad5087e5638325113a1bfc277821f10021a1c7b94801900209c407f8ace8dff09fc53285e1099210ac04686ff0d62000c56746ff84fe1784215808d0a02053c52b88150dfe2022567ca57029d299633f8a651482087a563c4e511392abe116854d0b2d29062ed8a4094cb176c20c489d913a0c9460a8a5d89aa19da52bc64f0aa615443f78128913b0eb413f8a5709d20c8c44e4a578bc229062158a4302fe2902521cf33028d29062f0827094230c944424961875a2af213fc27f088e11d429282ef83620cfa13fc2ef04fd1dce2f08772899319542f0870a86b32ed42748b6880f7195433f85e100f509fe5208b9706b20fbc50889610992103c22486db150a13942778b7704fe2dfa508c10506b2290452184ef09ca1324508821e949b17841d9814e94871dfc1a1876b148613245424a4389ca13bc5cb86db07de2abc5bf84c98bc20ecc2644a4186b2041452040ad8c9e02b2520ca41172e0fbc3bf83430ed60c8c36d88df155e235a520c31306462202500c32311ad25be2f685b70c821a4a4aac95509da25ba4aac955178d26a61ae833e931b0d7407a4983885a424c1f3495589e225524b7c4f512d90d661ac873f0ff713b42728bba8e7f28145e347278cfe1b2a1acc3590f161fec6084359864a0d64393873f0d4a206c2728a4c8e4f3124352881b0e4d0d66192835912de139431b8c2c92df04142338465082602a422484e5185628dc6178bef0a0225ba1accc4b020a0c94624898d18222e5c1ac8bfb0a0a260c5328412930702a42248982931b0414608846708ca104c5fd80a9089214144c1ca41188e25be17282d11dd23b8c3118ee692c70e04208496188ca0d6248cc5e108691fee2748b8c899310d40a780ad876604a42f080ad0aa60e3c56e841301be02bc5778166820b114c32b80ad09921abc5678a150e821044010801f002a0e341c08105025205ec56e44c9899205343c247b9824212b2264c4c9029a0c94208838d071e1e2c52e8c488f1713bc2728b808f1313c42728962899305342648785952e139455144c988a6053426489a88def176c0a3459d8cfe18ea271c4ff0f711326355865708471774385414d88a605343558f72876b07bc0f6898c86b31324252427f8a0228020a6c4530cae19fc056814d0d5e1d0456784110042007c00a838d07020414094817b0d16177c56e414d84fe053410f42358646234210fc21f09d213945c8421f982a13bc5c2414d84fe1d9c229814d0bba195c211414d88a624643fd891908a6177413f80ad172e0fbc11a845d0c9e119c2328413015e11241da85f10dee1e141b4833f01ea053413681df06b216743c58789043e1fdc27284e311e231423fbcafd069a30d23c2c467082611245cb83ef0fee1dfc1a1878a8eff258407a46f788a611a413f86f70efe25ba37bc27f0bba02b433f83ef1306295a11ac5dd0cae) (q (ReplayFast.packedGroup 6 0x534223835286bf17b424284db079d04e6032802e815702a4294400d801a02ac075c0eb09ce296a075c9f1177d02ae3d0802e801b135c006805b89ce202400dc79d15d1003640a835f005e1aac33f880910162a6c32c81390156006c328892315a213e428b8acf0f1a3d1402d8113072603ac5df8bf315fa0034468435f86be058c19f49238d522d442a047a18cfe1e8449185e687871aa41e1815689af00bc26b825096971aa40ab85410c2a0efa568c385071e016a09cc0fd1ed1006e0b1867f08de006c1c2838d00b71aa4213817d0112150428b80b0805f04e402d8b4b005e2b4461d4af583b63d8248dc325123529fe086830e891f139c57a4139891e04e2401c6510cd7155c33547c18bba0e9c2124139805e2d2c09c876186462372399c6ab0d1f03d419f81df02c61a3a348c5ed05a200dc34846e18ab208ac2cc448f864a04e609c8b4b07ea1f02162c7611e4a118c282848f0d2a043437041398ece2d2c09c87c1065a236209cc1391696276c53f41398e661f0409c8b4b0d5619fc5bb80d903ce2dcc1958b69058a16ec3ba8f2503aa1bfc2738802858b2dcc25786590b42200c26082c51702235a401c65910062f145c0cac716b52dde39987c116962ed426088c896e71f9c5d384bb11552da64e584c110811cce3e081390cb62d2c06c8f6903ce1ccc3fe898f0b420cb418d87cb11ae21044408b5904f91e2e19688c88e670cb442b413982722d2c0178767155220243994139969604e43c547c1969600bc3e08aa688b3199408784590ec71d8c24747c18ece1f025b3c26d0f062c8a4c7c1eb131d2d2e2728b4b064a2d9a5a5cb671696299619688668fb729943ed4b6789ca00bc5a58235846a2a6a5a5c76709da2d2a576c65f0cc22bb25b0c4c707e12d6e0f9820100452d661168557079a16625a9cf3316a305ec7b44b4b8f8213945a4c32d11512d1e196885096870cb44694b41865a22da59fc32515151f0601789f30f812c862ee842c958f11ac24b47c1805e240a09cc7c102722b445634b1b864a2a7a568c05b14130cb446a47c18f822b4456389bf864a276a3e0c1390f8226fc4048a08937f0c6c56347c195a22b1c09c87c1140a03d4136865909ce0d644df8c130fc62bfa3e0c35d0f812bfe2d58aef96423c82568c139158e2b4418d877f15c52b461ae831b15c52b1e09c802f13e62f2a442c885154d2a8e1928796827313b409c4a938d4e2a06304863494872bec4df8ad09473139c51d4a378a36055a519c31911e504e609c8a2b9012288618d8536827300bc09c49bf8d4e108a4c7c5af0ff9262e16e8638913720243cd4889864a27f23fec66f1e5616ea3e0c4e70f811f9e26084b311751f0618d8af48f7f0c6c57047bd865a1ede273887e8f3b0c6c18c88b48a6f0cb443d402f805e016c29b8c0d09ce2f0c29b802f00b61d9c39fca9f0646235229bc02f0a6e1cfc551832311b11cfe3b38537005e1cfa29bcf670a6d1b4e2d682d30da616ea3c5c9bf17991d5e52e83588a6f297429b46ab803a2b1a01bc5490f761ddc119878309fa0a7c01b85b68a6f14dc01786ab09ce22ac1918a7e8d572a4419188c88a6f1d9c1ac87670d5614da36aca3309ce2882355c6530cfe1dfc360835b015603647b48165008e05fc091830f03b2008c1c28f5d0d0e10b229bc02f032a19fc3db8a4302c60da407a826d0a6e1aac27388888d572bd41a68c168a6f2bbc2738ba7179a141429b462d8eae1aac627453797922f342f6807a801b043c00645338be63ada03dcb231f621a5a017c4e500f600bc2778443170514b60f3811289731d9c1ac4483808e011203dc4e5005e01ec27787fd0646226a1bac3d30f2101ee7b3802f032a2a14272807b09de286203dc4ef0f1601ec5bb86650a5908de4c78a808447262c545402f9ece19fc3db805b005e088c2728c1c844700bc02d8195167e13942718a351196306c5f581bf0bda199434887bb0f8208cc118848306462a4a01bc07907260fbc213402f8cfe1edc57f8375005e139451c402f805e13b42728855145628dc0df84b90cca15242f685330d221eec3df87770f06088c2db85370c52185c2b48037046d0dd657f867f0f6e13941ba8b1b119e1d9c1918a9886eb13940ca82d100f618b45f788b90bda14cc0df866715da1dfc1a186970daa0dd2316c19500f60b4427286650f3a1f9c299c5ed0d221eec3de87c10f061b1c1188b230c5a09b42998375068603d23cec52d0ece1fea296c2d10bda1214348862d0f761f0429982330462120a03dc2d109ca14042968bef0bda18b43ca879d046608c403d4b2589fe14045f8407b966a06fc241832300f52bfe0ca8b4115fe13945924b4189da13943b38bc089070b441ba84830fc63c8259fc4e518412cde27284ed143d00be27f802e966b13fc28088b8964b0c8c469421d843a2c8e2a485b896432c842dd45798cfe15e456e4b21844e1df258fc10907c52c6e27684e517792c460f58836961f112431e8412960b008423747e7952e0c8c46647e383ce0362055c67f15ba0d0400e80aa899304241f342478c7e00c41f3410985fa0182055c02108de15f2046c183030a0104084405b960a02343f184c90d4a02ac02d84c90d4a1f9c40382468fcf091c366831b0fcd2c1604687e309921a9405584e709921a9412388150d9a0c6c3f54af988d6) (ReplayFast.packedGroup 6 0xc0402d40d3944e28bc25a885880b71d9c00684af04a2016c5df8bf3096a2342044c4a905e61292006c089064a003432b802f07e21abc2118089029a159c2db83cf042e034c39a87a70f4a1ddc792836f02f604d41c986170a650dbe01786af067e0d0c29e84f91eda0dba069c5a101a50f3e32b802f0b7a11941e740d38cae00bc35784230cfe1a2c10b81c30df614a4227844b0c720fac069825f0b3629c42748a948acf20241a843f187e20c9404443f18dfe02240a6800d0e1e137c36685330d9a15242b383f1026a1c541c985ab0ce61cd22b3c5490d56195c33f80ff0e52119409586df07261b2c2b385a10b562ab2394c6cd0e2a16ac39983430e520dba38aca9909d229d2366c6ad005d159e2b38f2b0f611ab61d38f6b026a119c3568687085a10940c0876489bf1b3426f470f8112053438a8089029a003432b802f0cfe1e742f3868b0d521c3c4f8876e8f3b1bfc006879d005d137e26f802e8f3b0e9c7b5813508ce1ab434386a9084a1f943b2cf430a7d1ab62a1853d030215ee7a1842686a319b41968350879f0f3c2bc4089801a195c01780890d5e108c0a686ad0f7d14ce53984e9152d0dbe54e84e914f1085e1f9802e81131bfc044814d001a195c017867f0d5a1aac3eb85bd08ca18ec07f812b0af21b7c1c287270abe05ec0bf82170c3215f43b2841106de292c5588c6d18e2318c0f7853286df15ec1b7879c8faf053435687d70f7f1efc3ce47d7801a1bfc21d886f005e00343eb86ff113605fc43988871ed5226e355833f06820d6c0ef8123061d221e23d842c90e71a1c2a1486f805e00343eb86ab0dfe070c091843b02f60d040ef830e901f006405847e5838605ec52047d7829a1ab43ed47d18a0a2de2356c02f0d5a1bfc33a47bf8646234427488a48f57198c602479d953613a453b479b8d6a21ca37fc00d0b6f134401745b5814e0da21b7c36f03de13a451d44d38f562ad21e7c17b07e5022626983cf005e03d404484de879f134c0a683ce8af73abc75a85b51d6d0f3e1ae802f0d52137c33a83ce89bf1aa429e85430a2e0efa269c02f001a1a7c0a684d30af61f6a1b7ca1b03de29da162c5490b6d05363b3800c806f00dc61a408980320a22006c00d0112248c27387d081130224273800d06de02240a6832514c9053601786af0cb2108c27984e70fc9022626f836f001a1e743cd8889001a1e5c044832514b102260068797064a00bc0a680890d5e108c32385dd001a2a2c3eb865b131e2664162886f150618d43bf860b06b602c2162c7a70f4a1e0c79286ff150608b4162859907a629ea3cdc79b0f3b00bc5a486af0cb2108c274832d1131137e1b7800d0f3a202426f84e715451e76404800d06de137c3cd4797864a29f226fc80f09be139c32c862109e60c6c52144df805e203c3578659084619b43df84e90f3a2b3226dc6710c12145c4b4863886df00341b784db0e720c942738a9889b71e5c006836f09b61fac44383250b56281c394836d09bd221e19285ab05a2137c4d844db93ee136c59f479786de00343cb889a8fd7139c8244797864a139c40487968e730c94543436f86de0032320cbbd09d22dc226dc5ab0bfe1eb436387a70f06152439c85ed0c5616dc26d864086df0dbc3f584e7136a221a505cb5b01b126d627387d10b56139c5058a3d0bda17fc4da8728941716ac27382d109be2d0a4f8c5ed0b563e142ff89b586861e9c5b380f4910f0cb446747eb8fd6203c18d832d110d1fae407802f06de139c3f5831b15f51fae273831b0fd626d432e8aed15ee144c5a549b58b561f8c3fe436f86de248e19688b086df15245158923143e289451485ab0e7217b42ff84db06dd248e40a85ab05a22d0426fc5ed09be17fa40ac32d1165203e017835d05ea15ea405c5130ce1201e407880709ce2a6a403c4e710151cf626583f28d1f179c345400d801a1a3c26680ea86031aa4180468f801a133434784d714161a3c26b873d005e177435784230cfe01440a684e714762a6c0f7802f09960fcc6a5817d1e651cf634784d70e7a1e8627382348ecb14fc2a185110d0e1a143b284288e7b28e427386590d5619fc40a8c35186217b439e89b513b1199e2738c350fee2bf461886670f41135e5f48a27177e2f84403802f0cfe248c4f88be50d5e177421185430a7a01440e284f9151205340be84d693e3289c5f0880705a217b439e89d113e22a241898ae906be18ac2cf8bdb07a62d6440986e1159d27c65138be10bda1cf44e888070d5619fc32c89b59ed203647998b5b02fe1adc1cd84269247132c01747e186462a22266c4cd005d1cf60f586d28d1f0c1401743cf8e7a1f82006c00d027203aa006c00d02720f3a2e5c16305dd0f3e1e7840194162f821e7c02f0cfe121420086af0bba01441e7814c89af07bc799833f1a9a06c479f43cf8d5e19fc2ee80510112135c1e784e717610f3e26b866509ce01e43578a27100e0f3c54444d780f21abc51d881517e62a6c33283cf879e07bc19f8341068609b414e87211e4a172a200c48509ae139c01bca3b17e630c416886650bda1a3c54d81ef006e1a4c1a180f504da1004591468f97e6199451d86ab0f420d0c34787f68f4317b416886930fc600da26bcbb1144e2f943328bbf0a0a1a440f381ef01b22a22242c9b517d10f3e0b1817d1e7e1d020a6c5dd0852)))) (q (q (ReplayFast.packedGroup 6 0x3647b4804705ad292e45a84ed11b9290e196832510d528fe323880d87a62032344c6850d1218fa1dac5a111d507ae4cd8a9f03d6280a0f4c3b5147e07a44ee451b8a360bea520c0af0d0a1a2479f46b38a221aca51ecbc5098622ba51cc4bd0982235a519c4bd0982236a517c4af07d50fe6342868907f122f6297863487f31c241fc83f289bf130445e40c981920faa26bc4df09ae237a515c4c7094d28862ec855502e90b5e141828504250ace16b82b2943f09cc5774a1d86c2048a50dc4030045284632b830b061e06b4387863b0245232627388c8940f080406c49ff81f63da24fbc60f0b29026e020809a93e30ecc09549ed8ea6008a297c44f0a5d147628e815485df06ac1774763832606340cb8e368d2b19943b18694902b00e440a49e78f3a0e0400249b78b7a1314024812a936b113c30d47eb8aaa1faa4d9c5e1028d26c6301834e934f20cc18d88228daf248c47d45a7980a23b425a8bda86fb1b841e78022847b08b4131420f847a083c4f589f50b3e27ba11ec23d06fa27a42d289e686fb16842d589ec847b16a42d785b118a5083e1078c5d0b4e3152107c5a30b5a319a0dac133028a05246e841a786fa10e411e413f827e06d40a086d6834300f410a820f0bc6053a0c1ca570342060a071c0e3034d033e06781cc931f11141c3806093130374092476986360c9452944578862115a285c6af06ed0f3e2ab83d50b31034e1e780d2892f196424b40738a1601cc7ec87688edb17cc38085f70ed925362aa859684370d0c10d830a92471c7c828870091e3164c1f4471b9e861c6a469c04b0f51015e02b833f01c6008a396c0c705aa115c0e4872c919b09747c6423b88720df411d47cf8b8e186a3e3c7cf0a021f1a3f9c3ad0d791fa63f485010fe51fb623f8f2b0c891f2e3e586c106321fb2460c3ad0bf90d4e20785dd06a5198e2c9815e8607198c18147eb8ba61faa19ec091067922ee4d3894c87b317841ec41f98bc607e2454c0dd0e05090e0108242913700f47b14897908e00ba444c7770ad9221e0a78abf0bf121de30680b090e707f406c486f8c3e18d2284c5090bfd2156054861a90a702bc30d484b823a029241cc22d106f047418743d787ae205e3058594876f176c1db827e902b032404b43a58aa20e940a7477194221dc23edc3510fb5203e7cc8004900f0d9c18547658cb61d92402c34910ed1fd60d88366833f067c0b6469791e21a5c60a46e7881e0012266c02302ca0cfa229c46b0721064637381908537114c19284cc816f09cc14d40a1817e02dc05047eb8c0605d23ebc7d7102e2f2a3ebc4ed1009002600482868f6f1aac31c41a7834e048a3dacfd105bd086605482de816f08644c48295016d076e0ed828c8f63069c07181208f5706a40b64355803a0d523d4c38100451e76818800488170e34205479b861e0c2c3cbc1ad02451dbe32a86510caa1d4c57c40ab814e02aa3b2c6e70f551ce623780e11ed11bee37d8a508e6b2d8c1a28b1c8dbf1b7c797473386161ca617b830e83ab07542dc4715864a1ed2387c30f0dff039432846fb98e209cc5b146df81ee3da2366c28702a11ad607b80228d5b125432846ab8152187a350c61f0c711a6e7bc80048d2f14045f946918dda0dbc292456b8d2e15ac61384ff188519ce048842889a7134c333c3250f51172e1a4834d157516de3ec866e8b0b0d2419a4567868a225a26fcb351192141445d44d791a613ec46344538f361ad422944cd8d6a0cac41b447388e60c5c18c884a88e7222c19489b288970cb418d832b10710966196888c848b0d341a48ac8847f08fc12c8255048a378a201c0e10ca1100605480af03990fc6794818486df06bc184435f86921c7a179c3bf0162021c35042178a2a077e08f84ac83231974603417d96a6036202dc9b714c100de26684b3098222e200cc00d095e00bc02d86ab006e1abc2ee85430a7a070c1f8817d06822b740ef80190b0a0c3a01bc00d095e00bc356800d032200dc49184c109ce23320c8c05b001a00dc0c88b470982139c42a4191895e064426084af09be085c27388ce842f13042d582d108e6139c30b88d30eee17b43ca876c8323205426f8b4906be2d0201bc037001a085c01782f30f4100de006805b006e12bc26f802f0322135a01bc00d042e00dc20184010fd627da01bc00d00b6085c25784df006e0dbc44484b3064a27fa1b7c36f09ce12cc1928a8c86df1e5c39c835f167d00de006805b095e137c225836f006e139c513444b80b60034201844a827304e425984c1118114ce25d88b286bf0b442f6835f0ed9133645484bb1749112e20084af042e137c01b84e717d22a245f28bb103de1994282869088070dbc0064217895e00bc06c8f691e6605ec0bf85430a7e1a1c1f8405b801a12bc017805b0d5e17742a1853d0386085c520817d07e310a41a984031e85085e01781c3038a177428b87f5042e05f4214405b80b60fc43b3835087e3003402d8a2109820c6c3db43cf879e12cc2608852879f287425d885082732eb425d88b080b7003402d8139095e00bc356880686df00bc179c4af0321085e4078adc80b71d9c00684af00b6085c26684d705e628cc58b42f38cce28e210bc02f05e6150c29f86870b9629042948447042e1a6c21442f3805e070c3f28113042f0da40a6cba301e9016e017800d095e) (q (ReplayFast.packedGroup 6 0x21e0238f6280130cec05387ab0012037c0434aa38b8e2e8a4b7c60b07a21b6a3f7c5e112dd1e16357853c859719c416581988f031e043c2470b8e1600ba1e3c5e107660e9435e864f0aa604a41e387ee8b9b19542e6427b87da09ec1f54a9f8a9a26d42ca47818f0201945584a9d83fe26ca252c3d308ca1292385c5e50e152a6e32b83f695332a6463385f518d92a662f685f318c52a5e6358c730bd631c203fc1ad060e01fa50ec30b143a0c3a54ac5550ab20a3a545c3a90d79231e5d984c1118d22f645e863e94ef12a406e80888acb159418741a983520da2321c5d70e150bae17586428dd70d2437546318932038a28bc22f061d141e31986310d15055e28b861502ad111e25384a5023a141a05dc44721c501de21e80768103174472840278176009c0408fb4947b004c00e81069473108420e8edc945703f407b866a8f3f011c02181868b7303843cf458b8a2214fa19ac5b90b160cd24f9c0df02cd2786701841d1d2525de74e841d1c012216357842e8ee31dc4442496d8d2e3142143c021050d1b161bc84410d89221e00e801104250e3e1c784108f6730843d98c1a872f174c4d887eb17320e5a217c67d085d09fe4438abf078a17e413f49038bae10b23f3c0d9061a081c08e8022897f155c1ea859488db11b425f478b87a61afa25fc65b168511b625f878b0fce2bb428982f507a6132c25584a5035a11b409047e78fce22e628982f507a6132c25584a5060e193c2cc47e78cbe0cb445c44bf8cbe1974607830517d90bfe17f84bf0982130c5d34297947228f2149c2971c1a38141498e0684a7097412944bf85fe2ffc17f84bf17611d2e3898f190c4a3b8a389c6230c4e3b9a36cc4fb181114065f68501181d1b3e6098b25186512c636788dd116a12c446246cf8d9e1f9c45546cf897a1c4a243c4871c6e04dc6ef4487828a04cc6e9405980b214c20dac1b5090d1b261c9897e8d0b03dc1fe46738bb20a0c0a8461f92da13d42788bca8b8727cc481437b8d0e109219cc5e50ce507562f5854b03a90a6636c834d06710a5e14c8ec3052e3aca14cc299052a3ac203bc37b00ed164e2f2842c8b07150426c456b892a0faa2b2cf7502bd14c60ec82b68a0742641204279886609e2251c5910ca108ee08c8f4b0475124e2c786508583027c1f34061889a0182063c0c70c52105a04fc055013d0ade1c284a2834706bc091417183b209740af415b83b20b020acc0c70c52116a078c69d0155021e0438188811b1a9c1ae81590c0a1dfa031c593089a03c40318061131e056a031c0f10362068c031808d099614fa0adc021071605c415b83610c3d023607881b1035a164c22683cb02b60d8430f8a2b011a193c249846d056e2e642818059004608a40ec80d90e9613942768715177d140e00983ab0cc609ae03583ec83c303647b4818b808e041a046c59301e206b40d8815b145611341b0861f0ba6009407783db011a1604344818a83830cb447041b995320c8c1968a76817b1a4c32d856a811b03c40d8815b0b2611341b0861f01de0f7c2e9808d004a09ac31f86630d0a3dd2046c0f102b60d840d880ef0b26113430f85d307b60f7c0d68a2b091206a40d18025017a0044046818b8ace170c2128358818325dc2758c20811b196404688ba817b164c22680f106c2187c2e982e305f206a40d881ad0346062c053802503c20adc3288b990cb22a2c2168ffb012608e40b7808d01aa2a5406080bd192a323c6418c9b193e159429888d4817b02f428186c90d9e27840dc8119038233d42988cfa818331fc6708d2f1a4e03042c14a95952a31fc09b8ce0952b05140998c7883c303c41b08593089a187c2e980a70b86078454e866294571194515490f8982130c5e1434596ae0d14589488d961a0d145a74805869a0d245604735869a0d2456145678926194219cc5670db1056e2c9833901b21f6a079c0f302b51b66402888c890f121c6ee81371c69121e0a586d881e3164c54b898f01e2121c19c80d8848b091439a490b86362c32078c0f1152e164c4c7848702b503ce19c826a81e32a5c2c9898f00c62a5411487da81df047c25340ed81e603b448780f1121503b607680ef13f903ce428881f01e6213228ec6a70a392a5e2c9844d152e01841c582b70c3e1a9c54d4a9d953a109c1ac4a9d85b2109404b4a9b8b26113430f81550b26113454b8061004205c40d7830c953322941928860952f164c2268a970d0e174c28e861e952f164c2268a990d4e2a5a54cc593089a147454bc61f02a2078454ac171090f047c186437986f2121a22bc44d08ad2a3632a865903b2085222bc6630b26008403042fb8a2e0bea20bc41708ad2a2e329865905b20a6a4a6c60312992a261a081a901e906fe54481bf036e2412544c841037620722e7caeb068a2cca0a0cb39068a2bca09fc141027e173a540c4f509ee2db252dc5db14b529863048a6093670ea44d94a7d89a20fca21ac3ad086a0f9253cc3ad0de90fee26883fa94e719b414d4a6582460c32530c6a70bb618d215fc687057d296e3578a808e43174c30f41d5816e09cc0ea8720849708b413441618c720b9c31a405f8496017c0b049f78aaa27da52cc67b160125fe56c861692db25fc4ac493589e213b44a840958cf60252499c935167613c4499493589d6139449a47898f1225b42758c1094a7) (ReplayFast.packedGroup 6 0x6341ef8531005a04341868379008a067401482af052215fc05980a905f226ec02780550bd216542aa85570cd603c45158a95085a103406a835d00ee1224293819b018e06f41108437022a090473d8e951bfe0aec1a342418912074609984d6822b3c4c74c8b01037d031e24680c71e323a8c03a8aec818f1c4c0638e9106e63b42063c2790e8640d482a8759066e105c70d407783a204543a390351e921d6435c811900ee063c7388e651cce031c73541d1837a08840e886dd0df20cdc35c8dfa8443013c76a8e171e163a5c15d843d031e0d1a0e8c1c90a4a066c08c86f120aa0cdc70c8e09018e38520dececd1d1a3c1403ac255037d00a601e825d03b22a3420981a11f1e23347e38171031a0f7c0188531005a04341868379008a0a442bf80b301520be40ce80550d0e0a9c2f285d91eba00241a081851fa2090c3468a1b004610342c780d501f613642448075005201dc37886f920aa426408a8ed51c2e3c2c1a58f02822b110411040778d722b7c08c4029886e00a411087470e923d240de86b9023209040c78e64805300a437c86b9022a04cc7344029805207441208e091d823b34769842100ed090621b82bb0c4e180203ac04f0326046437c8ffd2132090457d82211db601d476342419e220904784437980aa17f42a68af3157a17541e486870492122c23c8f5d0b050bfe31286271d49029625480a50c9a09220d0c1d904ba06840af42d393c23a7a166c2cd05a6293a041c65f0cc100ce0198431083611546378082857f177c384425389a204d2124ca6b13d9085617f84b08343104c12e81d91ed20632038c07116160cac4d7407186360c5c4f5405380a60c5c195892c80a723f418d8908805b00b401e825d02e200c42098a8d03b201540c68f6901ba2bdc01183d30a622b1a016c8cd007a09747e38171016602a40ce803104a6104c0ec807100ca06347b48443061a19dc0ca8f5d1fa60f7c26a8fd10d0e17f421680450522095c1578855067616540c285570f1a00b404080530e5a06fc12a893b1be205cc711418d807a08542a681a082b70e3424b40818ba202040c68df480e301c4004c8cd007a09740b88055061a0024078c54d0cd6037c0ad4009807a09747e38fd3119a05c405480a704a6104c54681d900aa06843288f6901ce17c450d85b9020e0f341c683e30b2a00240b680f109b226342a08741057d01c601e825d02e20674018825308262a340ec805500e2422c2c781a1092617c47b48403030a041a038c1b700e2233401e825d02e200c420981d90db6011410a82911ed20c34124802d0377155c2ca418d8842396a016c03d04ba3f1c0b880b3015206740188253151a076450d85551caa39747218df91c72389c7318e59037600cc0c68437057600b2038c03d04ba3f1c0b880b30152067401882530826076402a81b70db616540298045042a056c2aa85570cd60a440dd80f700e106ee20a85d1081a39442108df4836f233401e825d02e200c42098a8d03b216441e681a1061a092450d8f6880e300f412e8fc702e202cc054819d0062094c20986db0b2a01142aa855700a6164c3968639081a0de429581bf00e2227c0db894080e316b42d781ba80a737dc038805286f318e43968afb08aa1d6481a83790c52228c0db894686f3391471f83791c79014e7198e5f1c82395c7128e530576014c0c686c48e5b24847168e311c7610cc15d82550e59104e01e825d02e20f74018853108262c4a0cdc10d031e1d8c0cd8e6e96270f8433b8f69053514c6325908b0b29104e01e825d1f8e05c40ce8a8d03b201542988385080615542a68045042a03ec01a85e508252c361b98e9a882702a420984289603095476b493b927613b449f495792ae13dc5b84afb886610dc2188f0c903b0cac40e499393ea0b444c94af9886e189c22d4af781ba26ec0914af586e63baa579c6db0a9a0bf450d41a58a86069429e4af188f63cf2577c32513392bb6771848d1da92b7e0c78e6c8507064c71d818d1c51064e0c9818f1ce5095e1418256958b07f40894a998c5a311a299c4b30a652a5e5628c3c9437015401d8a1a934300fc1dd48a7914e13d44d04a47948a293c5288923148d21f654b8a99111612cc43e4a99896a13045784a9790f62b7c25d8ae8856b19447b480e1056d01d603a82b52075082e54c8a96819b1abc31f8429019a2baa0fcc5e3041607e42fc4aeb8852437421243d993e2193c1ec4ae787520b8a077c51501dd082e105814e81d3193c08e80e884170f14105814695b311940954aa7865a218a3b0c761154d2b4678f82551dd124864908e7f0c4a3a9a490c6290c463a0235dc6bb15a20cb44904ad186461aea567cacf10920c8c4d14acf86420ca4438485d864a21720ddcc4d037626124cec32d10e12236446899d0646210a446c329064221aa402c80511192b265218aab91ce0c8c55546618cc2196c579470b8d2e30d2321c6430e1500662b08018801b15840064ac3854a2bd2050cfd5014126de34e89b49363177421247cf88921f3a098c4c702611d963468764832319b40c841578d52055a171c5d505c5113e2e989b0805711944db40018cfa113c8528b97000a00ac1de80010362027a44dc05511352b062e986cc9577177c5734691889e1a42137c01104dd2ad632c86508323196c0c84ab1889611ca3efc6a70fbd))) (q (ReplayFast.packedGroup 6 0xfd2086c325021a17ac3ea410d8c020c9411684b7065a043412b85eb09e2208212bc25710cd1806192832d0bd621d22dcc609131616e22f5c6010bd517e627a897c888b174c22245b98bf219c40cc81b10161098e2dc82630b56168431345b984c616bc2d586230cc6098c2dc822d079e185418785f108c5198e13185a10b56189c33182630b5616bc3114663865a0c9411682630b56198c4384627865a23aa311c32d109116e62d58aee88c708b42dc826684c718942d281c104c6118c2d884cb1172188c1e9880d06ea15544da877888c7118c31245d181f6008a231c4630c4d092e036824a8a3b12ec25988ac88c7174433a85b113aa13ac28e410d8a0a118c185830f0686043434a4675948619ae116866386160c3c330c1ad0c63048c314c0dd1ed117462e886250c4f16940e045d18c52189c2e846298b62188c313c2571485098e1318625865a239212bcf69002e0364116825706160c3c1e7879684c7098c2d88623865a210a131c263123616947b480d904ae2d640e04615845a0f3c51f880d07a60dd432585550ab20c2c4db861b0e8a3d1c0358267056e0f9a298c4ef09da2daa131c2630a6230e42d889dd0b4a30dc3008b1a8a6314c413185b10b4a13c448389710c020c9448e460181b2080443986590cfe08b4187826f033e0ecc17e85988be3047415745b98bf208b4036873284c716e42d882630a3a13c44ee426384c615f6196882c84c715f42f8822d061e21cc2f5830b06c217e41318b5904de0aba2fcc3d10c2a1e422f8c4f1163517ae11690a9061515f62dc85a50afa30da2dcc5b912e5174619589e88b770f4430d45b989e230e22c1c70f0f3515f627889708a6b036402c83e68a6313c44b9452f926a13d44b5451d92e616c4483450387821942270c46b0719136e06f8106899b101c1bd44b1898a2b62254c5dd00a1125e139821c89171a1c0ba44898c2202c2222c61109c211141a7445b8afa0a320d5c1ab067d115640d835d0cea2004318833e888f0adc089444184e62c8a21ec465071910e6094811308d2119c10381f7004510de05480af038d10c63d5816d0a321ba20cdc19b030d105e6f781371cc1060e0718182882b08a4011426384c6027c133416782ce27cc209c88702250aee33885190575000e001871c814b000c052424980060922043c003010d0ad600182b483f3000c0fc43f9800622f21e3c003078d0f1600189688787000c3f343c1800616e21dfc00307810ece001866a871b000c401437d800628aa1bcc003088d0ae600182b8856f000c15b434b8006234a1a3c00307890cee0018a40866f000c1be433180060fe217fc00310ed0be6001852e84ff000c13f42f580061332179c0030f510b5e00186de85ab000c3b742bb8006136a158c00305e50abe0018b5a854f000c393429180061b2a141c0030bf109f600185348487000c121427980064342138c003077d095e001827c84ab000c79f424180063cba058c0030161008e00180228477000c2f842218bbe2a4a0f5c65905b507a61128885001907461ae82f48393156c54741bf86ba26a40dec0e3061906de2f280508367000c1e1402d805a16ea0d3c5e501220ac2016c02d0ef9007600e8b048343194403ec00300f9067e0018a0a8337067c0c44193874204aa0c7c00301fa1ad20c6c22f0b2d05ce06e812282e31bfc09141599baa051471c4119826e04cc6f041158d5e1732088c5eb13f503c610186f281ab17a44fd400380061b0406a831b065a1f0a06ac7f106321f32001c6c1032a01947b387cb00061fa418c87c6818f177c02840b38b0e0c2a03bc5e1076609c203ac0e70195017e1d6873080ab154c0ec8178809f0d8428e4017803e005c7b4827d01b100ce0f481ea805b089c05b4029879a0f8a004c25d001200b4086841303b20f8c33181b6801309740d08f8f005a0434209803d151a076402a83df006223347e381710a620c341bc8045001218e422185df0e12163c249824908f21362004c03d04ba0764546841303423e3c4668fc702e206341ef80310a6200b4086830d06f20114148857f016602a417c89bb033a0154014852b00ca164c004805f009e17a42ca85570cd628ac20680d500ea01dc019818f018e1be40998110818f10dc84c81c908b6188c76c81a71dbd00ce73e8dfd006639e203bc2bb0c4e2be43ac875b1ffa1cac16a837304aa0ca40d98e7080eb01d41b98e8f05fe25dc7528255138901d673f8e751d9e382c0998a3902e6209202fc0550aaa095c02f8a1a809f00b408681a103b20974209803d1f8e05c4466802900ca00245468f8f07be00c4298830d06f201140ce85930a5602a417c89bb00aa013c2c7861b14360d7402fc2f30485013e2bf810d0b2a0a0c2ab866b081a0354027805f161a3b6a02fc439034e1d1c81a8f490eb204440998ea71d020564756404f9dc20dcc7504029807a09740ec8a8d082606847c788cd1f8e05c40c683df006214c4016810d061a0de4022857f01520be44dd819d00aa00a4157804f00ee26e403a833106ba0cec30d85950aae19ac51580d500be10b4206405f8326017c244811904761be42818f0680bf149c0638e731d42017c75540c7837e0744568407785ae27dc1b3407593720d7430d85951db63a6c78a8a2b00e9013e0d08031007a09740ec8a8d08263e3c4668fc702e2) (q (ReplayFast.packedGroup 6 0x1a408180fb0766054c7e383e7172e00920a9c2630ce2003c28a82d9020603ec1d9804b0cae029c7e8867f0b3a077c0b88516804b195c7e383ed07ce11e43288f7b004a030a034c10301f60ecc32b839d074e11ec2e8839712c61944153822f1fa23f1c061404b801e195c086826300d2054c025847908fa194433e86831f3a00145cb8219081d012e0078515021a098c02585dd0f820e9c216819d07ce2e5c3f58ac30225012e007851502a601a4263810d04c6195c1cb804b081e0014328847708720a8c31c81130616002422b83e68547003c13183970cae103c002810d1ff6198a0a9c515001e15642ab82a080d31454007810d04c6054c173867d0fd6180c22783970c7206340ad83a712060a8c03442e7801e12940a98515021a098c1738103060e11ec11d83ed045e2bdc18843078cae3dac328804b0dcd0b9e007851502a6098c32b843b0096103c0028651060e0b9c11d4307875e0fb401e811282a71454007855902a50b9e1178a1085b33da428a42a18ba23da213cc18d03bd095e48285af12d508661f3819d0859077e32b823b0ca106ae1d783ed007604d20b3c00907cd012e30583d100960e3c2ca404b8c161c1a020c3cd08de128a007c10d04c619b416c804b008202a43058f9d07a2095c19d84450c721654173864f0aae003c54984d9093229cc18687f501b23da415080df010d010616c866d008213641a9822f00960434131800f0536077c10c86090a3d01061e98353045e012c16c810d04c6059c2ca86090c0629cc32c86ed0a4a029c0d582791ff601041248fc713ce0f9a13cc3d30b2a08bc872830704921244409416786a6012c08682630c9e192c32385570b1e18e428a8167036203647b48279110e021a0b3c04b02ce0c321a9c04b05b2098c1a9836f036214821b7c19906de149a1a9c3d30b320c3c0b3c3d3023a126440983b280970b6408682630cda012c26c81670c160f4412b800f0b29059e16c866d009613641318671021a145432c8167045e003c0ef821908ae0fac1f1881300123f1c7e880d113ce0c1c198c3851e7a044a10cc65904c63dec2ca8639079a08643f5850f0226100c50d802300920fb210cc263021a3dec31c8595079a01a432c80410046100c7b440698cb20b7c03480230426100c08941df801e08bc32c867f03be115c1f583e300120e1450d811283bf003c2ca8639079a077c52987ea83bf196433f865103be16e435a41df867e039c237416784c619c418581671fa21ca2020c0130081059e13182d90cda012c28a8167021a136432c82190cfe160a034c6590026004403481df07d908664a6864b0aae16341f583e3033a26842ee8b0f0851059e131894d0a2a043402582d90b2e18e40b3830f0ab208647fd811b00820eca10cc12304f2037420941678b2e193c31c894d0cb2038c1ad85b904f2059c2bc41df856e0d4a007c5910b1e0fac409800f0c7104161e687388083081c08980411575023e1ad80b08097098c08683d30e8a012c05483d70c16111422886390aae0ecc10c82e708220eac047404b820a098c1e985150662163c11786590ce20434025860303be193412487450a51077e3a281df156a0d9c058868313ce00140f08f6f081d0cc632c83d3045e1d147bd84bf0b2a008c32781df016201a429a4307a1ca1a24249410584c6043402583d30ce2166432781df100d012e1e9804b07ae182c12b844508a218e42ac8557096e041410c83070785012e33f83d30e8a29cc32c8ac7009608bc0118331092614a632481e080970f4c3a285990c9e0ecc0ef80b100d20f9c02583538092044a198c3d30b2a193c2aa84b703be0c1c31c82790efd0b66131810d05b2189c30485150d220cc42c7860b08ae180c29487f506a6196433a45298c161824177852886631a4413186270c120cc43fa830a8d23098c3a08263021a0b6431385150d221ae42c784570c1619643018609202e0d4c33ac4930cea0c321a9c9e7000a0f9c0ce83528d73163c357860b077e196433f86b59ed2100c0f04695802a090a348c2630c4e1454357860b077e1a367b4874d03c10cc6131810d05b21454071835b0661038e18880e3067d19d60b880e5014e11bc00a83831f8e0f9a333c541202e1c0c184462784c604343a885df0a2a189c7b4848389060362331c1710619189e1318751021a0b6431c85df1ff61454198c631061d0b661e984cb07d60f8c198881305b2268401a8fc708d612fc068908b0719054e32785570ba2054a311c6af016243e431c45d1820617420b0c6af015205822f5c4e709da2cea2dcc35b04f200ba28ac10d14e512de327859109590fce35785dd0c690cde0c78f6885b31abc2ee878507f20fca132c64f09421662125c08702510436131810d045a0dd412b860904ca0b6405883c504950b6628a869084cb2034327822d04ae0f4c3a281df066e0f14035826500960f9a086c2630b72043411685eb04ae0c9416c84b708bf117c43184bb14f5117e25984c110c90b6619282630b7204342f5822d04ae0b6425b8aa7065a13d441042d984c616e42f58325021a0afc11682570d5e25341df827109f229f4333832d10ca188c16c845f10c5188e435800d10bd0b661a48a7f0d290afe16c82be8c2b231c25984bb116d180613883f2896f1abc1bb805d14f9095e30583d10b350436192810d0bd6) (ReplayFast.packedGroup 6 0x7ec32a854d029e19f415a44a38822203c0fd854d0caa0ad2197c00f002e09f409e854d029e0e7c3b984a3065e0b5c45184f7106112f627384f31705128e4eb84e7139d0ee61d487ef05c62e5c1f1427d8656005c09f84a282a7153413e413f801e1dcc0a9410b8216271c25d883a821712cc26083b8818b003c0348017027e19f4340810b018904fe007854d0caa194420180e5027e0afe41d84e7107d042e085854083bf26f427b8900826313cc47f4069802e003c0ef8069075a04c415f44b78b6216a419788ea857f005c0ef82bf03be005c251c3250933267c2d289a285f7050c327812a826310d409882fb0ece12642d885a912f213dc5ce4499802e077c248c32d07f904c626381311f0203ec0c644358286044c2a885530ba10bee44e80770247192c32786550aca037409181ad05f50ff642285a510910f6e1f6849b07cd01a600b81df00d10c2626c827a80d301a42d885a917b213b462042bf8b6216a41928aac80d30afc2d2806913bd0afe4f184ed139d077e00b800f0a9a0c241d682e302860afc0078017061215341d682e307ce0f440ef861b0b2d077e184800f075a15340a188c10d0608bc0ef820d14e50ee646185b110790c260f1800e857f00f47e3800910aa165a13ec6bf0b76165a0fcc54d07a61afc1178115050606cc54f8744822b059c0a1410b87b62a7a012c23b0791005e00785db004a10d408a81f90022005c342820902160ff200bc025001e176c08a82bf002e10d40a9c71509e6217208ac00f004a176c08a827f0e121abc0a982dd0ea20ee437986070572096c08d830904fa06c42a043b98bb61d44357865510de112434d83f685bf0c94553415385ba176c13f896f045a054c0584115801e176c1dc80250ea21c2416f86ab0cfa04521dcc00f0bb6009438486af05be03447ad824b01561502125c4cb0fb9051e00883b90496051a23ac4eb09ee2dfa125c3a50caa053c327864b049505e623284c501dd054e08d830e802f1abc2ed865507e6005c0a98449110a21ba0a9c69b05b5005e1f98655157a1cdc30583a305b6005c3ce4025801e176c0128abf04fe00440bc83ad0476054c227c0f90251054e0bc800f004a176c1d685230cda054c12ec66d0d7613dc0dc41b38caa19f42a7875282f319b40bc800e804b003c12e80250fe60eb453986f7041a06ca012c00f04ba19b40a9802487bb02a413d41b38bb606cc02a42e785060d1c0a74025804a0e3c27684ef0b5226f2012c2e7004a13cc2d48b8a878f047402a43c38caa15921dbc11d0ac90bee2a9815f06150b9e5e285a913950aa61ee80090d7d097600789610cda05e61ac81538bb60ea43b989b305ce09fc212815307da0f8c12e8837131d054e1d485db0ee626cc17182e7076e1d7c54582fb055210941e3827f0c9e195426c8179172e1d1423a815285f7176c21642e787520b8c2ed842d033a1c8c5cb84248553024c58487b682f3136454585510c96193c32a811d0936226c3914147828e05e41dc834684c719541a382b70d7906ce3148346831b09042a882d482a70c342bc87f480ab0c3c02a815e802f176c33f868120620d9c204842905523fea007c263001e054c0c686af05ce0a9c17d844f08a20f1431c82ff00da09ec1e1849103661a7400b8a4289231344344867b0922290a1e1c18d001e0b9c13182fb089e054c3578451078a18e424c81b30d3a0f0c00bc01714c912662d0818d001e0b9c13182fb089e054c3578451078a18e417f806d04f6134434482a70cf60a8c248c1e11ed211de7ac840288a30d8428c8154889f0b9c0c682630677144c265878485cf0b9c228833b089d1146173800f0b42113c3b382a2889f0b9c0c68153001e098c222c6af14fa13440d28437078a0f5e38487210c710b9e1eb844505ce0cb4279889e888b003c1318153031a114422283d70d5e0fcc3828a430bba1abc32c801701b201442118581089d115e28e84df17511146196845085f31cf417c853c88a30f5c41684f511590f5e00785a107ae086419684f31141104e2098bab097622ba1ebc263001e054c0c683d7088a1abc1f987050bba0f0c32c801701b20144211825b089f000433344458d5e132c29e85110c0110e633f81ea8827130425988be87af16840078219001e168419683d6881f13cc4a143d789ea20ba1e1c5a1054503361f985dd102203321d9c00907d10e5e27284ed17710e3e27684ef16d90dbe4c78982854f174c153435383c23d643a942a78d4e181431a418d831a2824153818d09e215f419dc3250ece1e1a153c18d054e2822183c52f17850a9e0c682a685cf0cb445642d991aa12f445642a7865a13b44564243823a07820c6c5a1001e063419688d6831b090c00785a1031a0a8e192877a831b1d9c278818c84f30cb447742438b42003c2768219865a22ba0c6c32d105d054e0078153001e16842d7832d1089054e196815282e3008400a821282a7210c2d488e0821b2a5c606406989da2732025c4f31785009627684f31381003e28a800f021a098c01282d90096040c07d83b30202195c33d8609048606342e8404b820603ec1d98153009601a41e98161898e0f8a0a9c19900960f4c263863b07ae279c1f1404b8a3e29f402e860b02c1009628a800f04c60b6408180fb0766009433e860304f10096131810d001e1454338804b05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x401882bb052100c60008a930bba0d62000c00f000219542ed877312de2af439b839f081a019c38480310dde030c1fb406783c6000200bc9c3123100060078053002e06bc000806680e30c6c1a48ab709e62ae2033c00f00530cb418d887909e621ea00bc00f04b2005c007831b04fa2b4c2798ae2802f01c403381a900a6196c007866d0636005c386814d09b206ac1cd8028835703640f98336829b06ac2f486930f761ddc3c1814c8353014c007802f035101c6007866d00e109f627784ed159901c644984ed0ee1019e007866d00e20c6c2d7827d09da26b2000c6590d5e17741f9870500a2108c3058365077e279c3ce8001079a019a148c00f089506ae1e986e10355096618d8258835712fc19b41a9865a0a620a6c3d30dc205341c9839b09fa063c296414d8bba10941f383ef15ae0b12029c00f0352196402981ab029a095c357850b09a229f416081a507f2071c21b86230d0601b41f683eb08f60cca12bc1ab056a003c18d830709e213dc56941df83be256c279894a83bf13d427b8b748363003c18a41ab801e04c6196831b10f613d441140538352014c4b082b5026229f40d586091eb618e20d5ca7d1eb606aa098ca690b5e04c427884ef11fd04c653485af04ae13dc4e04053801e014c3b9813080a7003c336805309ea0c6c13e419989ea24ba098c1df063a04c20a6c671033206c416580d91ed227cc799404f81b2013c0a680d8835719642688a7d05821c240d58f8f01f61a0c1f6847b0521062e06c8f69110e062a18ac31b03bd06a600781a9064a1da427b8716860f2494277892a85831abc53e850b034a0ffc2de805d093a193c40b41a9801e19b415a8893001e13d438b800f062a13d40d442b58bba0e9c3e0842d21262e5c1f341df83be2b3427b892683bf13d427989248263077c27a8130855324d4183427d801e2b942d789aa84c70c6c3514205840a251c2748964840b13dc2758b8283eb195c21e41b3984213ec60141af801e0d420d4c3251229054e4af84e91281041618d801680ef13ac5be40698caa178404a405589ea13cc4a3404f83523cca012c6af0e09005e1968882801f003c00b804f00aa01dc1d6867b00d20e3c08281f5040a00941974105801e01541d68069071e005c02780770f920cba034c00f002e013c02a8077020a19b40078017009e01540a9867b00d20a6a0a9c3ad0f92050c3278123025101de1d685db14c21a9c52486f7074a0184123406983f60834012405580aa003c1cc806900ee0cba034c055002e003c2ed86a7149218340a9836100d1054e00b800f0bb6015435381551492265418681af05fd04fe59b86d482170e8c44e407780ee005c02a800f045a153433d86550e1e2d640a74077802e118c02ac05500ee0416196832b07f901de0078655002e01dc06c854d0cf604140fd82b4820b003c2a680170cf619540278077079204142c140ad86ba26342c380e2813f100c083407780aa04fc19280ac80ab013c00b867b001e19542ed8a610d4e29243068a730212042c0fd820d02be098c02a83610c7e027c1f385710e1d0156530867b0caa176c524860d02121a9c0aa805500ee06bc16084088217036453940778caa19ec2b886510bb6298402a80e500b20c2a027c00f14f2005c33d800f0caa01dc0a981f5009e15c43a98282809f005c027810b001e01dc0d98153060a07d4102867b055209f42f0889d0c9e154421283b1172e12b2176c5f9130e245a154c655023a008c1a38a6a82a7005c027810b001e0c144d9827c809f003c03b80170d4e013c28d80688217003c0a98077864a005c33d800f055201dc05682ed031a042c1e342ed855201dc19280d9015b02b424c40778552005c00785db0d4e013c28d80b10c7e0344176800f002e176c15486a7009e18fc28d80b101a219ec03b42a9802e19ec00786550cda15341e987530d7e08bc14187c905aa0a6a13ec2a904f90ec67a1842485db0ec402a8655023a0d1c3fc80c5894215aa03bc6bd07da0f9c327849b078501a61e28408802f003c00b8069018a0c941d682e3071e0bb421a85a505f62a8427784f114e201dc48f42fb875a0bea21ac00f00d203141d6838f002e2bba1c7c20308690bee26883e505f6119c198c469029d01de2f0807701f209fa062c32d064a01a400783310de6080c1c785a5092203145414491866212441c785a5001e0cc417180690de6080c19284c2871f003c19882e300d21bcc1018017064a2a1c1d484a286630e3c0078069064a12dc2d2833089870ea44cb44b7801e005c0348325073221c2251c4f314e912460078069018b17542a782e30cfa195411686bf06fe1c3c06243fb931e10921c7c069002e003c176c22d155e0bb435f4331873221b2197c325133a16943bd42e791b613b445942a98b4a0e3c5c584f3178909f613e8bc909de2dc213ec4ed0f2507e65198bc9098622ca0d9c6550cfa175437982e303662afc15b41538a9a20320a7c20503ea008a062c13d157e08140114069801e01a4062814f07f60eb426882fb07da002457b830e829f29e4007410b8d0615bc16a40c5802e031425b80170922031613e8017001e031434185d5079207e40a9810b0ae60416082854d0229042e32a83310f91031600b800f04fa04f410681fb05ce07e419785b1021615340a7839f05521dcc06284a3027a) (q (ReplayFast.packedGroup 6 0x9d633e8274897f20b427588ca8297052c72481371bd1052e09d814b1b9d12f62788b7a8977391c0998e84828b12ec0a281331b9d12ee71781371bb10c6e473831b11050e8633e83a1099a3dc213bc7b104ee0cfa25bc319125912ce28f84d71df112a672681331d11129645a84f31149128e3098a36893b17cc61f441b821a106a18fc4890b35054e18f81528937051c02a827d1246077a1e8c0b107a20faa24cc6e509ea139c41442f1880e0bc2093c55b024d11de1e6838507661662082c3c108ee041425f448797a2139c60e42cb92f613d45ed41b38ffa11fc474410d821a0b2c2cf84e303650b2e1658c2909f6301a086c4870b3e0432243c2cb18890b9e20d848705cd12465f284e71861123e34b896d0e1613ec605431f8b4a16ac470831f160d104e32c809f039e104a042c0851ed111de33e855508eb1d4c270802288e319f42aa863a885f10bc350446389ae3c6a20bcdef028a105c4548ea888ab153409144519d5204cc730444f882e052c09d8dd4888b0e04150443d89ae10f2220c8c511a2141447d443d8a3e3c6a21bc6d102eb01f40ba4159808e3d1432880870aa2084a08cc11902b1108e00f8015020d106e20d8422821f2ec40878ae8886b13d4273896688472ff462785050d9d106e59286d90d9d073e06c8f69008e073a209c591061d103e25e8640881b11d44a143ff89de13a427b895c87fb2184274886687ef0fdc27b84e912210fde48684eb14310b163bb87830c2e297c16243f3967a139c59643ef89d613a449f43bf86da18aa14ec1e705390e8e4c8854285d70bac27984ed17190dd64fe84ed14050d4653184ed14cd0c1e129830703ee044a037c6a908763dac1d384670a7a06942a1806f0af50d1e27884f511550d165368004862b153431d42f3866612b207cc0ff01f20d1a026c04d05e60ce2039c4e700e50bae5b784ef178d0b2623b8106856b1abc0a684cb0e7a06940e342b38d4e19ec25440c78cf61a9c063428f86361ef418d828f0a6d0a7e32c83f6851f0c6c1a88767051e0cb4275887e851f19b419689a685170ad449e42598d4a115212ac38315e1065e354845082171544085416ba07a00e6008816b0cfe00e401d819a80e7065c03940278836009a126c4130b4d08c63578a1484570ed406c41eb83d612cc260889083d7223c25d8b268117179404582b283d30a3c0d341e5870a012602483ba811319ec145400190e60e641eb800080e311a423382af022500c618383e48003079432c822b0062000433f81eb00e219fc12a808903d20c52044c72509e60c6c56a4071845607940188088800300c40f2822b0d5e000404482bb00e20fcc38282550bd2182c16482310bde13e41df81308463000404182550cde1e9c3c1890b04622b2c58c8441141908c600082551216020c33787a70f061cbc1198375049a0e8c1c98471164226c403c83ef053e0b142b182eb16b901c604186af0002095433787af046209640388f850bd2142431c84f9059228c42a042558cda0d12044c6af07a6132c1f183eb011201b42ee8785034a095202ec65908ca16f401580fb071900c611581e500620aec02e43758002020c485897f063223d202ec7670d5e134453e853d086e0172115c3750ece08aa1ebc22d06160c3c0d6838f0c610f1e46784e511b50f0e2ab8a8e876b08b41878659023a2b1c15743b1989613b45f140bb972e02ec25643af875e13d42738928875f2b842758926871f08b41878b59023a067a0f2c1e50cd60e3a121c4af0a8608520f2c38f16b207944068559066e08b4121830e874b0e6c1f343a38632216a1cfc38307cd0e3e0f2831b0f7a14da1b5c13f06d6281413985ea86d70dac1398b2909ca2caa1bac31b06df253c276848e86d71fec5e34345863621f20f2c76703c90c7606c80fb055d07960f2867f0cb203647b481f3040203ec145c23b07190796145831d07ca094c327846908ce040c0f2432f89a20e9c1f183ed172e424c21341e580460abc0f2431d860e15640f981e4860f0ebc1ce85d104760ffa145c22b045a0c1c185830f098e1982115c31b065a208c278888083cb08ac14581e4860f08b4185830f035a18c41ba89b7094904d60958135035f119c2e840758d0619442018074820b214c4da87b8800306bc007844b0732003c00085ab020909365f18b33049a28a216cc89909762d92001c1870802000a16bc39b03550006000800f04c50b0623284c707a629dc7b44153876a239203bc15309ee01da125c533175e13044614089806a092c26583d30112268215ac4e5127d09f613e8a81081d015602a8956852303640fb833683c70cfc0b180b081130e0c044400180020a4443981ae83631cd41a240f385ba01b4079400180021a9c0f1867b0b9906665168b6b09d22eda0a3c199056903ce0798268800306c40f180010bb61fcc1d681470c9e113c1a3400183c619540d885db112e000400782c10d5e1d4443780af08920dac00283f68597140427f874e85830d640f181b1001e26cc545855105ae0d42025c53100962e2212bcbdd098223ba0d8c257000206c42228a7d086e3d6c1eb41b18002095c06681b0856b24dc4a8427d9502254a0f1c0010353003c18d832d0cf10536355898a80cf177415e83a706de1f02029c90f05b1000602980010ece06ba018c3d3098e119453b8b608003) (ReplayFast.packedGroup 6 0x9c44280850462013a042c0070cb2009c14786af06ca036404282db0886091404e82610e09020e0418130814f0bf47a381088053029c0cd402782621964014867f01b23da40d588730c7a0e140138f3302fe109c042c131000e0194041c28f01031d9c0754027805219fc32c81310356001c0328027010a0e1431e82fd01b23da43f280f70402080c0f388730ece01f40e1865108ba03cc07a826d07c612bc04080db02a61f640a585b7072a1e9c1198f21109e13cc428408187c612bc19f817f04ee020c25d84a9172a02042ba84c08107020c169810f065a12140928ada81e716d4090809701e5049622c8b78821f0cb424287d10fed02160148131000e3da413b87e50356132c1e584ab0b160212082c3cb0996142206dc4fb11160d3447d408585de0fac03680b080e7114409d81491c7100a609881ab004200a40398ac5051a0a3c0038065048a0d9401386190416388400f8085090204940978e4e80e704c4014828f000e0194122876700420d940138085131201cc36181e9094a0a3c10586191c9e138c082813307c23a2c7808ef71dda06045ca84211c2501ce1478065048a0d9410586191312393c295816f051a12042718105021e04cc1ef8e8b1dee3bc40bd8539086639dc77f80db091a01ca042c029051e001c032824506ca009c30c820b0042132c4398efd051a12042718149010a3a2a082ce4f026e37b2014c00700ca04c47b481ab020219f432c83850c7a12cc0144083835203aa014c02901d5009e0938873009e001c03281310ece06ac01381c301d5009e09881270356001c7b480d904020e64439876700ca04140a0802708c20f343f281e70b3600245178083131206c40a283e709860e4c0a540278282049c06c8201073204c443981ab1ed219fc0038065020a196401383890665009e4c4861104e215fc0e181b1067e009c0b1806d0911070e1cd81bb8bae101c212402782de0cfc07a814502fe1f3c2618026836316d41b480970f1d05060988767000e019408284f7010606ac06c81e707320f340a0859b08c200241f38393065a130c0a5c66f0f4e1ddc2b681988283049c0988343067e058c00381ab079a1d9c032810509ee020c06c81e70732122403683e707260cb4261866f0f4e222418d4127826206ac1e6800700ca049c147824501b221cc0ed8557020a0e641378365028206c42cd84810012052a0d8c85510a6166400483d0828321cc06c8127037604140038065073209bc147824503b6155c1b286590282027413481b10902051429d83a50d1d06ee12d859b10aa0b92093c3cd0aae0364093814180121662093c13110e6001c0a081c3038a0c7c24483e71e5a0e040934141800e019408281311ed2040433e839910e60364137865902823cb40d88357024d06c61cf84928283155c1b2857f02de09a428783e705e21b8c0a040a7812e029c0b641418702050414c802709861292013cdeb1de63bbc77a80271c2105061b2811904c60512082c1310cb203647b481f3040203dc0d583d50209042e2038338800f04c40858767035621cc017800708c20d62079c12706c60612003c131021621cc017867f000e03cc2e9841881e704c40858873005e3da43b3865901e61464090833f03c605040bf840506b103ce098810b035621cc017855b01b219fc32c83cd070a059c2cc4007821604c4439802f035603640d884ff0ba603cc15c816306822a8c003851a836304c408586590d62190c25c41418cfe03d42df868a82431f4c30e410b826206ac29281210a36118409881bb0ece05041d8810b06ca3c040d8841b0a3e3bfa0d8c28f1ece148a0a0c1310ece048428d846103760ec4098876709c2048428d8461051e09140dd802103d2042c7b38141070e06c43348805050e12741de80d903ce12d42a3858903a615a224ec76708c20a3c122810b1ece0a1c00f849d096b106c28f836b1d9512767b381411e3a3c5414c81251cc604cc2468ead1e3e10042bb43b1896a13b454c862d093a0ec225ac5050eaa1d720f4c1fd03d106ee09083cd03750e1e25a829885af2f3c5ea85f317a10486098812105ae0e1c0d5837f096626c428e4387826206ac0988767070e110c28a451d879a18621c3c121089a0f3430e42d7870e06aa090c1310a36147409085dd05ae1092090c1310356146c28e81211eba1a1c00344b3867a114e0d5855b039b0a1c178412186ca147428d86590d6209d4147861910aa214c122812102620b5c28d412182621d9c0e681ab003e155c229812109b2085472484b302663a1a28ec51b0a3a14962218131051e148e3b385c28a3b04c40d584070ed5146e25c81308a3302a430e45178ab62b020a0c5cb0281145614787d684c7201413182448a130e6c1f1450597ce1cec5f1450195ea3ab227fc603009d13f6168876c886b10d45df84eb12b113862e78349069a2ae2261c26306350ebe29d80508263138403284c3075e04c445a84f5106513ee47b88ed0dae239a1d7c4c306320eba137c26f024913de43e834d0c29138e147861904163bf409d8e4e890323cc44a88f710b2120447d44e1898622ea26fc83309e22372266c4ed104d098e2d58262898703640f98201098600c611d80308987130c09ac0d903e63da42e8839d0269130e26a84c2898f156c32844c3851e1c62260c1331d050b4e040813305a5))) (q (ReplayFast.packedGroup 6 0x1247b48149001a01547b480d9040207cc33e828f0cb200dc12480bd00fa096c06f40378cda00dc006804900aa10e47b480d9051e003c26c8215087a105c00480e306b605cc067845080ab012406c8037001a0a3c02a82bd017a096c2298f2d0cb2080433e81f30492193c03140558092003402a80618ece019a02ac03700920034147800f0cda19f432c82db09b2085422981cf0396147c03984628093036410081f3001a0a3c04780bd00921d9c11d80551ed21ffc0f985d10ab61964087806104d204ac2ad83df0722171c31c406184c2174c33e850707ce263c08b4055851e01243b380d903e600dc100823b011e02f400685d3001e01843848f69021e04ac25789a500a901860068049051e00dc06c808f017a08040f985d304c2143c7b480fb02ea043c319806080930a3c06c808f017a02e47b4800d0ba619b4024870906b101260f985d30cb2098406a8049006a0d2c2ad8117108e181c18440d584c2174c33e83ed053e136205ec20103e619f432c8249061e156c2f840b9801a03640f98201017a023c01b828f001e19b407a85d30b66188411c870901aa03a410a88150a1a02e207ac2610ba60fb4074c4d90d5e03d43a8408f81b208040f9867d0cb2023c11d84c70541023e06c800904b60a3c10081f3001a174c33e800f0cda19640748f69011e092403e80df81be0d042e28638811f1c2426c821507ba3b941b683731df63aa4200808e81d3196406c8201051e19f40f9803701d209242ad864f1e5a096c00681ab00c7073c18687f506ce12b4031863881d3003406c81f3040202f4004825b0cda03562e9870909b20fb205ccebf1c3a3b2477280b903ae0a540ae40bd806a0eec1a5851680b71c1412f827a80ab0644336866f0f4a3c944998a85069202f2029c07d039a008a01bc2a7001b03640f980371ed2043c01b80d9040207cc11d800d095e04aa01bc28f006e000433e822d0cb2155438780d916b20aba01bc00d00aa03a40d480d903ce016c01b812d00a500de006805501d206a406c81e700b600dc09681f8806f0a3c007800d006e01540d480d903ce0354074805b02220a5c096c10503550446491821b0605035612b847f065a1ddc47a885b11f21e54088405b8332016c20781c501aa248a079c547065a23a2074c7e301d1015650380f3001a03640f98f6901ee19ec257865903560adc02a40f38cf600dc077c65905923da202bc1f301b1015617e83e2806f0034257828f0cb219f401b80d91ed2079c0f9820100ae03a4124855b00fa06ac08e87ff00aa0c3c2e485c1001210a44c881b5093103a6336861508ae034c12584fd04990156147800d006e196406c82010cfa07cc7b4805703ce077c0a3827d00aa126c06ac36d0ed9015e1ae89a906160c3406f805900ae0bf406a40378cfa0034147800f0cb200dc07980d903e60804124855b03561964147800f001a00dc079867d01b207cc10082490c9e12bc45d80ef02d201f4074801101c204741bc87f5061903ce336861503d6034c125824d06be17cc09640378cfa196406c8037039206ac147800d03e60804257865904920abc327811d094e144c45d4037801a00dc19684e709d2126422982d881ab12bc1d940c18cfa01f4011863d0d990036147800d018208b4000867d0aaa2842060c28f001a1d9c00780d5018219fc06c8f6903ce07cc10080fb02761ffc03e814904da18ec0c8866f0f4e08cc1028f2107ed0306006828f01b207cc06a82010182003c0f387670366076a060c1e70ece003c33e8f6901f6030403e863a8183064433787a51e4a1eb436387a70eee03042b681bb08fe15142e881cd040a0fdc0b1840c818303040e081c70c4902ae2688377015603ca06ac00d051e196406a8f69037a0c7206ac28f0cf600343b3800f0cb2035406c81e703e6080411d86510a8a076c0dd869f0f1224cc1968145078e09cc57f40d5851e06b4100800d0cb227fc06a41db865a12fa0ddc56903e21eb40d8866e835b0a3c00686590226040c07d80d58cf601f405bc651142208a411d400d851e0364006822d061e000418581ad0c6219f41da400d851e06a406c81f303ce3da407e80f70cb202dc19b81bd001e035400681e30f5a1b1c24381db13f607a416b40d58cfe003c03e8249032219bc3d387ad0d8e06ec243819903b6035423041bb8eee15b423f8393037607120dec80913520d740e481bc83d3139c3d941e38bfe191462b41c786be17cc4fd8a12836706cc32e865b04f106ce33787a70eee0cb40d940b7851e06a406c81e7001e071c229800f03a60fcc0ed80b70c8a070205bc7a70466121c16880b70df9076e51184e71469074e0e9865d072e11b4273821883a719bc3fe87a70eee11fc61184e717ad071e0e287ed0331071655984e709e62dfa0d8c65d0cbe0cb445f41a9865a12620d2ca6f0bf505be1d3804e824b183c0924163883e18ba0a9c5d70129052e2ad867b0c1e0bf42ca41498ba2175c1d0414590ae13c440f41418d5e1344079413b95ba04bc4f9413789e22c0a097c289151104b67a889fa824f02441cd8592824b155426e8f2d0b2d04861d5826a821f0e742e8406180c20f9a084c659088d03d61238061931e0184226802107162b0443740f3834a071c2a140db899604b2042c103006101c631e8022809f01c409440278abe159a003c659000e) (q (ReplayFast.packedGroup 6 0x19ac00c87670002006a00cc001086a000c00380830cf61aa40db8125065d000e00186770006133c32c80270cfe03647b48019004a06ac07b838505fa0152012c02d00060064221802704b200947b480d9040221cc33f83990cb2018c0e7809f09b6072c12d80090682171428f82e700921d2c01b404989ae043408c402d803200b47b4402780060e640248659004e0064439876708863da406c80f700ca1e6c229825b035606547ae86190d0e1a0402c863d085606041d880378a3e140420d8ee906e63aaa016c0030092196407d81030f3608a47ae86770d0211f402d4027804a22ec52e8002804b0194001401980060654003400380060e644398049000200943b381ab038600640134025800603640f98f6910e604ec00080d903e63da402481490869000e0248659006e009406c81f30006014419b400380a6000c00380d903ce013c1cc8873000200b402b84ed189a30ec62881111885015e01b80d903e600940248105066d014e01b887308a60122012c04f009200dc0008003000e21cc7b4839901b203f407b81e703e6014c02b85c31ed203dc06c80250f35015e105805718e62d7c5278c5d18da1d941a4849680af082c02b806700de01c46358c630eca0d2410e40718e021dd43be8f25044e0d7c7908a5080df082c02b80670df60d24523892304e6318a033cb55142e01cc2cf85f713f5000e439800300920acc0278001073203640f3806680af2d3462a8a4500ae3162033c02d0922139c6138b45147630b402bc2d103a9006e00d84e715fa0c64468402d966200b45ed4003806e012432c815308a607f4001404f8ece00de0338037009e21cc000804900ae033430f406790e6019c01b402584b6009201bc001086a01bc0008435006e03640f98103009e000402b820b0c3201c434380ab0e3101c600080310d62147c2478dc51ee100de02b88730002044c0f3820300f600da02bc00100e210d4024887301f6040c02b805280e301c403dc16f009101de31e842a80cf019c024404f809e196402485e5012a000438c403780ee0b2c01684f512ea26144898037143e2602016ca2717a62f945f082d10b3e00b203bc93909ea2cc2039cb55169a1c045af404f809e01c60008434809f01bc000804f0869016e038837a809f036402d8049074e013c07d879b0012196410081f30cf6029c1d2802280df0af4024405b8002016c26f84b7063204da02dc001086a0124268843b0d520e9c268806f0746240a02ac1670f35012602d86770cb2012402a800707323da43b380d901fa03dc0f9805b099e1e6c0048f5d0d02079405383e680db3fa480b818480b70124000808080ab01543b380498092036402d8f6903e60804439813b00da0194471406d8cfe196407d823b034101260248f6700b5018e3468006809319640248f6900b60e640318f5d0d020b2400881e080c7297402dc00100b6229a024c049000e196433e80f100c63da40f280d9039e0c3c186800906ce02bc26440638092001c32c8f69020603ec03e867d016d01260ca804900c501ae2ae85d08093012434f851309963da40f081cf01c2129a031c001129101260ca800100922522030c30d03460552024c001114e0184024806d028101864398061073219642f3809480c301547b4810301f619ec32c805b04a211e40d0405b9ed203640f98001010a252202ac195000203aa025c4a30c26122a024c14109a20f7201bc97b0b3e25d2013cbd309ce307a000c8730001000e0458091034e0a04001810b031d000e001818880030e64000400d870a0b0a000c00d004e00042e98a93000e08b44a6402780920a3c0138f6901b200dc0f9800d027603640f9812f011a19640be802f0d5e150428883c5085d012601b802701b207cc7b4800d0cb201242ee889702750126013803701b207cc7b480490ece04ea024c037051e009c06c81e7001a0234007866d009205f401786af0486018a024c027006e03647b48f330402136a013c00d00960184024800d009619640138f6901ee03640cf80518bba0e6c1e58425048e1a0435b4027809200340258037051e003c02885dd0cb2053402a8013075601ac09083e70132009a02acaeb012610b47b48a3d0782041c06e80ba80a3196433d8352809300340258061001a012c01b866d0092085435780730cb219ec16d4049801a012c2ee8037051e012435787090ea20b7402a886f00a2112434d4055832e0bfa024c04b001a177401b828f001e19b432c84d9024206c4024814d00aa3da407b819f07360fec1f140498bba1a9c3ef805b00910156049895505521b24590404b809601547b480fb0dea0e740cf405580960154257813480ab0a3c01b804b0ece003c06c81e700ee06ec2a480f280971964147803701b2079c0f98201009601547b4807b095e00341ac81ab07821abc39e83cb06f20fe41f18683070901ee00781d303310156025803700aa003415a88e28097015406c81e7006e0a3c007800d00961abc03180738cda12bc069824d03d604e430a84570a7a0d242fa827309f201ea031c191033219bc3d387770ffa11fc5cd84f317ad012e0c8866d042a012c3fe82ea80ab003402a833b06b1009e1e5802680ab0a3c33d80d9040207cc01b865900aa3da407b804903ca029c0b34055806e036433d820101dd012633d8a1d1eb2160a01bc0d903e6) (ReplayFast.packedGroup 6 0xfe33e8465156a156c01f4051865a207201fc67d00d616f201ec3ff051500ee27283ee8073119c0c940159f8e05ac0ce803d00262c5401d81130c9a00fc0948cc901da19f433f828d1a7a350c00a8683085a10446a38cad083a00e46828177128a09cc498404187a60102025c737047a08b413380d105c900a6025802900a200740a14055864a0fd2028c3ad009703643368042809313cc16f404385be13cc0dc402981b2097200fc32508bd007632780f90251006633e81a0801b03dc32c81f7031e0adc0ad833c8007006400f8003001a19641e18290801b000c014801f003203640fb800d09b23da41be801d031d00d61958842803b196433d8476801b1d9c00c40038006196400f800d078600647b4837d031e08bc388400d8cf6000c00c87670052136400f80010cb23da407b80fd06fa015c006801d08de0bf406c8213143a002447886da8053000c00c86a900520d744d481d102ca0182014c0190052007c0ab8003032e0ac2014c029003e055c00181970032000401a80d9110e05b47ab80b0806b196404a867b000203640388171110e01442f3880b08de10c43cf807a8053007c00c8659012a000c33d87a30ece15342f1806900ea03640fd85730052140c33d8a1d0a9a010408a401f8006000400f835d0166263200fc0d9003219ec32c801f1ed203dc01a81f7031e0adc31e833c806b00d406c8f69003203f407b804300060004022830b06c205b4024819d00b5012633d80030086036400c8f6901fa01ec07b8001008a1e6c062830e806b03647b4801901fa03dc021801f000619ec00086a9036e0c140228a1c803f007c06386591ed2006408080030cf6010c0f280d900021e6407b879b061e03f403d849509420f8a00fc0191ed204041ac8043006a036400180190cf6000432c86a9012a179c0fb82ab003e03dc182815f1439007e33d81870862007c07380548087036400180191ed203dc0fd82090cf6000432c818d00ce056201ac0d90006006433d80010cb200d41ae89a9131a02b414281650b0e072415b831105ea00f41ed40358006006406c80490cf6000432c8f6901ee03f401a85d704ea010c0fb809105220adc03b4043808a001c34c830a806b036402181f700323da407e810101ee000c024807100fa00d2021c6590006006406c80491ed2040433d81e501fa03dc00080710da2084c022807b00860774185830f00960d843d582f70d5a128406483e900b7033c0c2404381b219ec26c805a806b19ec32c824909b200d4031402980a6066c0218028809301c433d80010cb21e8c10481fb0a9e01240af865101ee039418880e706c2295a038c67b0002196404a81530bb21754443807101fa011403d830f0f36125418040718862014a028c001110e04040cd843100a101be166899280931754060401980de1964001804900e201cc06c82071ed219ec040809f039e193c00c88ba810308bc32c808080e70124038806f1ed201cc000848281030f0c2e840738cf619642a68315013e083406c406f80061a34024807101b201bc0fb865907860a82038c00100e21e6406c406b80d618ea038cf690092000c33d865900de036402381f704120c3c08e81cf0c7601f42af82fd070a0582037cf690092000c33d80010cb20364187811d039e11940ac4049800606fc7b480030cf6000432c804901b2011c0378107013e073c070845500f608842b2406f808e1a9c33d80010cb203ec3cd80610f3207641b086710d2a3d1c2908a5b018e084a024cf69000619ec32c804900de03640238107013e104c0e780e10a9a0c3c03d800900e2179404a84d907d501c60d488a680df3da40248a3d0002057c7b48001000619ec32c806f01c203742b2406f943a000a024c6590cf63da40388695009201ba038cf6901f6000c00080d90f322872037c6590cf6000c7b4806f0d2a01c432785d1045e160a038c06f1ed2040c07d865900ad01be037807100020b847b4810301f619ec32c820f010201ec7b580728103040c33d847b00c501be7b480fb0cf619640378695010101be7b480fb0cf61964037865108ce020612080d880df000c0378f6880e33da408180fb0cb211e40388a59011101c67b4847900e219ec08180d900f7000432c82ac80e7026c33d807308b60a4c1fb40738cf60682038c0030cb219ec7b484790ca201be000812280b70fb401e805a80cf193c000865902be160a01ac0350019018e1f6805b800219647e380a9163d015e33d838c80ab3d1419340538f3e032a028c0cb00860dc2027c03d047d008618380850042012606c81f7054100de7c78542805b27942788908804f274427a8908800f221c21b4003800211cc225800180060f5c32c8003000e00041e181ab02610066127851305e5000632c80010cfe000c0038f6900320df432880f7020200342378873005a0004013802e805b000c32c814a804f196400080030cfe18f401082bb012a0364101814b15ba179c0bf842680333da400180010cfe196400c8423147a3cf4328855510e604ea00cc6590006001c7b4810301f60224010819e8003000c00c80011eba1a04352822b000d00060008019071e000a012c10303e900060008027004a170a013c007060a0062012c0190582000a00cc00300323d74352866b000d006e06e879a8033000400c85c30ece000438c80198006)))) (q (q (ReplayFast.packedGroup 6 0xeb400b81b8803b0064003891a80330034042400b845a1534557800b0b05005e35d801d1499005611683cf1072053a009c6ed0e89004601c83d9066227c2006c1950ca6001c008888d1ece3d743438681001a15342fe8013027900360038011111a3d9c7ae8681002a017c221803d002e0032008cf67088600340158a5d1eba1a1c0138f8904fe0044016802f002e023400c802100620c341a18fd100da1c7c03c80970f7626cc119813f06d60a72018c183023605ca00bc02f09da0ec4047807f044600c400b837506a21e044d982d103ce0752018c02f012a027c428888f0a9609cc1748349066900b6329854f0de62b9c328840301ce014a015c00714ba1cfc2768236804f3d7434385fd027a1a042a68653045a1afc387837f029d00360068a5d01260d1c41540218122237a00cc09b11b5005632986f30a9e0b8c009c35500b2160a006ca5d012602b2003c02d014e00cc32c80610ac2001c0068013002a0a442358ac707aa206410b86810d660ac200acf6906fa03f407b80d9000619640b886d1008a0c3c185811f2172047c04386ad093e0b1c0bd853e80270034003802d014e004c7b480d9040e07dc1e08021039e036a009c00d000e00b405380610ac2062c2de805d08ca00ac23884c50d0200dc06c8171008a1c6c061400d814e00cc03080510ac200343b380d91ed203dc07e80af03ee008c09380ea801b003401680a70066000c030805100263da400d80d9001200540e7830d004e031400c867f0146405c3fa80b501ae04cc220401980a200cc05580a7039e0c341a18f6901b2006c00480610032000c32c82db0bca03042d6804f11f6015c4624015814e004c06c8207000e3da400d822f006200b2009c0a700c215840c580a700c215847b480d90036040c022400d800e00b4053865900c2158433e85550b061944117801301b23da4057818f001a17640ad807100c619cc30882a504e20fc41584013800e19f405386590aaa160c117802d0d6a196433e85550ca208ec23481030212094a003c02d014e00cc001865900c2014401f876701b23da407e81e7000e00ec0fb8013017202ec112815f01320c2c7e980148077029c01980030cb20184028856100e601141858013015600ec33f8f790f6a402201dc2db003313cc063401393b2139c4e84007814e00fc06c81e71ed203f407b802d00c200ec01980030cb201442b0867d110a006403e80c1041e11ac1e08013052207641708007061e08fc34386ad006d00fe03080a7007e01aa039c20f010100fe01f8061014e00b401d8033000601442b080bd00e6036410781e7017502f6016803f0076131401584650b7a0184053856101b205c403d80450e361a0401b80c2807f00ec01680a700c200fc03540ab865222d201dc0bd014e018401d80aa8177030410580130da60312055c0a700c2158406c8047110e02aa040c06f05c202ea027c44f075e0462009c9f9010227ba003c2e1000e084c0af804e800f004c0ec8007047e14647e340c78652229205cc5a30171031619488f281730ca4476402d8066029c0308051005a1d9c05c8329149500b6019806100a200b419484de818327d419488f6804b03ec01240bd9ed2029a05dc61904163baa05cc9e509da2742053c03300c20a6a019c065006501360538f69007702940fb80d8806700ec054803301b207dc7b48047117601341ac40b38166272c27389d28167139427689c8807702a40198f6901b2011c0fb823b0ece18dc01d40a98152018401e40a98cee13b403084d501660c8405440b38166266205bcf5d0d023d9c06c8f690ca60df414886510b060e0c1e6816681670c8c41d40a98652218a040c08108fd00ce03085610066297422180a91ece02bc0c540a7815e029c089888701631e643cd40af81b23da407e80f7015701143cd40a980c200f42b0821105c22b3c05580af064602a2057c4ed107502ae05585ad059e3aca056c4f1099902ae1948321109900f601e8329064221a201ec8410646266a019c1e700c2158406c803d00660c8c19481e701b2018433b84d5015313b44cc40a7947a02960af801a807b00f441a81ed1099027e45884ed11b1024e19182ec80c3018403280930002027c276832309ce2a4204fc4ed1191026e1918aa4812701840328061000219dc26a8093012b0c8c02d4093843e22aa048c3231551023e4578323150502365008aa080c30144000806101171e8404140898d5e29f41fc850a80c302240008051046a13ac27486bb03720e9c030408980a20004042c76109ca08d2041c7e1116902063ba87771e4a1e5403b40578cca015a03fcbaf150e2f245128be7165e2f7c37582e904e61eec397858480ef17cc1df871e80770ffc01d403d83de2c4201dc03d007612f2028c07700fe0004196832b00a213ac41f407f80ee00043b3832d06560afa03bc32d064a19b403b86bb09d6219a00dc01b061d01de03b82df064a0cb4273886680ef0c9419680770cda0a6c03083a707f901de02a8325065a13944334075937e0c9452a40738d5e177c06c81f70cb205e42588a9b088a28541b3800480e319f42ec815b069d01ae06c81cf0f320c3a026c0f70099019e1e080a506f201fc1a2406394420544308840a80c30f94129864d0c9e11a423380ff082a284202dc9db14a9015e2f6843f058a1eea01ac32d0069) (q (ReplayFast.packedGroup 4 0x1a047b94015802a0064005801d03f60004052401d81b2002a00ccf690015005600a800a802f00d44f5832911cd0056000804d1ed203ec05880d8801700540058020801b00341414015801602a414d40118caa193c3258551076e008a006c15f106d002e005800d00ca00440ff82fb153a00a40dc84f3010500460068065000e2b22006c00b001a07fc008801500521efa00ac00b153a0032008c00b001a2a743ab400d800e00ac564400b802e00340058007148619b414d82fb00d2010a005c017001a001c521800b00221abc2ed870909960be43a84011802e19b414d80071486002c00a82a3001a2bbc00881b905f60122008c0170cda134c00780110bfe1e9479287ad0d8e01da005c0170cda001c521800d003206e400585db01120122005c0170cda134c007800d000e290c00e85ff0f4a3c943d686c705362bbc00580770545006600b80071486003400f86af00321dcc4c787ee803f005c0038a430bc2003400e866d05362bbc00583a905c60a8c0d28a0e803b19b414d82fb003d004600b8007148619b414d800d095e004400e801e802f005c006802180ca0a6a00ac0150095007626583b88033176c4d983a9048d005e00680650116005c17d800c802f001c55580650019002e32a800a801b006402a800d0032007427884ef00ea) (ReplayFast.packedGroup 3 0x4432580d9008e07ec0048015001a1af200ac2e1002900267e380091fa60c2a00ac0bf06da0dcc04e80b513220282008c00b001e000c06c8f690002011c0fd801105a9003e001800b0002001c7b380168007002c0008015001e110c001801f0d862af400d867f0d023e744f387b50811006e00a801f0016003c55e83c904aa3da2007c0190016000400f86c305c2005400d80d9001200843408099017e3d7400740218a9a196411783c9080606bc12a804107cd003e007806e803f002c00f8015000202bc00380b7002d007e003800b0002005c00c801f00ca0aa200fc0150016006c11780070002005c32c85d10d2a))) (q (ReplayFast.packedGroup 2 0x11c00781fb0d0619f43b983d30f161f142fe896300ce0a0c00284cb0025001e00480030016001c2a682d501b1001e001800b0cb200245638001000e005c00e8019004a011c00681f70522008c23a8413099e212a006c00b000200240018019003a011c03d804504ca0c3a004c00b0006003c7b486c30002) (q (ReplayFast.packedGroup 1 0x297400080650007001c00240018002000c189836e8003016c00080b300060c5c1b740078002000c55840058fb6000e0058659000600240038f6901b2) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39931 : (runProg 6 (evenMask 217) (s39931,get4 s39931 0) p39931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h87 h89 h94 h96 h100 h104 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4522 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,(R Z5200 u109 109),Z904,Z904⟩,⟨Z1897,Z5801,Z1897,Z1897⟩,⟨Z2850,(R Z6941 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z269,(R Z4806 u76 76),Z269,Z269⟩,⟨Z1056,Z5376,Z1056,Z1056⟩,⟨(R Z2185 u110 110),Z5972,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3195 126),Z7443,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z485,Z4911,Z485,Z485⟩,⟨Z1352,Z5490,Z1352,Z1352⟩,⟨Z2407,Z6232,Z2407,Z2407⟩,⟨Z3447,(R Z7796 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z689,Z5052,Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5728 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6508,Z2619,Z2619⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4735 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z5270,Z940,Z940⟩,⟨Z1937,(R Z5827 u109 109),Z1937,Z1937⟩,⟨Z2878,Z7144,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R Z4854 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,Z5398,Z1103,Z1103⟩,⟨Z2230,(R Z6024 u116 116),Z2230,Z2230⟩,⟨(R Z3259 u123 123),Z7478,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z540 u76 76),Z4950,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5537,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2449 u109 109),Z6304,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3527⟩,⟨⟨(R u71 Z736 71),Z5084,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z5746,Z1743,Z1743⟩,⟨Z2668,(R Z6612 u104 104),Z2668,Z2668⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4761 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z5294,Z976,Z976⟩,⟨(R u7 Z1996 7),Z5844,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z7243 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4872 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5425,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,Z6100,Z2258,Z2258⟩,⟨Z3325,Z7636,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z560 28),Z5006,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5562 u109 109),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6368,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3642⟩,⟨⟨Z780,Z5141,Z780,Z780⟩,⟨(R Z1787 u36 36),(R Z5767 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2752,Z6700,Z2752,Z2752⟩,Z3886⟩⟩,⟨⟨⟨Z162,(R Z4788 u76 76),Z162,Z162⟩,⟨Z1008,Z5326,Z1008,Z1008⟩,⟨(R u57 Z2093 57),Z5863,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),(R Z7288 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4889 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5465 u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2310,Z6174,Z2310,Z2310⟩,⟨Z3384,Z7722,Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z5031 u109 109),Z625,Z625⟩,⟨Z1598,Z5585,Z1598,Z1598⟩,⟨Z2560,(R Z6432 u104 104),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u65 Z853 65),Z5174,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),Z5784,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2815 126),(R Z6791 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4590 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨(R Z1918 u109 109),Z5815,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2856,Z6985,Z2856,Z2856⟩⟩,⟨⟨Z288,(R Z4810 u76 76),Z288,Z288⟩,⟨(R (R Z1072 u69 69) u87 87),Z5380,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R Z7459 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4919,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5495,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2418,Z6248,Z2418,Z2418⟩,⟨Z3471,(R Z7811 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5064,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z5732,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6524,Z2634,Z2634⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4743 u76 76) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z5276,Z945,Z945⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5831 u109 109),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2897,Z7187,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4860 u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨(R Z2239 u123 123),Z6040,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u126 Z3293 126),(R Z7484 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z545,(R Z4958 u109 109),Z545,Z545⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5543 u109 109),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2453 u109 109),Z6320,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3546⟩,⟨⟨(R u71 Z745 71),Z5091,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z5755,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2675,Z6644,Z2675,Z2675⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4765 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),Z5307,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z5848,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7261,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4876 u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z2271,Z6116,Z2271,Z2271⟩,⟨Z3351,(R Z7683 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z565 28),Z5010,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1557 32),Z5571,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z2512 57),(R Z6384 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R Z806 u76 76),(R Z5149 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,Z5771,Z1791,Z1791⟩,⟨Z2764,Z6731,Z2764,Z2764⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4792 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5336,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u121 Z2119 121),Z5867,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4894 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1242 57),Z5471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6188,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3390,Z7731,Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5035 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5710,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6448,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3752⟩,⟨⟨Z875,Z5180,Z875,Z875⟩,⟨(R (R u100 Z1868 100) u116 116),Z5788,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2825,Z6852,Z2825,Z2825⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z912,(R Z5227 u109 109),Z912,Z912⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5819 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2863,(R Z7007 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z293,(R Z4817 u76 76),Z293,Z293⟩,⟨Z1076,(R Z5390 u109 109),Z1076,Z1076⟩,⟨Z2216,Z6004,Z2216,Z2216⟩,⟨(R (R Z3232 u61 61) u64 64),Z7465,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4929 u109 109),Z514,Z514⟩,⟨(R (R Z1393 u89 89) u123 123),Z5500,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2432,Z6268,Z2432,Z2432⟩,⟨Z3498,(R Z7826 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z5070,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨Z2655,Z6576,Z2655,Z2655⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4748 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u87 87),Z5284,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1981 7),(R Z5835 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2908,Z7195,Z2908,Z2908⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4864 u76 76),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1127 u94 94),Z5413,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2243,Z6056,Z2243,Z2243⟩,⟨(R Z3315 u96 96),(R Z7510 u116 116),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z551,Z4968,Z551,Z551⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨Z2463,(R Z6332 u104 104),Z2463,Z2463⟩,Z3594⟩,⟨⟨(R u71 Z751 71),Z5098,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1754 100),Z5759,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2684,Z6660,Z2684,Z2684⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z5312,Z986,Z986⟩,⟨(R Z2024 u104 104),Z5852,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z7266,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4881 u76 76) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1197 32),(R Z5456 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2279 100),Z6136,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3357,Z7709,Z3357,Z3357⟩⟩,⟨⟨Z605,Z5015,Z605,Z605⟩,⟨Z1566,Z5577,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6396 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨Z811,Z5155,Z811,Z811⟩,⟨(R u100 Z1797 100),Z5776,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2771,Z6760,Z2771,Z2771⟩,Z4174⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4796 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,Z5368,Z1027,Z1027⟩,⟨(R u46 Z2141 46),Z5871,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z3118 u116 116) u123 123),(R Z7305 u116 116),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨Z456,(R Z4898 u76 76),Z456,Z456⟩,⟨(R u28 Z1302 28),Z5479,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6208,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,Z7781,Z3424,Z3424⟩⟩,⟨⟨Z653,Z5042,Z653,Z653⟩,⟨(R u32 Z1614 32),Z5714,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2596,Z6468,Z2596,Z2596⟩,Z3762⟩,⟨⟨Z885,Z5187,Z885,Z885⟩,⟨Z1876,(R Z5793 u109 109),Z1876,Z1876⟩,⟨Z2829,Z6906,Z2829,Z2829⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,(R Z5260 u109 109),Z916,Z916⟩,⟨(R u46 Z1926 46),(R Z5823 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2873 u87 87),(R Z7020 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4849 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1088,(R Z5394 u109 109),Z1088,Z1088⟩,⟨Z2222,Z6016,Z2222,Z2222⟩,⟨Z3246,Z7471,Z3246,Z3246⟩⟩,⟨⟨Z519,(R Z4944 u109 109),Z519,Z519⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5505,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2437,(R Z6288 u116 116),Z2437,Z2437⟩,⟨Z3519,(R (R Z7846 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),Z5078,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),Z5741,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6592,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4753 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5289 u109 109),Z970,Z970⟩,⟨(R u7 Z1990 7),Z5840,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7200 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4868 u76 76) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5421,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,Z6076,Z2249,Z2249⟩,⟨Z3320,(R Z7586 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z555,Z4977,Z555,Z555⟩,⟨(R (R Z1471 u30 30) u61 61),Z5558,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,Z6348,Z2487,Z2487⟩,Z3619⟩,⟨⟨Z771,Z5108,Z771,Z771⟩,⟨Z1758,(R Z5763 u109 109),Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6680 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),Z5320,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2054,Z5858,Z2054,Z2054⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7276 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4885 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,Z5460,Z1221,Z1221⟩,⟨(R Z2291 u76 76),(R Z6152 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3376,(R Z7716 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z618,Z5019,Z618,Z618⟩,⟨Z1579,Z5581,Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z6416,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5170 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5780,Z1817,Z1817⟩,⟨(R u126 Z2807 126),Z6784,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4802 u76 76),Z247,Z247⟩,⟨Z1046,Z5372,Z1046,Z1046⟩,⟨Z2166,Z5962,Z2166,Z2166⟩,⟨(R (R Z3123 u92 92) u116 116),Z7436,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z473,(R Z4902 u76 76),Z473,Z473⟩,⟨Z1341,(R Z5484 u109 109),Z1341,Z1341⟩,⟨Z2401,Z6220,Z2401,Z2401⟩,⟨Z3430,Z7791,Z3430,Z3430⟩⟩,⟨⟨Z663,Z5048,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5723,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),Z6484,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3778⟩,⟨⟨Z897,Z5192,Z897,Z897⟩,⟨Z1888,Z5797,Z1888,Z1888⟩,⟨Z2839,(R Z6915 u116 116),Z2839,Z2839⟩,(R Z4389 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z5201,Z905,Z905⟩,⟨Z1898,Z5806,Z1898,Z1898⟩,⟨Z2852,(R Z6944 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z270,(R Z4807 u76 76),Z270,Z270⟩,⟨Z1058,Z5377,Z1058,Z1058⟩,⟨Z2186,Z5974,Z2186,Z2186⟩,⟨(R u126 Z3197 126),Z7453,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,(R Z4913 u109 109),Z486,Z486⟩,⟨Z1358,Z5492,Z1358,Z1358⟩,⟨Z2412,Z6236,Z2412,Z2412⟩,⟨Z3449,(R Z7798 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5053,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5729 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,Z3803⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4736 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z941,Z5271,Z941,Z941⟩,⟨Z1957,(R Z5828 u109 109),Z1957,Z1957⟩,⟨Z2884,Z7177,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z317 7),(R Z4856 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5399,Z1105,Z1105⟩,⟨Z2233,Z6028,Z2233,Z2233⟩,⟨(R Z3260 u123 123),(R Z7480 u104 104),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z541 u76 76),Z4952,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5538,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2450 u109 109),Z6308,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3528⟩,⟨⟨(R u71 Z739 71),Z5085,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z5750,Z1744,Z1744⟩,⟨Z2670,Z6628,Z2670,Z2670⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4762 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z5296,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1997 7),Z5845,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7246 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4873 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5426,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z6104,Z2261,Z2261⟩,⟨Z3326,(R Z7641 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z561,Z5007,Z561,Z561⟩,⟨Z1553,(R Z5563 u109 109),Z1553,Z1553⟩,⟨(R (R Z2506 u104 104) u110 110),Z6372,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3644⟩,⟨⟨Z788,Z5142,Z788,Z788⟩,⟨(R Z1788 u36 36),Z5768,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2757,(R Z6704 u116 116),Z2757,Z2757⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4789 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5330,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),Z5864,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),(R Z7292 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4890 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u87 87),Z5466,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2321 u61 61),Z6176,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7724 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z628,(R Z5032 u109 109),Z628,Z628⟩,⟨(R (R Z1600 u87 87) u96 96),Z5586,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2570,Z6436,Z2570,Z2570⟩,Z3722⟩,⟨⟨(R u65 Z856 65),Z5175,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5785,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6807,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5218,Z909,Z909⟩,⟨(R (R Z1919 u69 69) u109 109),Z5816,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2857,(R Z6987 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z289,(R Z4811 u76 76),Z289,Z289⟩,⟨(R (R Z1073 u69 69) u87 87),Z5381,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7460,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4921,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5497,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2423,Z6252,Z2423,Z2423⟩,⟨Z3472,(R Z7818 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z5065 u109 109),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,(R Z6528 u116 116),Z2635,Z2635⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4744 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z947,(R Z5277 u109 109),Z947,Z947⟩,⟨(R Z1975 u110 110),(R Z5832 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7189,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4861 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5406,Z1121,Z1121⟩,⟨(R Z2240 u123 123),Z6044,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u126 Z3301 126),Z7487,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z547,Z4959,Z547,Z547⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5544,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2454,Z6324,Z2454,Z2454⟩,Z3550⟩,⟨⟨(R u71 Z746 71),Z5092,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1751 100),Z5756,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2677,(R Z6648 u116 116),Z2677,Z2677⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4766 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5308,Z982,Z982⟩,⟨(R u71 Z2021 71),Z5849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z7262,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4877 u76 76) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1187 32),Z5430,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u100 Z2273 100),Z6120,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3352,Z7686,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z566 28),Z5011,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1558 32),Z5573,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 Z2518 57),Z6386,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5150,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1793 100),Z5772,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2766,Z6733,Z2766,Z2766⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4793 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5363,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2123 121),Z5868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),Z7301,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4895 u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5472,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6192,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3412,(R Z7732 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5036,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1605 u87 87),Z5711,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6452,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3754⟩,⟨⟨Z877,Z5181,Z877,Z877⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5790 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2826,(R Z6854 u116 116),Z2826,Z2826⟩,(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4630 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z5229,Z913,Z913⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5820 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2865,Z7008,Z2865,Z2865⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4818 u76 76) u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1077,(R Z5391 u109 109),Z1077,Z1077⟩,⟨Z2217,Z6008,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7466 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4935,Z515,Z515⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5502,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2433,Z6272,Z2433,Z2433⟩,⟨Z3501,(R Z7830 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z5071,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u87 87),(R Z5285 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1984 7),(R Z5836 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2913,(R Z7197 u104 104),Z2913,Z2913⟩⟩,⟨⟨Z334,(R Z4865 u76 76),Z334,Z334⟩,⟨(R Z1128 u94 94),Z5414,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2245,Z6060,Z2245,Z2245⟩,⟨Z3317,(R Z7520 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u28 Z552 28),(R Z4971 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1461,Z5550,Z1461,Z1461⟩,⟨(R u46 Z2469 46),Z6336,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3596⟩,⟨⟨Z754,Z5100,Z754,Z754⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨Z2719,Z6664,Z2719,Z2719⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4775 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),Z5316,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z5854,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4882 u76 76) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1200 32),Z5457,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2280,Z6140,Z2280,Z2280⟩,⟨Z3372,Z7712,Z3372,Z3372⟩⟩,⟨⟨Z606,Z5016,Z606,Z606⟩,⟨Z1568,Z5578,Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),(R Z5165 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),Z5777,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2800 126),Z6761,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4797 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5369,Z1032,Z1032⟩,⟨(R u46 Z2147 46),Z5872,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z7306,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z459,(R Z4899 u76 76),Z459,Z459⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5480,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6212,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3425,(R Z7785 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z654,Z5044,Z654,Z654⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5715,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2605,Z6472,Z2605,Z2605⟩,Z3763⟩,⟨⟨Z892,Z5189,Z892,Z892⟩,⟨Z1877,(R Z5794 u109 109),Z1877,Z1877⟩,⟨Z2830,Z6909,Z2830,Z2830⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5266,Z917,Z917⟩,⟨Z1928,(R Z5824 u109 109),Z1928,Z1928⟩,⟨(R Z2875 u87 87),Z7024,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4851 u76 76) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5395 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z3247,Z7473,Z3247,Z3247⟩⟩,⟨⟨Z531,Z4945,Z531,Z531⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5507,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2444,Z6292,Z2444,Z2444⟩,⟨Z3521,(R Z7849 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),Z5081,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),Z5743,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6596 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4758 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z973,(R Z5290 u109 109),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u104 104),Z7201,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4869 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5422,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,Z6080,Z2252,Z2252⟩,⟨Z3321,Z7602,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z556 28),Z5002,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,(R Z5559 u109 109),Z1487,Z1487⟩,⟨Z2499,Z6352,Z2499,Z2499⟩,Z3620⟩,⟨⟨(R u32 Z774 32),Z5111,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1763,(R Z5764 u109 109),Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6684 u104 104) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4783 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,Z5323,Z997,Z997⟩,⟨(R Z2055 u36 36),Z5859,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3019 57),(R Z7278 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4886 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5462,Z1224,Z1224⟩,⟨(R u46 Z2297 46),Z6160,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,Z7717,Z3378,Z3378⟩⟩,⟨⟨Z620,Z5020,Z620,Z620⟩,⟨Z1591,Z5582,Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z6420,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3694⟩,⟨⟨(R u65 Z843 65),(R Z5171 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1846 100),Z5781,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2809 126),Z6786,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4286⟩⟩,⟨⟨⟨Z259,(R Z4803 u76 76),Z259,Z259⟩,⟨Z1047,Z5373,Z1047,Z1047⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7437,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z476,(R Z4903 u76 76),Z476,Z476⟩,⟨(R u28 Z1346 28),(R Z5485 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,Z6222,Z2402,Z2402⟩,⟨Z3441,(R Z7792 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z679,Z5049,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z5725 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6488 u116 116),Z2611,Z2611⟩,Z3780⟩,⟨⟨Z899,Z5193,Z899,Z899⟩,⟨Z1893,Z5798,Z1893,Z1893⟩,⟨Z2840,Z6925,Z2840,Z2840⟩,Z4393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z906,Z5204,Z906,Z906⟩,⟨Z1900,Z5809,Z1900,Z1900⟩,⟨Z2853,(R Z6957 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z271,(R Z4808 u76 76),Z271,Z271⟩,⟨Z1067,Z5378,Z1067,Z1067⟩,⟨(R Z2187 u110 110),Z5976,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3200 126),(R Z7456 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4914,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1359,Z5493,Z1359,Z1359⟩,⟨Z2413,Z6240,Z2413,Z2413⟩,⟨Z3469,(R Z7801 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5054,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5730 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6516 u104 104),Z2623,Z2623⟩,Z3805⟩⟩,⟨⟨⟨Z35,(R Z4740 u76 76),Z35,Z35⟩,⟨Z942,Z5274,Z942,Z942⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5829 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2885,(R Z7183 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),(R Z4857 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨(R Z2236 u123 123),Z6032,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u126 Z3291 126),(R (R Z7481 u104 104) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4955,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5541,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2451 u109 109),Z6316,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3534⟩,⟨⟨(R u71 Z740 71),Z5086,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z5753 u109 109),Z1746,Z1746⟩,⟨Z2671,Z6632,Z2671,Z2671⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4763 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),Z5301,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z7247,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4874 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5427,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z6108,Z2269,Z2269⟩,⟨Z3328,Z7659,Z3328,Z3328⟩⟩,⟨⟨(R u28 Z563 28),Z5008,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 Z1554 32),(R Z5564 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,Z6376,Z2507,Z2507⟩,Z3645⟩,⟨⟨Z799,Z5145,Z799,Z799⟩,⟨(R Z1789 u36 36),Z5769,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2758,Z6708,Z2758,Z2758⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4790 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1019 u116 116),(R Z5332 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u121 Z2112 121),Z5865,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),Z7296,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4891 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5467,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6180,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3386,(R Z7728 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z5033 u109 109),Z631,Z631⟩,⟨(R (R Z1601 u87 87) u96 96),Z5708,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2576,Z6440,Z2576,Z2576⟩,Z3739⟩,⟨⟨(R Z859 u89 89),Z5176,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5786,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2818 126),(R Z6816 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,Z5221,Z910,Z910⟩,⟨(R Z1920 u69 69),(R Z5817 u109 109),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2859,(R Z6990 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z291,(R Z4812 u76 76),Z291,Z291⟩,⟨(R Z1074 u69 69),(R Z5382 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2207,Z5996,Z2207,Z2207⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4926,Z493,Z493⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5498,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2425,Z6260,Z2425,Z2425⟩,⟨Z3473,Z7822,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z707 7),Z5066,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6532,Z2651,Z2651⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4745 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z5278,Z952,Z952⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5833 u109 109),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7191,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4862 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),Z5409,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2241 u123 123),Z6048,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 Z3302 126),(R Z7488 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z548,Z4964,Z548,Z548⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5545,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u46 Z2456 46),Z6328,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3551⟩,⟨⟨(R u71 Z748 71),Z5095,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1752 100),Z5757,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2679,Z6652,Z2679,Z2679⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4768 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z5309,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),Z5850,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z7263 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4879 u76 76) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1193 32),Z5454,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2274,Z6124,Z2274,Z2274⟩,⟨Z3353,Z7705,Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z5013 u109 109),Z599,Z599⟩,⟨(R u32 Z1560 32),Z5575,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2535 121),Z6390,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5152,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1794 100),Z5773,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2767,Z6749,Z2767,Z2767⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4794 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,(R Z5365 u109 109),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z5869,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7302 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z452,(R Z4896 u76 76),Z452,Z452⟩,⟨(R u57 Z1254 57),(R Z5473 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6200,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3413,Z7775,Z3413,Z3413⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5038,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5712,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6460,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3756⟩,⟨⟨Z879,Z5184,Z879,Z879⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5791 u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2827,Z6855,Z2827,Z2827⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4642 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z5231,Z914,Z914⟩,⟨Z1924,(R Z5821 u109 109),Z1924,Z1924⟩,⟨Z2868,Z7016,Z2868,Z2868⟩⟩,⟨⟨(R Z295 u69 69),(R Z4824 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,(R Z5392 u109 109),Z1079,Z1079⟩,⟨Z2219,(R Z6010 u104 104),Z2219,Z2219⟩,⟨(R (R Z3234 u61 61) u64 64),Z7468,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z517,Z4937,Z517,Z517⟩,⟨(R u28 Z1398 28),Z5503,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2434,(R Z6276 u104 104),Z2434,Z2434⟩,⟨Z3503,(R Z7832 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z5072,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5738,Z1729,Z1729⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6584 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4751 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u87 87),(R Z5286 u109 109),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1986 7),(R Z5837 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7198,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4866 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5417,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z553,Z4972,Z553,Z553⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5551 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2472,Z6340,Z2472,Z2472⟩,Z3610⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨Z1756,(R Z5761 u109 109),Z1756,Z1756⟩,⟨Z2735,(R Z6668 u116 116),Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4776 u76 76) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),Z5317,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2052 u36 36),Z5855,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7270 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R Z4883 u76 76),Z387,Z387⟩,⟨Z1205,Z5458,Z1205,Z1205⟩,⟨(R u100 Z2282 100),Z6144,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3373,(R Z7713 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z609,Z5017,Z609,Z609⟩,⟨Z1569,Z5579,Z1569,Z1569⟩,⟨(R u121 Z2544 121),Z6404,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R u1 Z817 1),(R Z5166 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5778,Z1805,Z1805⟩,⟨(R u126 Z2803 126),(R Z6762 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4270⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4798 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,Z5370,Z1038,Z1038⟩,⟨(R Z2160 u58 58),Z5956,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3120 u92 92) u123 123),(R Z7348 u104 104),(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨Z461,(R Z4900 u76 76),Z461,Z461⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5481 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6214 u104 104),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3427,(R (R Z7789 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z656 46),Z5045,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5716,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2607 u116 116),(R Z6476 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3775⟩,⟨⟨Z894,Z5190,Z894,Z894⟩,⟨Z1879,(R Z5795 u109 109),Z1879,Z1879⟩,⟨Z2836,Z6911,Z2836,Z2836⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4733 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z5268,Z919,Z919⟩,⟨Z1931,(R Z5825 u109 109),Z1931,Z1931⟩,⟨(R Z2876 u87 87),(R Z7032 u116 116),(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4852 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5396 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2226,Z6020,Z2226,Z2226⟩,⟨Z3257,(R Z7474 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z535,Z4946,Z535,Z535⟩,⟨(R u28 Z1403 28),Z5508,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2446,Z6296,Z2446,Z2446⟩,⟨Z3522,(R Z7851 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z5082,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),Z5744,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2665 u123 123),Z6600,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4759 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z974,(R Z5291 u109 109),Z974,Z974⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7240,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4870 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5423 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,(R Z6084 u104 104),Z2254,Z2254⟩,⟨Z3322,(R Z7624 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z557,(R Z5004 u109 109),Z557,Z557⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5560 u109 109),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6356,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3632⟩,⟨⟨Z776,Z5138,Z776,Z776⟩,⟨Z1765,(R Z5765 u109 109),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6688 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R Z4784 u76 76),Z141,Z141⟩,⟨Z999,Z5324,Z999,Z999⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R (R Z7285 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4887 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,Z5463,Z1227,Z1227⟩,⟨(R u46 Z2299 46),Z6168,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3380,(R Z7718 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z5029 u109 109),Z621,Z621⟩,⟨Z1592,Z5583,Z1592,Z1592⟩,⟨(R u121 Z2551 121),Z6424,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩,⟨⟨(R u65 Z847 65),Z5172,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),Z5782,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2812 126),Z6789,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4294⟩⟩,⟨⟨⟨Z267,(R Z4804 u76 76),Z267,Z267⟩,⟨Z1049,(R Z5374 u109 109),Z1049,Z1049⟩,⟨Z2177,Z5968,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7438,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z483,Z4906,Z483,Z483⟩,⟨(R u28 Z1347 28),(R Z5486 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2403,Z6224,Z2403,Z2403⟩,⟨Z3443,Z7793,Z3443,Z3443⟩⟩,⟨⟨Z680,Z5050,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5726 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),Z6492,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩,⟨⟨Z901,Z5198,Z901,Z901⟩,⟨Z1894,Z5799,Z1894,Z1894⟩,⟨Z2842,Z6935,Z2842,Z2842⟩,Z4405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4582,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,Z5207,Z907,Z907⟩,⟨Z1903,Z5810,Z1903,Z1903⟩,⟨Z2854,(R Z6980 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z287,(R Z4809 u76 76),Z287,Z287⟩,⟨(R (R Z1070 u69 69) u87 87),Z5379,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2188 u110 110),Z5980,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3201 126),Z7457,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4915,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2415,Z6244,Z2415,Z2415⟩,⟨Z3470,Z7807,Z3470,Z3470⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5055,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5731 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6520,Z2632,Z2632⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4741 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5830 u109 109),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2888,(R Z7186 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),(R Z4859 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1109,Z5401,Z1109,Z1109⟩,⟨(R Z2238 u123 123),Z6036,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u126 Z3292 126),(R Z7482 u104 104),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4956,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1410 28),Z5542,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2452,Z6318,Z2452,Z2452⟩,Z3545⟩,⟨⟨(R u71 Z742 71),Z5088,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),Z5754,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2673,(R Z6636 u104 104),Z2673,Z2673⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4764 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5305,Z980,Z980⟩,⟨(R u71 Z2018 71),Z5847,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7260 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4875 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5428,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2270 100),Z6112,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3335,Z7672,Z3335,Z3335⟩⟩,⟨⟨Z564,Z5009,Z564,Z564⟩,⟨(R u32 Z1555 32),(R Z5565 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2509 57),Z6380,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5148,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1790 u36 36),Z5770,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2761,(R Z6712 u116 116),Z2761,Z2761⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4791 u76 76) u109 109),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5333,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u121 Z2117 121),Z5866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z7299,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4892 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5469,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6184,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3388,(R Z7730 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5034 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5709 u109 109),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6444 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3750⟩,⟨⟨Z864,Z5178,Z864,Z864⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5787,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2821,(R Z6837 u116 116),Z2821,Z2821⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,Z5224,Z911,Z911⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5818 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2862,Z7003,Z2862,Z2862⟩⟩,⟨⟨Z292,(R Z4816 u76 76),Z292,Z292⟩,⟨(R (R Z1075 u69 69) u87 87),Z5389,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨Z3231,(R Z7463 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z503,Z4927,Z503,Z503⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5499,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2427,Z6264,Z2427,Z2427⟩,⟨Z3488,(R Z7824 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z710 7),Z5069,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6572,Z2652,Z2652⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4746 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,Z5283,Z958,Z958⟩,⟨Z1977,(R Z5834 u109 109),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z7193,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4863 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),Z5411,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨(R u126 Z3304 126),Z7508,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4965,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1414 28),Z5548,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2459,(R Z6330 u104 104),Z2459,Z2459⟩,Z3591⟩,⟨⟨(R u71 Z749 71),Z5096,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1753 100),Z5758,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2681,(R Z6656 u104 104),Z2681,Z2681⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),Z5310,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2023 71),Z5851,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7264,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4880 u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,Z5455,Z1195,Z1195⟩,⟨(R u100 Z2276 100),Z6128,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3355,(R Z7707 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z602,Z5014,Z602,Z602⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z6392,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5154,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1796 100),Z5774,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2770,Z6755,Z2770,Z2770⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4795 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1025,Z5366,Z1025,Z1025⟩,⟨(R Z2131 u109 109),Z5870,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7304,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z453,(R Z4897 u76 76),Z453,Z453⟩,⟨Z1288,Z5474,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6204,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3422,(R Z7780 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z652,Z5040,Z652,Z652⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5713,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2593,Z6464,Z2593,Z2593⟩,Z3758⟩,⟨⟨Z882,Z5185,Z882,Z882⟩,⟨Z1871,(R Z5792 u109 109),Z1871,Z1871⟩,⟨Z2828,(R Z6879 u116 116),Z2828,Z2828⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4646 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5233,Z915,Z915⟩,⟨Z1925,(R Z5822 u109 109),Z1925,Z1925⟩,⟨Z2872,(R Z7017 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R Z296 u69 69),(R Z4825 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1082,(R Z5393 u109 109),Z1082,Z1082⟩,⟨Z2220,(R Z6012 u104 104),Z2220,Z2220⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7469 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4942,Z518,Z518⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5504,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3505,Z7841,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z5077,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),Z5740,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6588,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4752 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),(R Z5288 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2926 u116 116),Z7199,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4867 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5420,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6072,Z2248,Z2248⟩,⟨Z3319,Z7563,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z554 28),Z4975,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5552,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z6344 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3613⟩,⟨⟨(R u32 Z770 32),(R Z5107 u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1757,(R Z5762 u109 109),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),Z6672,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R Z5319 u109 109),Z989,Z989⟩,⟨(R Z2053 u36 36),Z5856,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7273 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4884 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1220,Z5459,Z1220,Z1220⟩,⟨(R u100 Z2285 100),Z6148,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3375,Z7715,Z3375,Z3375⟩⟩,⟨⟨Z615,Z5018,Z615,Z615⟩,⟨Z1571,Z5580,Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R Z5169 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5779,Z1808,Z1808⟩,⟨(R u126 Z2806 126),Z6780,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5371,Z1044,Z1044⟩,⟨Z2164,Z5960,Z2164,Z2164⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7369,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z472,(R Z4901 u76 76),Z472,Z472⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5483 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6216 u104 104),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3428,(R Z7790 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z657,Z5046,Z657,Z657⟩,⟨Z1659,(R Z5717 u109 109),Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6480,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3776⟩,⟨⟨Z895,Z5191,Z895,Z895⟩,⟨Z1885,Z5796,Z1885,Z1885⟩,⟨Z2837,(R Z6912 u104 104),Z2837,Z2837⟩,Z4377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4734 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5269 u109 109),Z938,Z938⟩,⟨(R u46 Z1935 46),(R Z5826 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2877 u87 87),Z7038,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4853 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5397,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2228,(R Z6022 u116 116),Z2228,Z2228⟩,⟨(R Z3258 u123 123),(R Z7477 u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z538,Z4947,Z538,Z538⟩,⟨(R u28 Z1404 28),(R Z5534 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2448 u109 109),Z6300,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3525,(R Z7852 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),Z5083,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),Z5745,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,Z6604,Z2667,Z2667⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4760 u76 76) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z975 28),Z5292,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z5843,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7241,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4871 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5424,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,Z6092,Z2255,Z2255⟩,⟨Z3323,(R Z7628 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u28 Z558 28),Z5005,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5561 u109 109),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6360,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3635⟩,⟨⟨(R u32 Z777 32),(R Z5140 u109 109),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1779,(R Z5766 u109 109),Z1779,Z1779⟩,⟨Z2749,Z6692,Z2749,Z2749⟩,Z3885⟩⟩,⟨⟨⟨Z158,(R Z4785 u76 76),Z158,Z158⟩,⟨Z1002,Z5325,Z1002,Z1002⟩,⟨(R u57 Z2086 57),Z5862,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z7286 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4888 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5464,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u46 Z2304 46),Z6172,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3382,(R Z7721 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z5030 u109 109),Z623,Z623⟩,⟨Z1595,Z5584,Z1595,Z1595⟩,⟨Z2556,Z6428,Z2556,Z2556⟩,Z3707⟩,⟨⟨(R u65 Z849 65),Z5173,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z5783,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2813 126),Z6790,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4298⟩⟩,⟨⟨⟨Z268,(R (R Z4805 u76 76) u109 109),Z268,Z268⟩,⟨Z1054,Z5375,Z1054,Z1054⟩,⟨(R Z2183 u110 110),Z5970,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7439 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z484,Z4910,Z484,Z484⟩,⟨(R u28 Z1349 28),(R Z5487 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2404,(R Z6228 u116 116),Z2404,Z2404⟩,⟨Z3445,Z7795,Z3445,Z3445⟩⟩,⟨⟨Z683,Z5051,Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5727 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩,Z3784⟩,⟨⟨Z903,Z5199,Z903,Z903⟩,⟨Z1895,Z5800,Z1895,Z1895⟩,⟨Z2849,Z6939,Z2849,Z2849⟩,Z4407⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39931 ok39931)
