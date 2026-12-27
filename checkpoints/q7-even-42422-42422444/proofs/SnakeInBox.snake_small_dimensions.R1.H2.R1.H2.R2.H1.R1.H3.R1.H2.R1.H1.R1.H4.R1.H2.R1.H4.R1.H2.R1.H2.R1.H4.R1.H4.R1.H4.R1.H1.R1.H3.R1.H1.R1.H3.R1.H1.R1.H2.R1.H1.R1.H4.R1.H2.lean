import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064118) (lf 972886378143219782) (lf 57349)) (node (lf 2617548809) (lf 1026919678603984948) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 136347898544240) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662138928) (lf 7305766411889671651336) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 614411) (lf 981902372551442443) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 126450951569462) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1130512368456482842) (lf 14966972615) (lf 14966972615)) (node (lf 1040449) (lf 972854492306014220) (lf 1040449) (lf 1040449))) (node (node (lf 12147990675) (lf 8043618171436002656284) (lf 12147990675) (lf 12147990675)) (node (lf 93696104703966975552176150) (lf 1026926275271098432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901717) (lf 138000521297968) (lf 8120901717) (lf 8120901717)) (node (lf 3375413) (lf 828747000811290650) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 954857686116761644) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 981901275455766612) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 675614717875765256) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424615) (lf 7231952430489609371686) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 981886982408585274) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 981886979388424246) (lf 7046832137) (lf 7046832137)) (node (lf 972888033719779464) (lf 1130511267736879112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 7969903241739952013320) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 1035953267949748324) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8486367067296275890234) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 138002265882656) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 963857191810515078) (lf 963856090620674076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705081) (lf 954873079682203720) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224275482) (lf 1130512371275055172) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522875) (lf 972878680487821344) (lf 3522875) (lf 3522875))) (node (node (lf 4362346525) (lf 1035922479409578028) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 981902374027870294) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 891787497707929608) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539315) (lf 1071947978162110502) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074084997) (lf 105562445316160) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649251) (lf 1116998268757737526) (lf 102816082649251) (lf 102816082649251)) (node (lf 981896882577490058) (lf 1130511268005314572) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147447) (lf 7305604284502109274124) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 7517061131) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 9150548933142830039098) (lf 105564995960976) (lf 105564995960976)) (node (lf 186922681647172) (lf 134701181108260) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 7969786155846221561878) (lf 3490073) (lf 3490073))) (node (node (lf 32437673631771) (lf 7084360466799689891884) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 1035937872975020104) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070927) (lf 138002266128458) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 7969741127546529169444) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 98963563135028) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 117656200806486) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 6494001586253917896712) (lf 66527500738633) (lf 66527500738633)) (node (lf 136348502523915) (lf 1071953475720249392) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1630343) (lf 954875280248963148) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1026938369496236086) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1130507970141470742) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708437688) (lf 8781397853597086302220) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 6862963500321660567580) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869924) (lf 1116994970223247418) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 1130504672948715562) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309863) (lf 891795196571336726) (lf 3309863) (lf 3309863))) (node (node (lf 120409073868947) (lf 8043618180232095678508) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 9150566957436944203852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 7231979450987862016036) (lf 3359067) (lf 3359067))) (node (node (lf 1026919682631049378) (lf 918833288486420532) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 9150621013826612281444) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 8781415865796572561416) (lf 1957999) (lf 1957999)) (node (lf 94565113888779) (lf 1071957873766760504) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 548883) (lf 119856096297014) (lf 1071967769371410506) (lf 548883)) (node (lf 7046832167) (lf 1035926877858742324) (lf 7046832167) (lf 7046832167)) (node (lf 12101532535098123534344) (lf 1130488177992351752) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 811091) (lf 8781505937789120135176) (lf 811091) (lf 811091))) (node (node (lf 1663115) (lf 1035945571368353878) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 7517061174) (lf 4228243499) (lf 4228243499)) (node (lf 1695945) (lf 137999044902938) (lf 1695945) (lf 1695945)) (node (lf 3187075) (lf 7969687076654419230742) (lf 3187075) (lf 3187075))) (node (node (lf 14295474309) (lf 837755301054070812) (lf 14295474309) (lf 14295474309)) (node (lf 3825655861) (lf 1035933474928508992) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043093) (lf 1130525564609478712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506485) (lf 828752495148040224) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 8043744281021662281772) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1035944469642133588) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 6493947543058389352456) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 8191183122324250886182) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597587) (lf 102263641948218) (lf 1597587) (lf 1597587)) (node (lf 10920940896786848202760) (lf 102262098051126) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 58829979623499) (lf 1130525561388253192) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 8781623031379431981064) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 1117018061242564708) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 864793391492759610) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 16845176864) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 7010501420816051503126) (lf 3260685) (lf 3260685))) (node (node (lf 3825475607) (lf 1026906485403975708) (lf 3825475607) (lf 3825475607)) (node (lf 136352328261812) (lf 963880278936961096) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245001371) (lf 1130525565414785092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178821) (lf 972881979022753824) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 94565517049900) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 1026938369899003990) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 1071931485487104008) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 7305739408983605051434) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 918844284206678088) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 109959619084342) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 182524098199620) (lf 137998105378828) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986798647) (lf 6125057699778824273932) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 8456585227) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 9150566947541339553850) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 1130500274633703462) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244315) (lf 7305739397988488773654) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 810742499382820908) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 1117002666804592712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245099727) (lf 1130534362850115672) (lf 122610245099727) (lf 122610245099727)) (node (lf 3539277) (lf 7969759141945038684196) (lf 3539277) (lf 3539277))) (node (node (lf 3557138469) (lf 7379562419573154644020) (lf 3557138469) (lf 3557138469)) (node (lf 8412670170696942895236) (lf 1035947768177016922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121098345) (lf 7305658325498614562824) (lf 8121098345) (lf 8121098345)) (node (lf 85765531074571) (lf 855785091249979448) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 139273) (lf 1026932871938015243) (lf 139273) (lf 139273)) (node (lf 130303739125901) (lf 1117010363385823286) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 1130525562327777302) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 7969786150348663422988) (lf 2056379) (lf 2056379))) (node (node (lf 1187981) (lf 9150359765465805717532) (lf 1187981) (lf 1187981)) (node (lf 12416622771) (lf 900825486107148352) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571222) (lf 1130514568553513002) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162411) (lf 1071939182069088278) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 7379562415175108132908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935485086) (lf 9150621000632472748108) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 675614713043927048) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490139) (lf 1071946878650482724) (lf 3490139) (lf 3490139))) (node (node (lf 1026919682631049348) (lf 9150539922645040398388) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486430125394151096454) (lf 125352782151780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 7969786148149640167432) (lf 69826438324327) (lf 69826438324327)) (node (lf 98965106638900) (lf 909831585313407038) (lf 98965106638900) (lf 98965106638900))))) (node (node (node (node (lf 1138821) (lf 9060565046) (lf 1138821) (lf 1138821)) (node (lf 3825606693) (lf 1116991671688364084) (lf 3825606693) (lf 3825606693)) (node (lf 110514274869385) (lf 1130493675550572552) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023669) (lf 8191237149027105013768) (lf 2023669) (lf 2023669))) (node (node (lf 42333143932933) (lf 117656804900950) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 8456634422) (lf 7449600047) (lf 7449600047)) (node (lf 1646737) (lf 137999849668640) (lf 1646737) (lf 1646737)) (node (lf 3252619) (lf 747680004065984534) (lf 3252619) (lf 3252619))) (node (node (lf 116558702723204) (lf 9150449837458353291292) (lf 116558702723204) (lf 116558702723204)) (node (lf 8120639543) (lf 1116998268758130752) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 1130511271360757822) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 792724797103849504) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 9150548925446248644652) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 116555749605460) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 7969687068957837836296) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 7453340380972290916390) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 102263642112058) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 918839882200645686) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 1130485979237498892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 6051207673089068548108) (lf 2040053) (lf 2040053))) (node (node (lf 385041) (lf 126453166194790) (lf 385041) (lf 385041)) (node (lf 7583834161) (lf 918836585679126586) (lf 7583834161) (lf 7583834161)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 6494001593950499291158) (lf 3211535) (lf 3211535))) (node (node (lf 5973155863) (lf 1035913684658733084) (lf 5973155863) (lf 5973155863)) (node (lf 136352328261812) (lf 981894677446475848) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126020317460381850) (lf 1130522267014070342) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227975) (lf 108858631045152) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 94566456623148) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 1035945569153761366) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 6789140484234552836104) (lf 62129454243913) (lf 62129454243913)) (node (lf 3187075) (lf 891806191687614506) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 1026930675263766600) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1117004865827602486) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 137998775877654) (lf 13758980293) (lf 13758980293)) (node (lf 16577781975) (lf 7969732107153134878732) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 136348770959472) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 1026922978078392378) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3473693) (lf 8781478923887937257494) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897477251082) (lf 963864884029079596) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 1117002667207360584) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 5534653800828964536328) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 7010555471708161441828) (lf 3473749) (lf 3473749))) (node (node (lf 99517413499043) (lf 864790092018352180) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 119854284488794) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 8781397851398063046664) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 981870486713761803) (lf 7969885253729721565240) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 900799099506311300) (lf 112158642372619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 119854284357686) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 137999044313114) (lf 7449862223) (lf 7449862223)) (node (lf 8523800671) (lf 7305739392490930634764) (lf 8523800671) (lf 8523800671))) (node (node (lf 1204243) (lf 837755296490635292) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 918839885556187200) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 7010501423015074758682) (lf 3309867) (lf 3309867))) (node (node (lf 156132798865434) (lf 9150449846254446313516) (lf 156132798865434) (lf 156132798865434)) (node (lf 4362592305) (lf 8486466160781729382484) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 6493929528659879837704) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 8191120071929467584550) (lf 3375461) (lf 3375461))) (node (node (lf 88859811120685952352403462) (lf 8486466143189543338036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 126451354255462) (lf 1646665) (lf 1646665)) (node (lf 16040902862) (lf 7231952413996934955016) (lf 16040902862) (lf 16040902862)) (node (lf 1035926879402246196) (lf 7969885260326791331908) (lf 1035926879402246196) (lf 1035926879402246196))))) (node (node (node (node (lf 1138823) (lf 136348770959414) (lf 1138823) (lf 1138823)) (node (lf 7046897701) (lf 900822184887795766) (lf 7046897701) (lf 7046897701)) (node (lf 14564270277) (lf 1130500272620437512) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 1117012563684425818) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 7822284280641524072506) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 138001057775648) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 972859988789952534) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 918844282663174216) (lf 466997) (lf 466997)) (node (lf 1117012018962530504) (lf 1130525565012131902) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3391803) (lf 96764002959392) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 981879285223211052) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 116556689178708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 792708304429383688) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359091) (lf 7453376409769309945894) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630618117) (lf 105562176831552) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1026926274868150326) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 1130494775330652172) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 675616916899020812) (lf 2023543) (lf 2023543))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 9150539925943575281722) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369477) (lf 1130511269615927332) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326223) (lf 7969741119849947774998) (lf 3326223) (lf 3326223))) (node (node (lf 5973155849) (lf 1116978477548830748) (lf 5973155849) (lf 5973155849)) (node (lf 1414164371814629402) (lf 1026930673317609544) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913288357382577569822) (lf 1130534361642156102) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457353) (lf 6494001601647080685604) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 963869282075590708) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 117655261233238) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 7969732104954111623176) (lf 7047274569) (lf 7047274569)) (node (lf 3539327) (lf 828759095439196208) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 109958679560203) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 116555346772022) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871693) (lf 1130496975025029142) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032761) (lf 7010510422517748121612) (lf 8121032761) (lf 8121032761))) (node (node (lf 1140957193) (lf 136347898544135) (lf 1140957193) (lf 1140957193)) (node (lf 837768498751226002) (lf 1035930177333149754) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 1130525563401519142) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211553) (lf 855766399552307222) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 1116987273641377836) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 954875279644983372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 8781442902787499622436) (lf 3408215) (lf 3408215))) (node (node (lf 125906229502117) (lf 900818889037381684) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 119855224062042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 7231889363602151653384) (lf 15906676941) (lf 15906676941)) (node (lf 918828887084204043) (lf 7969903268128231079992) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1138699) (lf 1117009264881107028) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 125351439925302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1958095) (lf 1130500273828397082) (lf 1958095) (lf 1958095)) (node (lf 69826438225983) (lf 7453376395475658784780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1466515) (lf 85769423601692) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 963875881829974080) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1130512369932877872) (lf 5973401673) (lf 5973401673)) (node (lf 3457325) (lf 7305658335394219212826) (lf 3457325) (lf 3457325))) (node (node (lf 10537353356) (lf 900814491930394668) (lf 10537353356) (lf 10537353356)) (node (lf 12953567416) (lf 963886876946251860) (lf 12953567416) (lf 12953567416)) (node (lf 1099008066820260036) (lf 7305586267904576503816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506533) (lf 7453277330577507614758) (lf 3506533) (lf 3506533))) (node (node (lf 126455515504774) (lf 963869284760207412) (lf 126455515504774) (lf 126455515504774)) (node (lf 57730333745223) (lf 1117019159881777254) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407076245678) (lf 8191183105831576469512) (lf 131407076245678) (lf 131407076245678)) (node (lf 98965107228724) (lf 999906876395864132) (lf 98965107228724) (lf 98965107228724)))))) (node (node (node (node (node (lf 155653) (lf 116557292929078) (lf 999907975907491910) (lf 155653)) (node (lf 7046750245) (lf 9150611980239078457396) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 1130480481410842632) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 7453340364479616499720) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 981902375839809622) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 126451354222646) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1130514567479771162) (lf 16040714439) (lf 16040714439)) (node (lf 991345) (lf 6051225692985136201750) (lf 991345) (lf 991345))) (node (node (lf 14295474323) (lf 837755299711893532) (lf 14295474323) (lf 14295474323)) (node (lf 1515577) (lf 1026926275673751616) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 1130534360165761072) (lf 8120901705) (lf 8120901705)) (node (lf 3391797) (lf 8191210137324945391642) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 954857686519414828) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 8781325793804024987656) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 7305739406784581795878) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 981886982677020730) (lf 1335435) (lf 1335435)) (node (lf 7046897673) (lf 1026922976333217846) (lf 7046897673) (lf 7046897673)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 909801898499457032) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 125351439925259) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 864793390150582330) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 138003205521440) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 6272631657866327261206) (lf 3178765) (lf 3178765))) (node (node (lf 117657878806662) (lf 981870487788011548) (lf 117657878806662) (lf 117657878806662)) (node (lf 991289) (lf 9150539933640156676168) (lf 991289) (lf 991289)) (node (lf 1558297154224209946) (lf 1130514570298343492) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 999900278654697504) (lf 3277119) (lf 3277119))) (node (node (lf 4362346513) (lf 1035922479812231212) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 9150566962934502342742) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 972852292208558088) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1116998270033264704) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 105561572507702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 1130512367516958732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800663) (lf 7453178237092054122508) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 136347495776267) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 963872583295090746) (lf 105564995944592) (lf 105564995944592)) (node (lf 186922882998340) (lf 137999715991588) (lf 186922882998340) (lf 186922882998340)) (node (lf 3522841) (lf 792716004769005590) (lf 3522841) (lf 3522841))) (node (node (lf 50029859676187) (lf 7896017206044386557996) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 9150620998433449492552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070879) (lf 1130534361910591562) (lf 14967070879) (lf 14967070879)) (node (lf 3375437) (lf 747687705076613156) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 1116991671687888948) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 1117010363788755030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032805) (lf 6789149491433807593480) (lf 8121032805) (lf 8121032805)) (node (lf 774704906874748956) (lf 7231979461982978293816) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1122313) (lf 963882479503720524) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 1035945568885194806) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062962225558880396) (lf 1130512368188047382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 7453250294686092181516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 7379472334386467536924) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856932) (lf 102263038017594) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 1130507971483648042) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375401) (lf 8781541974282720559126) (lf 3375401) (lf 3375401))) (node (node (lf 6862900449933387776138) (lf 837764095804915756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 1026932872340865100) (lf 105565935583406) (lf 105565935583406)) (node (lf 1035953273856082082) (lf 630578721601978376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 855774096133701668) (lf 3391835) (lf 3391835))) (node (node (lf 1026915284114751620) (lf 8043735278220454035508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173379) (lf 1035953267077333092) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856929895) (lf 6789194527430081380360) (lf 62129856929895) (lf 62129856929895)) (node (lf 94565516541963) (lf 7305793463174249873470) (lf 94565516541963) (lf 94565516541963))))) (node (node (node (node (lf 548899) (lf 125353386082358) (lf 1071975465952804952) (lf 548899)) (node (lf 3825524745) (lf 98963563561012) (lf 3825524745) (lf 3825524745)) (node (lf 12101532535098123517960) (lf 134699301470216) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 811059) (lf 7305793433487435923464) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 117656804786262) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 136347495776310) (lf 7449468971) (lf 7449468971)) (node (lf 1679561) (lf 1130534358689366042) (lf 1679561) (lf 1679561)) (node (lf 3195139) (lf 8191048005539336503318) (lf 3195139) (lf 3195139))) (node (node (lf 14295670941) (lf 7379562406379015110684) (lf 14295670941) (lf 14295670941)) (node (lf 66524279136309) (lf 1035933475868033088) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 134702523285560) (lf 14564384969) (lf 14564384969)) (node (lf 3522869) (lf 882795691481792544) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 8412679162496524402732) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1035944470044786772) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 6789095448238279049224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 828753597881057318) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597603) (lf 102263910383674) (lf 1597603) (lf 1597603)) (node (lf 10920940896786848186376) (lf 1116994970222805046) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 58829979639883) (lf 134699302060040) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 999873891047030792) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 125353386295396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 8043681238323460374586) (lf 4362477613) (lf 4362477613)) (node (lf 14698602707) (lf 138004682096672) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 7231862349700968775702) (lf 3293453) (lf 3293453))) (node (node (lf 5972959255) (lf 1035913683316555804) (lf 5972959255) (lf 5972959255)) (node (lf 136352328261812) (lf 9150548940839411433544) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126021967331868874) (lf 1130534361507938372) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342661) (lf 891820483057057824) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 1116987273641803820) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 1026938370301657174) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 6125057697579801018376) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473785) (lf 828755796904312874) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1351813) (lf 954873081225707592) (lf 1351813) (lf 1351813)) (node (lf 837765199679471754) (lf 954875276826345526) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 182524098199564) (lf 1130534357749841932) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 9329164394) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 981886981804605498) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1103483074916057126) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 7969822184643240591382) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 837764092583657516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 109959619362888) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 1130534363252768862) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375445) (lf 765702103586127908) (lf 3375445) (lf 3375445))) (node (node (lf 6778363941) (lf 8412580087702768582708) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172895966150788) (lf 1035947768579670106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 7453232278088559411208) (lf 7584161865) (lf 7584161865)) (node (lf 864776894657298439) (lf 8191237175415384080440) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 598025) (lf 112157300195339) (lf 598025) (lf 598025)) (node (lf 97318390243469) (lf 117656200593462) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 134700241584150) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 792710507210866700) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 774704906270769180) (lf 11879456905) (lf 11879456905)) (node (lf 12148170917) (lf 9150485886046581620800) (lf 12148170917) (lf 12148170917)) (node (lf 9076770979996205891734) (lf 1130522265135022122) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195179) (lf 792718200034033690) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539877081226) (lf 8043645201829859950636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 1117004865827897420) (lf 105015844126878) (lf 105015844126878)) (node (lf 1603338648727339076) (lf 6051207670890045292552) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277151) (lf 6789167522324991524902) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 954862085505450036) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1117018059967430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324303) (lf 792708308187611144) (lf 69826438324303) (lf 69826438324303)) (node (lf 954862082686615563) (lf 972881980096708670) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 1204357) (lf 9329000502) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 98964503134260) (lf 3288637449) (lf 3288637449)) (node (lf 14564270279) (lf 1130494775062216712) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 882780300735184904) (lf 2056437) (lf 2056437))) (node (node (lf 42334217805837) (lf 119853881704455) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 136347898544182) (lf 11879702699) (lf 11879702699)) (node (lf 113263389507728) (lf 138000118136864) (lf 113263389507728) (lf 113263389507728)) (node (lf 3260675) (lf 828744798566613014) (lf 3260675) (lf 3260675))) (node (node (lf 116560313417874) (lf 864776898818342940) (lf 116560313417874) (lf 116560313417874)) (node (lf 8120639543) (lf 105561572900928) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 1130512370872401982) (lf 16711885013) (lf 16711885013)) (node (lf 3506487) (lf 828753594659684384) (lf 3506487) (lf 3506487))) (node (node (lf 12819095707) (lf 963864886713696300) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 693629116385280008) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309935) (lf 7969849215037097885734) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 102263910547514) (lf 2483101701) (lf 2483101701)) (node (lf 58827831861283) (lf 954868679756480566) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385855918090) (lf 1130488178260787212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 126452897808486) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 9150503897146556252218) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 6789149499130388987926) (lf 3244303) (lf 3244303))) (node (node (lf 3825475593) (lf 85769424027676) (lf 3825475593) (lf 3825475593)) (node (lf 1531963) (lf 9150566955237920948296) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130525565549002822) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 118754235842592) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 1116987274044571692) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 1035945569556414550) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584161895) (lf 7010501413119470108680) (lf 7584161895) (lf 7584161895)) (node (lf 3219847) (lf 909820590197129258) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 112158642372662) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480331) (lf 1103472078725873686) (lf 15906480331) (lf 15906480331)) (node (lf 136356019618006) (lf 738667311682322444) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1695919) (lf 9060728944) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 1035930175990972474) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1130512369261789222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490077) (lf 7305766419586253045782) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 1026915279751790636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 7896161338824648720460) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 630578716770140168) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 7305703376888051138596) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565667) (lf 9150449850652492824628) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1117012562409242714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 6494019600652427411464) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1035913685531148316) (lf 8191246182614638837816) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 109960357789828) (lf 963886877550231636) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 1117012562409111606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695947) (lf 1130493676758532122) (lf 1695947) (lf 1695947)) (node (lf 8523735135) (lf 7969822179145682452492) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812127763) (lf 981870486713974812) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 954868681635692608) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603593) (lf 1103483075587145776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375405) (lf 6272640667264605274138) (lf 3375405) (lf 3375405))) (node (node (lf 156132597514252) (lf 864785694911365164) (lf 156132597514252) (lf 156132597514252)) (node (lf 4362592289) (lf 963886875604074580) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 6789077433839769534472) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391845) (lf 8781415882289246978086) (lf 3391845) (lf 3391845))) (node (node (lf 95668720124038) (lf 963869283418030132) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933166964805) (lf 1117019159479009382) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902830) (lf 7305739390291907379208) (lf 16040902830) (lf 16040902830)) (node (lf 98965107114036) (lf 891820485338775620) (lf 98965107114036) (lf 98965107114036))))) (node (node (node (node (lf 1204359) (lf 9060728886) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 918836583665713206) (lf 7046733833) (lf 7046733833)) (node (lf 13490495625) (lf 1103483072902791176) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 8191246156226359771144) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 119855828156506) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 7896071256936496496698) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 138001460477984) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 999881586956828694) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 954848891365916700) (lf 5838921751) (lf 5838921751)) (node (lf 8120639541) (lf 9150503904843137646664) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 138001460822078) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 855785088431357984) (lf 3440955) (lf 3440955))) (node (node (lf 14966841503) (lf 1026915280557473836) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1117009264277127252) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 828737101985218568) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391859) (lf 909818391173873702) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 105562445267008) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1035933474257109046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 1130496974353940492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523817079) (lf 6051225687487578062860) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187975) (lf 126452897923174) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 954865384040333370) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522516036) (lf 1130512369127571492) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 747680008495218710) (lf 3227927) (lf 3227927))) (node (node (lf 1261056277933637640) (lf 85770363600924) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1414162721943142426) (lf 1026930673720262728) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357382309134366) (lf 1103500669518282826) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162443) (lf 6789149506826970382372) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 981883680853508148) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 1117010363385987158) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 738665112659066888) (lf 66528037642341) (lf 66528037642341)) (node (lf 109960223064075) (lf 855780693203468336) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1122439) (lf 109960491827272) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 116555749425206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480325) (lf 1130500273559961622) (lf 15906480325) (lf 15906480325)) (node (lf 13872496543862660726840) (lf 7453232280287582666764) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214731789) (lf 136348502573176) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 102262098444346) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 137999850209318) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 94566456148012) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 8486466156383682871372) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 7231952429390097743908) (lf 3424599) (lf 3424599))) (node (node (lf 125905692565637) (lf 900818889976905780) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 1117012562812010586) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676909) (lf 7305676339897124077576) (lf 15906676909) (lf 15906676909)) (node (lf 963864884028997643) (lf 909828286778523704) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 125351842578486) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 1130504671874973722) (lf 13893198023) (lf 13893198023)) (node (lf 14093884494345342271550) (lf 8191264172823892541452) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1728659) (lf 1116978477548355612) (lf 1728659) (lf 1728659)) (node (lf 65425170161703) (lf 981890279399964736) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1130514568956166192) (lf 8120901719) (lf 8120901719)) (node (lf 3506477) (lf 7453232287984164061210) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 981901274113589332) (lf 12953567408) (lf 12953567408)) (node (lf 1099008066820260004) (lf 7453160220494521352200) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539301) (lf 7969786164642314584102) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 981883681927544884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 136347495825514) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 828737105206640648) (lf 131407076245678) (lf 131407076245678)) (node (lf 98964502642699) (lf 1071964470836527172) (lf 98964502642699) (lf 98964502642699)))))) (node (node (node (node (node (lf 548871) (lf 116553870131211) (lf 1071965570348154950) (lf 548871)) (node (lf 3825606695) (lf 1026919679543509044) (lf 3825606695) (lf 3825606695)) (node (lf 57730333745161) (lf 1103464381204840456) (lf 57730333745161) (lf 57730333745161)) (node (lf 974931) (lf 7969849198544423469064) (lf 974931) (lf 974931))) (node (node (lf 1269899) (lf 1026938371845161046) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1117019159478976566) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1130522264061280282) (lf 16040845519) (lf 16040845519)) (node (lf 991297) (lf 6125012669280108625942) (lf 991297) (lf 991297))) (node (node (lf 14295670931) (lf 837755300114546716) (lf 14295670931) (lf 14295670931)) (node (lf 35737953558581) (lf 9150611986836148224064) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384981) (lf 1103486374658949176) (lf 14564384981) (lf 14564384981)) (node (lf 3424565) (lf 909811794104107034) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 9150611997831264501844) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 6051225685288554807304) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 7453313359374526644262) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597579) (lf 1035930177937129530) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848202788) (lf 1035930175722176566) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 50033081294923) (lf 1130514566271811592) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056403) (lf 8191327221019652587528) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 125353386180708) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 864793390553235514) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 138003608223776) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 117658348609670) (lf 9150566931048665137180) (lf 117658348609670) (lf 117658348609670)) (node (lf 136902151184565) (lf 954873080621727816) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558295504352788506) (lf 1103500669115629636) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 101162049536032) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 9150620983040286703660) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926090784102505085681668) (lf 981902374967394390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 999873890375434248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 792726999885283370) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155205) (lf 105562176995392) (lf 1155205) (lf 1155205)) (node (lf 783720904639398026) (lf 109958276907062) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 693631315408535564) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 136348770959466) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 8486484160886587736122) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 1130534359360454692) (lf 14564368595) (lf 14564368595)) (node (lf 3162395) (lf 7010591492808599076886) (lf 3162395) (lf 3162395))) (node (node (lf 32437539397651) (lf 810742498443296812) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998013082) (lf 1035937873914544200) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14967038159) (lf 134704670769240) (lf 14967038159) (lf 14967038159)) (node (lf 3440973) (lf 8781397866791225835556) (lf 3440973) (lf 3440973))) (node (node (lf 8338730055520019054755) (lf 98964502659124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 9150612001129799385178) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258185) (lf 7010510420318724866056) (lf 7047258185) (lf 7047258185)) (node (lf 774704900767711243) (lf 7305766438277950718008) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 73733) (lf 963882476215304203) (lf 73733) (lf 73733)) (node (lf 95119232770189) (lf 117654858416182) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 136905573990584) (lf 7969759128750899150860) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 7895981168451274506268) (lf 9731940489) (lf 9731940489)) (node (lf 169328549208100) (lf 1116994970625966138) (lf 169328549208100) (lf 169328549208100)) (node (lf 9076798002144061571270) (lf 1130511270018580522) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408169) (lf 972859989864153110) (lf 3408169) (lf 3408169))) (node (node (lf 8043492070650799079562) (lf 9150422824656682041388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935583390) (lf 9150611993433217990732) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 8781280757807751200776) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 8781505953182282924068) (lf 3440987) (lf 3440987))) (node (node (lf 1026919682161262724) (lf 954862084163272756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 125351842627684) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574827) (lf 7010555456314998652936) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116987274916986924) (lf 882809987549134910) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726518) (lf 1071978764487688286) (lf 77978150488493595035746308)) (node (lf 7046897703) (lf 1116991671688314932) (lf 7046897703) (lf 7046897703)) (node (lf 13490512069) (lf 137997836353544) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987))) (node (node (lf 24740152582149) (lf 1117010364392734806) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 8456585270) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 134701180551200) (lf 13758963857) (lf 13758963857)) (node (lf 3219847) (lf 693636812966674454) (lf 3219847) (lf 3219847))) (node (node (lf 14295670917) (lf 8043645193033766928412) (lf 14295670917) (lf 14295670917)) (node (lf 4362543159) (lf 105560633327680) (lf 4362543159) (lf 4362543159)) (node (lf 16711885015) (lf 138001058168888) (lf 16711885015) (lf 16711885015)) (node (lf 3359031) (lf 972867685371379744) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 8486466138791496826924) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 7010456377123196321800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506539) (lf 8781478932684030279718) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 102262098051083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 102263037575222) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 137997836943368) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 1071931485487693832) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980976582794) (lf 125352782102539) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 900822187572265018) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 1130494776941264932) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 7969732112650693017622) (lf 3326221) (lf 3326221))) (node (node (lf 3825393673) (lf 1035913683719208988) (lf 3825393673) (lf 3825393673)) (node (lf 16644513972) (lf 963880279876485192) (lf 16644513972) (lf 16644513972)) (node (lf 1126021967331868826) (lf 1130514570432561222) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162439) (lf 999906875724562464) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 94566456573996) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 9150611998930776129622) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274597) (lf 6272631650169745866760) (lf 7047274597) (lf 7047274597)) (node (lf 3506553) (lf 855777394668585002) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1613957) (lf 963880280480464968) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 1035940071326974006) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1130488178931875862) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 136348502524016) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 8486529196882861523002) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1130504672680280102) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 8191183113528157863958) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 864785690750533676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1117002666804641864) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827033) (lf 134706147213416) (lf 1827033) (lf 1827033)) (node (lf 3391829) (lf 8781415881189735350308) (lf 3391829) (lf 3391829))) (node (node (lf 6778429477) (lf 8486367063997741006900) (lf 6778429477) (lf 6778429477)) (node (lf 8412670172896167501956) (lf 9150621008329054142554) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032777) (lf 7969741112153366380552) (lf 8121032777) (lf 8121032777)) (node (lf 918820090991050763) (lf 882806689014251576) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 79174032212100) (lf 112157702848523) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 1035947767908483126) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 137998776467478) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 8781442889593360089100) (lf 2007277) (lf 2007277))) (node (node (lf 1187977) (lf 810733702350274588) (lf 1187977) (lf 1187977)) (node (lf 12416622757) (lf 900825487046672448) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061472918) (lf 1130525563669954602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244331) (lf 855768595756744730) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 112158642667596) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339044) (lf 6124994647185017716744) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3318163) (lf 7010528451209908797478) (lf 3318163) (lf 3318163))) (node (node (lf 3691372583) (lf 8043744285419708792884) (lf 3691372583) (lf 3691372583)) (node (lf 8486466157489772093574) (lf 125352782200932) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110620845065368920025317422) (lf 8781442887394336833544) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 963869285364187188) (lf 8781623061066245931070) (lf 963869285364187188) (lf 963869285364187188))))) (node (node (node (node (lf 1335429) (lf 9060614198) (lf 1335429) (lf 1335429)) (node (lf 7046832165) (lf 1116991672091082804) (lf 7046832165) (lf 7046832165)) (node (lf 13490512009) (lf 1130496974085505032) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 8781532959386884407304) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 119856096428122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 7379562422871689527354) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 138000520839200) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 855766396733489174) (lf 3285391) (lf 3285391))) (node (node (lf 116560313335940) (lf 8043681221830785957916) (lf 116560313335940) (lf 116560313335940)) (node (lf 4362543157) (lf 1116998269160849472) (lf 4362543157) (lf 4362543157)) (node (lf 136903762026697) (lf 1130514569895690302) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522871) (lf 972868784883023904) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 981879283881033772) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 116556689129556) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 738665108095631368) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457393) (lf 8191210143922015158310) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630585349) (lf 981890281211904064) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 963875879145439286) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 137998104789004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 126451354222603) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 918836587021303866) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1103483074781839396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260687) (lf 7010510428015306260502) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 1116978477548781596) (lf 5972959241) (lf 5972959241)) (node (lf 34638576050203) (lf 981894678385999944) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 134703462809670) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342663) (lf 1071975465952673824) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 864790088797044788) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 9150621006130030886998) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 7231862342004387381256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3416479) (lf 999892582744703018) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 1035937874786959432) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 963886874261880886) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 1130493676490096662) (lf 13758980237) (lf 13758980237)) (node (lf 2039929) (lf 6494001588452941152268) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 8456634379) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 1035930176393625658) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130514568285077542) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522845) (lf 7969849206241004863510) (lf 3522845) (lf 3522845))) (node (node (lf 102815008792731) (lf 94565113970732) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 954875278705459276) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 7969786163542802956324) (lf 3539285) (lf 3539285))) (node (node (lf 125906229436579) (lf 864790092957876276) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 119855224012890) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 6789167505832317108232) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85769423388683) (lf 891813888269008952) (lf 85769423388683) (lf 85769423388683)))) (node (node (node (lf 109960827576454) (lf 1026937272333533268) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 119855223881782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695943) (lf 1130494776270176282) (lf 1695943) (lf 1695943)) (node (lf 8523735103) (lf 828739304229896204) (lf 8523735103) (lf 8523735103))) (node (node (lf 1237139) (lf 1035913683047727132) (lf 1237139) (lf 1237139)) (node (lf 31339772698647) (lf 954868682575216704) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1130507971886301232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391789) (lf 6789149501329412243482) (lf 3391789) (lf 3391789))) (node (node (lf 156132798865420) (lf 900814490990870572) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691389105) (lf 963886876006727764) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681061) (lf 7010438362724686807048) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424613) (lf 6789194543922755797030) (lf 3424613) (lf 3424613))) (node (node (lf 1035923583015338118) (lf 963869283820683316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1117019159479058534) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407076245678) (lf 7453313342881852227592) (lf 131407076245678) (lf 131407076245678)) (node (lf 98963563118603) (lf 909834883848290372) (lf 98963563118603) (lf 98963563118603))))) (node (node (node (node (lf 1335431) (lf 864793387331960839) (lf 1335431) (lf 1335431)) (node (lf 3825606665) (lf 954865381221548086) (lf 3825606665) (lf 3825606665)) (node (lf 119310502109321) (lf 1130504670667014152) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023651) (lf 891787499989942280) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 119856096591962) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 8043645209526441345082) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 138001863180320) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 82470351667222) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 8486466129995403804700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120639541) (lf 7896161336625625464904) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1103512763341062206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 882806686598234144) (lf 3473723) (lf 3473723))) (node (node (lf 999903581552459926) (lf 9150611975841031946284) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 8486484176279750525014) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 855758700152094728) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424627) (lf 8781559997477323096102) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 105562176880704) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 105560230330422) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1130500272888872972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 126452293746699) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 963872581952913466) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922882998354) (lf 1130514568150859812) (lf 186922882998354) (lf 186922882998354)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 1261056277933719560) (lf 1116978477951549468) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 105015911276699) (lf 9150611991234194735176) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 1130522267282505802) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195211) (lf 7305658340891777351716) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 1026919677798301748) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 117656200757334) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 8781388844198808289288) (lf 62129454227529) (lf 62129454227529)) (node (lf 9060614155) (lf 8781505959779352690736) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 1117009263874179126) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758931085) (lf 1103483073842315286) (lf 13758931085) (lf 13758931085)) (node (lf 136905775325369) (lf 7969741114352389636108) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 136347898544139) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869924) (lf 1116994970223198266) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441649815) (lf 1130534359494672422) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277089) (lf 8191237156723686408214) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 7084387488397454164012) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 9150548943038434689100) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 6789032397843495747592) (lf 15369789603) (lf 15369789603)) (node (lf 3473751) (lf 7305739405685070168100) (lf 3473751) (lf 3473751))) (node (node (lf 125906229436549) (lf 918833287546896436) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 1035953265735155812) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906480301) (lf 7969759126551875895304) (lf 15906480301) (lf 15906480301)) (node (lf 981879286095626284) (lf 972878681561825336) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 221195) (lf 116557293273172) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1117018059967332406) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 1040505) (lf 909804097522712588) (lf 1040505) (lf 1040505))) (node (node (lf 10403111059) (lf 85770363125788) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 981890280339488832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 1130522265537675312) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 8191102050933888303130) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 918828890439909420) (lf 2214846491) (lf 2214846491)) (node (lf 12953518256) (lf 981901274516242516) (lf 12953518256) (lf 12953518256)) (node (lf 1099004218327990436) (lf 7969669054559328321544) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359079) (lf 792724800862027814) (lf 3359079) (lf 3359079))) (node (node (lf 3288653861) (lf 981883682330198068) (lf 3288653861) (lf 3288653861)) (node (lf 57729259986953) (lf 8456634474) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 8781478916191355863048) (lf 62129856913457) (lf 62129856913457)) (node (lf 102258474139655) (lf 909835983359918150) (lf 102258474139655) (lf 102258474139655)))))) (node (node (node (node (node (lf 286739) (lf 117656804573238) (lf 999910174930747466) (lf 286739)) (node (lf 3288653833) (lf 1035926877456089140) (lf 3288653833) (lf 3288653833)) (node (lf 12101532535098123534404) (lf 1130485978969063432) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974899) (lf 855758702970912776) (lf 974899) (lf 974899))) (node (node (lf 1400971) (lf 1026938369496236043) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 126452293746742) (lf 3154468903) (lf 3154468903)) (node (lf 1695949) (lf 1130525562596212762) (lf 1695949) (lf 1695949)) (node (lf 925761) (lf 7010456384819777716246) (lf 925761) (lf 925761))) (node (node (lf 12147990661) (lf 9150422815860589019164) (lf 12147990661) (lf 12147990661)) (node (lf 3825655861) (lf 1026926276613275712) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 1130507972423172152) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473717) (lf 747687700647411744) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 954857687458938924) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 1026937271729553492) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 6272586614173472079880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 7969822193439333613606) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335443) (lf 1035930178205564986) (lf 1335443) (lf 1335443)) (node (lf 10920940896786177097736) (lf 102261695397942) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 50032947060803) (lf 1130522262853320712) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056371) (lf 972852293282758664) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 125351842578443) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 9150449853951027707962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 16442523680) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 2214780937) (lf 981870489130188828) (lf 2214780937) (lf 2214780937)) (node (lf 12886417588) (lf 963880278534307912) (lf 12886417588) (lf 12886417588)) (node (lf 122610245066907) (lf 1130522266879852612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1071957873766367264) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1035922480751755308) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8486529212276024311894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 74773770272776) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408249) (lf 7231952432688632627242) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 105561572507659) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 109958679560246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 42336231399437) (lf 1130525561656688652) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 8781343810401557757964) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 9060728938) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 981886980462428218) (lf 3691421747) (lf 3691421747)) (node (lf 14564368581) (lf 1130496976098770982) (lf 14564368581) (lf 14564368581)) (node (lf 3195163) (lf 7231952421693516349462) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 9150395803058917769260) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 109958679838792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967038111) (lf 138003205652568) (lf 14967038111) (lf 14967038111)) (node (lf 3490125) (lf 7453250307880231714852) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 837768495193604148) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1026940570264436826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (node (lf 774704907143184412) (lf 7969849224932702535736) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4899020805) (lf 1026932874287022156) (lf 4899020805) (lf 4899020805)) (node (lf 130303739125925) (lf 117655261069366) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1130522263792844822) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 765688909446594572) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 8043555121041219354652) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 8043681241621995257920) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1130512369530224682) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3457321) (lf 8781623039076013375510) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539944263818) (lf 837764097147093036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 1026932873683042380) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264581) (lf 5682272789415183171592) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473755) (lf 972867686445547556) (lf 3473755) (lf 3473755))) (node (node (lf 8412526040113556504708) (lf 954862084565925940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 1117018059967381604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 7305703361494888349704) (lf 69826572574823) (lf 69826572574823)) (node (lf 94566456066059) (lf 891817186803892286) (lf 94566456066059) (lf 94566456066059))))) (node (node (node (node (lf 1106053) (lf 126453166161974) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 98964503085108) (lf 7046750217) (lf 7046750217)) (node (lf 119310502125765) (lf 1103472077786349576) (lf 119310502125765) (lf 119310502125765)) (node (lf 1666396739890462770) (lf 7969876220142187741192) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42333143965709) (lf 1117010364661170262) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468967) (lf 136347495825462) (lf 7449468967) (lf 7449468967)) (node (lf 1679505) (lf 137999715434528) (lf 1679505) (lf 1679505)) (node (lf 3227907) (lf 738672804677025814) (lf 3227907) (lf 3227907))) (node (node (lf 98966516678788) (lf 864776897476165660) (lf 98966516678788) (lf 98966516678788)) (node (lf 466999) (lf 105561572851776) (lf 466999) (lf 466999)) (node (lf 136903762043081) (lf 1130534360702631992) (lf 136903762043081) (lf 136903762043081)) (node (lf 3408183) (lf 90166933094432) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 963864885774172204) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1035944470984310868) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 7305604282303086018568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539307) (lf 7305766428382346068006) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 1116994971498381370) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 900825483422728246) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1130534357481406472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056518695862450) (lf 5682272791614206427148) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046286980775231620) (lf 126452897759334) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 900822188511789114) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 1130496975964553252) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 738672809240461334) (lf 3162383) (lf 3162383))) (node (node (lf 5972877321) (lf 9150620974244193681436) (lf 5972877321) (lf 5972877321)) (node (lf 16644571321) (lf 981894677043822664) (lf 16644571321) (lf 16644571321)) (node (lf 1126021967331803290) (lf 1103500669249847366) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211591) (lf 107759119400992) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 1116987273641852972) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 1026938371241181270) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 6493992579054663139336) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539321) (lf 882798992432857130) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 981894679258415176) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 112157702848566) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098150412) (lf 134700240994326) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130775) (lf 7453223273088327909388) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433759) (lf 136347495825419) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 9150611983537613340730) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 828744801788035094) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 954857684640120876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 109959619412040) (lf 69823350956091) (lf 69823350956091)) (node (lf 1818840) (lf 138004682096744) (lf 1818840) (lf 1818840)) (node (lf 3424597) (lf 6789194542823244169252) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 864790091615698996) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1035947769519194202) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 747672311913824264) (lf 61030076604459) (lf 61030076604459)) (node (lf 954848888546885643) (lf 8781532985775163473976) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 900799099506311300) (lf 1117004867103031372) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 119853881704502) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1130534358420930582) (lf 7449731143) (lf 7449731143)) (node (lf 16779215084) (lf 7231952416195958210572) (lf 16779215084) (lf 16779215084))) (node (node (lf 1450129) (lf 810733703289798684) (lf 1450129) (lf 1450129)) (node (lf 1098979476296319140) (lf 9150503900445091135552) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 138000118644778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260715) (lf 6272631660065350516762) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 864785693971841068) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 1117004866230616140) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134550210374361710628) (lf 6272568599774962565128) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 7453250308979743342630) (lf 3514795) (lf 3514795))) (node (node (lf 6912663591) (lf 8412679166894570913844) (lf 6912663591) (lf 6912663591)) (node (lf 8486466157489704943750) (lf 1117018060370149476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332299202606) (lf 7010591485112017682440) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 963869282075574283) (lf 1071961172301643838) (lf 963869282075574283) (lf 963869282075574283))))) (node (node (node (node (lf 1597573) (lf 136348502523958) (lf 1597573) (lf 1597573)) (node (lf 3825508361) (lf 864793387331960886) (lf 3825508361) (lf 3825508361)) (node (lf 119310502125705) (lf 1103478674856214536) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 119854284357643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 7527136375461634375738) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 134702522892320) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 882787994900365334) (lf 3293443) (lf 3293443))) (node (node (lf 116560313417860) (lf 9150503880653881835548) (lf 116560313417860) (lf 116560313417860)) (node (lf 4362543157) (lf 918844282260521032) (lf 4362543157) (lf 4362543157)) (node (lf 16711885001) (lf 1130522266477199422) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 91266444738592) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 9150566939844758159404) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1117009263874408532) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 747672307484590088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3482023) (lf 855775195645329446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1035933476740448320) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 981890277923356726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1130493675819008012) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007221) (lf 6789077436038792790028) (lf 2007221) (lf 2007221))) (node (node (lf 81605370723245044590002182) (lf 126453166243942) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 954865383100809274) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130507971080994852) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 5973155873) (lf 85770363551772) (lf 5973155873) (lf 5973155873)) (node (lf 1414164371814629418) (lf 8486529204579442917448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 138001997692998) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408201) (lf 6272640672762163413028) (lf 3408201) (lf 3408201))) (node (node (lf 12013838499) (lf 900818886352879668) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 1035945570495938646) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 7305649318299359805448) (lf 8121032807) (lf 8121032807)) (node (lf 3383707) (lf 7010591507102250238000) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 109960223391816) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 981901273039798326) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032793) (lf 6789149493632830849036) (lf 8121032793) (lf 8121032793))) (node (node (lf 1187857) (lf 9329164400) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9150620990736868098106) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1130522264866586662) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178785) (lf 8191210135125922136086) (lf 3178785) (lf 3178785))) (node (node (lf 120407194837147) (lf 94565516623916) (lf 120407194837147) (lf 120407194837147)) (node (lf 96111964126363120197550110) (lf 9150539935839179931724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 792723701350400036) (lf 3359063) (lf 3359063))) (node (node (lf 99517413499013) (lf 8043681235024925491252) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 1117012562409291866) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 7010528434717234380808) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116978478823964700) (lf 8781541992974418231352) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 109960827576452) (lf 116555749425163) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 1035953265466703926) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 1130496975293464602) (lf 1827023) (lf 1827023)) (node (lf 8523604031) (lf 7453340366678639755276) (lf 8523604031) (lf 8523604031))) (node (node (lf 1269907) (lf 85769020948508) (lf 1269907) (lf 1269907)) (node (lf 34638307680295) (lf 963875880890449984) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 1130511270421233712) (lf 5973401685) (lf 5973401685)) (node (lf 3440941) (lf 7010510430214329516058) (lf 3440941) (lf 3440941))) (node (node (lf 10537361549) (lf 9150485875051465343020) (lf 10537361549) (lf 10537361549)) (node (lf 106115624272048) (lf 9150548947436481200212) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497435301) (lf 7231799291609604079624) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457381) (lf 7305703377987562766374) (lf 3457381) (lf 3457381))) (node (node (lf 126455045701766) (lf 9150548929844295155764) (lf 126455045701766) (lf 126455045701766)) (node (lf 40136939708425) (lf 126452293828710) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040706222) (lf 7969822176946659196936) (lf 16040706222) (lf 16040706222)) (node (lf 1116991672963498036) (lf 972885278631592004) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1597575) (lf 864793392365174842) (lf 1597575) (lf 1597575)) (node (lf 7046897713) (lf 963872580610506806) (lf 7046897713) (lf 7046897713)) (node (lf 14564270217) (lf 1130507969201946632) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 8781541966586139164680) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 1035953267681312868) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 8412580091001303466042) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 138001997414432) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 1071939182068498454) (lf 3514795) (lf 3514795))) (node (node (lf 86871553228934) (lf 9150548916650155622428) (lf 86871553228934) (lf 86871553228934)) (node (lf 532537) (lf 954873079279550536) (lf 532537) (lf 532537)) (node (lf 1558297154224275530) (lf 1130534361105285182) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506491) (lf 891813885987192864) (lf 3506491) (lf 3506491))) (node (node (lf 2214846493) (lf 1026915281496997932) (lf 2214846493) (lf 2214846493)) (node (lf 55530505183301) (lf 981902373625217110) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 882780298318970888) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506547) (lf 972868785957175334) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1122437) (lf 105560632983563) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 105560632983606) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300426) (lf 1130507969470382092) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 126453166358630) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 963872582355566650) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 1130525563267301412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293463) (lf 7969759134248457289750) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 810742494550982700) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035937872572366920) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 1130525565817438282) (lf 14967070935) (lf 14967070935)) (node (lf 3260747) (lf 7453232293481722200100) (lf 3260747) (lf 3260747))) (node (node (lf 15235080355) (lf 98963160481844) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1117010363386036310) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161893) (lf 6272640657369000624136) (lf 7584161893) (lf 7584161893)) (node (lf 136348770959367) (lf 972874283515314224) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1368199) (lf 109960223506504) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 116556688949302) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480269) (lf 1130504671606538262) (lf 15906480269) (lf 15906480269)) (node (lf 136905708437720) (lf 747674510937079820) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 136348771008632) (lf 2214731785) (lf 2214731785)) (node (lf 169328549208114) (lf 102263037968442) (lf 169328549208114) (lf 169328549208114)) (node (lf 135804250415255) (lf 1130500274902138922) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 882787997316579350) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 7379535393577343860780) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 963882478899740748) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 7010393326728413020168) (lf 15504007363) (lf 15504007363)) (node (lf 3490135) (lf 828752498369429540) (lf 3490135) (lf 3490135))) (node (node (lf 810742502000967812) (lf 9150503893848021368884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127007486189767) (lf 1035953266137808996) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307430383788) (lf 765686710423339016) (lf 130307430383788) (lf 130307430383788)) (node (lf 1026915279751708683) (lf 8781623057767711047736) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 352267) (lf 981902375571374166) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 125352782102582) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 1040497) (lf 8781559983183671934988) (lf 1040497) (lf 1040497))) (node (node (lf 14161240211) (lf 7379535384781250838556) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8486529200181396406336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1130525564072607792) (lf 5973385289) (lf 5973385289)) (node (lf 3309873) (lf 747682207518474266) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 7896161321232462676012) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 9150566961834990714964) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 8191029983444245594120) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408231) (lf 7010591501604692099110) (lf 3408231) (lf 3408231))) (node (node (lf 3825524773) (lf 981883683269722164) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 136347898544234) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584210993) (lf 7231979435594699227144) (lf 7584210993) (lf 7584210993)) (node (lf 102263909990454) (lf 8781560015069509140550) (lf 102263909990454) (lf 102263909990454)))))))
set_option maxRecDepth 524288 in
private def p31172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c61d8caf18ee324c6748ced04aa05bc28e88e68dff065c06181e921963162002c2a100be423400246998d761e8c35942b38d6e0acc34c86fea1ab173c63250d380fa01fc63b50cf807a017c0364005800a42fe15088e580be07ca002c66b0542020c3ee82750d8a199c00a8027005642a486880bd01a205ec0cd80ab014e110c222816d000a065c4724005804e42a40d380150cd60a843ee827500be01fc14590cf00aa00144ca8c7919fe33ec07984710a3a173c21990bf029d1b2e3c886ca932b084c127868d00da3092346c28b00fe199c23585cf132a08dc375868d0d6202dc0718c710a3a3292002ccb318e6323c65f8cbd01e6038c00250d1854242f2867c66b05421f7413a866906d6432e01390a90056199c068819b032e110c62d8c55189a3194634824f0b9e14744ca48e598b2324c66f8c7719da33a4071828500fa03cc002c4710a3a00123eec669219d1b1633586690fba1b1404188e513120a848658275219f06ec125403b835601fc22e84551a56350c01d83830019433601e8070a19723944c490c91a1e017c66286c5212e085c8588c2ea19319a41ba83629313239466286c5212e33741008c2f007a40ca472c6c5212e1f7413580471a06262406490c919ba081c47250c99312431e06780c9211942ee150836a931332ac85d80cb1312431c6174989a176032c4c450c78d8a011c862d09700d942ee3628047212e42ec8198c2e8d8b1f7433586c5010e030c86382788d8b1f748618cab0cd61b1413c90c7032e31bc09390c4a18f1f748618cab052e19a41b383751a1e04cc862cc2f214f012c82546c598961f748618cab01b6429c14b807b049a19a4333825f04963314013802b037600dc66e90a9191605bc04a86a30d121b14862836701a2066c0cb84431a9631bc6a180f30a3a053a862ccc50fba430c1ba81ff1a1d430e335866904ee09ec043829d2115430613d908b836a092a39fc6c70d2b1ecc3584005829e1b1c365868d0d2a1ac439f80b7000a10ba3eec7dd1a1e32ac8458197025231ba85fc6cb0f221cfa845c7dd195642646878133185e00fc03686692115059e0428166a14342840b780831895428e334836306d60a5c1be47dd8fba016c0658c2f217632aa3eec66921461f74681837506ce42e605e82b88fbb07a467887dd049e33141288c4b214632ac85c8c2f217742f40cb90baa17b19a41b550bb824e31ba85cc047216b039403650a9832641f2851c7dd03d233c405f80cf052e340c1278251198a312c0238cab11ca262609390af18dd23960368c2e8fbb19a43ee909906d602fc4c447dd8fba239485a498985420a5c66e8d03040e07f46178cc5008201b23eec6670fba42a4312861b017a066c0cb81931a9631bc64580f32146350c8248d3909de133c4c450b78f6e1e6285ac6670c4a186c0cd81970326352c6378c8b0a3a350c8248d3909de133c4c941e98cd2021c0f450b388aa10fa81ec0892079239633386250c3602f406180d10336065c0c98d4b191632ac29b851d2142350c824843f09de239422a8178a16300f403647878f6a1e1a857c0f5023d42b633490ab852e0daa852c6690cce42920f4c29d048d07860f0801503d142a665590a782f619a4333817d02fe322c6378085214b03f40b550a3991632ac850909d00fa199c28e88e7029e05e4365804501561a54222873f085e0e0c22e8d2aa14305b40b78c4b213f0114053509d8cce11b4234909b9a7241246a150998cd20324065836aa12f19a484ac0bd212702fc1b5509180be423e150908d836607ca3cac05b00e51a7634e8794a11702fc075837d06cd422600b802b03bd421e0219022a10b039403850839366420633f89aea0ff189430983b7099141f6334866720f702140b547158d0626c21b2c6230c3616721b1c365019e0d8a1d9c63507661322350c6a10e2941d683a8716837f06f40df862ea0f3046c0f78eb8a0ef18c428a865e8d3f1a7c3d64171829205c2381c7b50e05134632383d109a106e60dc802c8e1b1edc38650758f6e1c02839c499097941c608d82fe8f3b1e74307506f8d9e1d3e3d4874ea0db18c433046c18d3e1b02835c06b09f235f238fc7690ede1c7a834c74b0ec31edc3b050678c62197a832c74b0eaf1edc3ab50638cd20d0c1a282d50489418616f905f8d9e1c163d48704a0bb009c0148562813f027c0bc505b8236134a82cc6230c2a19ba82bc29b0489415631984c8a0a713cc24b84baa0a3004c01483c4a09f06dc0da8346a09b0d0c1a38087036a0a74122504b80b603ac0365049811211ec1c78442a08f03d40875045821e009c0f243478cd20d1a821c2cf05dd410606380cd005906e60db81b90c5d139e32884e700c211ec1f4503f80c211ec1f3503d88fa110a81dc2ed021d40e624280d4a06f03ec25a50358c3a18a4274503380b601b2818c0f50221199628b8664a05f18c4332502d8cd22b7a815c05b01d601c2813c61b09d2409a276c4ed0c3e139a814cc250a3a30a2813c6691579408604483892041409602d8475082a0fa2811c05b01da106c037502188a211cc21d501f88ea10541f3501d83ba075401646178c4a185c337501b853e091a3b9c7b50ee540662ee866ea02f10a429250158912124406a501381fe0592808c6290c3e16842cd82a303e5403e25384a9005907ee0dd829b03f5) (ReplayFast.packedGroup 6 0x457c1888717137e0bb4390471786060c4430986230cd60b2419c87170f6e1c0416e81c7039a15ec53c4311a2de19a41658311038e1ee41b1883b0606281c89089ce940f0bb441dc30f1a0d1ee618887b906f242641be90a3052e064c0cb8c7b189a0bd48468c748f7319a43dc837510760dac15082a500e645340f4cc79040e302486181e890771ee484c90970326065c638918918991ee68bd8c7d19361ee441cc0850cce19a48c047b9819202f40938995183d19ee154837a80e701cc6644311a2de184c313831105de19ec390914d06ea1d8e6398c79042a3222390c6670cd231f465b808501ee05a483e8107019202f40368c1f0436346a33dc32f0cd20c941b1883b1072461c63e4311a2de184c311866b0cd20c3c1888363139e32dc0e6857b160119863da876286230c4432282cb0c26188c335867d0cf60ce438b871b0f6e1ea4380871105ba0bf40e6820303fa19842bd8be68cc3184c30d86611a360dd4680467b862219f450686450596188c30d83390e361c843d487270e221ee417f82fd023207ac0f78be9140e19ec2f0859c97d3199c4fd861b0c4a14cc29b917f13e50c4616586130c4619ac8c18bff0622462c50783390e2e1edc3808be8a317231c46590dba30e31f484b90db18e2462609389951811461e333866901ee45340b4907d22f6041c05e8c9b00da049c60f518385960c3c8b78b0f06721c5c3db8701230646168bc8d06a307184c311866b064a283c5f4c2dd038e07342bd8be8a2df45bc334836d06c60c7c683917b023231f430d8625065e460c299811b0d0245fc5de5183810a199c3348d19032a460607b816aa2ff1434274517d8d6e02da8bdcc7d214a318286dd0db229a31323a6c7b50e9945e68a68c7aa2ef0b2416f517585920ce28b8c0eb132945ae1b6866922e245ac81651738cd245c455149558cd2258c4d6835512a945c68b8834d06aa2c3a8b8ca8d069e28f28b7c681151945b63438bfca2d70d445135169824e30228b3c68317f9459616482dca2c734542358d1ea2c302143348249048e009c067907ca2bf0de451e50a5832242928aec0850cce19a407b817702d1456e16583550671456663b85cf1905455e020913ea2ab31d41028c7aa05340a4604515388f203528a4d149055201cc152866906d603442fb51518cd2065c1b5514f83260daa879c0e521e5453607b90a8a13f02f4061909ea297038c61a5149a27a451601f913f80b644ba894d12d1925443e17681dea18b0a9485e50c380b605ec8628013023e430a886c2c92241430e8878c4d02fa314265cc2a903d1268611b86e9816e1a5437546898f621ba20f4c6c500e6448c02b82852252038c89f91451342020405b86af0d121a8c8a4802f007a010402190c303d232bc0fe8c371972111c04c4caf995e443461d5149a27e431602d90c4934344fc8a189a100e5446e1048d409343001430d86230b4a016c362866701da01b40088017007a0104861911d1342446c8a3c4730885451633386250c361194238846f228634cc0cd854b0a9a13aa8a1c05b01da450620a8074a10b11bc235846500b644548758c45082a00f4842513f80e644f61038209185944ee0938c64a273049c63151378cce33a48248ce6a25b049c62c512980e644b489451358cce10fc88a84450062025a899c1ad0b1607c288dd11b197944c60fe8207182132be12a8251195d44b602d912d225f03b4036512d808244ae0fe8c8ea15f01748575129840e3032892c667184a4124611407380e6448e02e90db832e42ba348c0b70d5e107634484178dae0692039c005083a105c62b807302fe324220ec66900f201f403f8c75198e064c86d441781ae0384609805b224901ce0028c5700aa1b148938285016e1acc34887311922015489381270256304c66b805b007e01cc20b841d2066334c66880bd0182336c1c091230b0a0f62893c66708d611bc66a904919a51a6602a80b70d320472892c0e101ba304c8588c38a247199c26584cf0a963362890c2dd20ea0ce288fc7b70e2d44762c3858b1a6d446e126824f03d233a288cc0e101ba42cc601511781a20daa88ac6670112412421f84551885444e2c28bf0a223038c0708c0ca21f05fc0c28c70a21b093c61b510b951a2a242f38a80a21333542c58d2c8d4b1ecc3525107a16630e2882c66718ea320c2c590491901440e33e8adca203310c4d18c46a1ff15b485bc60f216e1dc287ec67317a943ee07490f9808e029a86cc7b30dd5269e20a806e9347120486c49a19342269c2f289a2a1ef05f40b780b7012e43d635787b10d4543ce041803d014d43c63348ad90bca2b4a877c05d21db00fc03750b388e642ca875c46b08de34b234dc735016e1a6c35c50e98d22439e35980b6a1cb1e8c39850e380ae016466950e1834e092a86fccf921bb162c1c283d8a167020c33390b2a1b3199c86c50dba0fa0a74013824aa1b3138c2a550d78cce11ac23790cb99f6412467c50a5810a42924d1c9a3135217a44d8468da09234ca159c2b3016d001636280050d19265601f806c91cf022437fc47301a91a3686181e90542017c3348667212e0dac0f980c301a205ec0cd8193002a00ac0d381b302f2110c37f868d192a31e461e8cb319be33fc67d816f0a3a094c473468d80aa432c4ca868d049e094461b499580aa265465e50cb82f2)) (q (ReplayFast.packedGroup 6 0x5ec29c51b38cf2147429c51b18cce338c67486790a3a2f3a8d4c0d1019e030c02986670cd2108c221802b06fe0e241258ce5198e46bc89b406788e246ac0bd805300fa02dc35a87910e461acc3d187310d5e1ec43518ca9032e034406186672352412421f8443088a0dfc1c490b3236231040338c4302de44d2620c07d19a230e401a816f012d019e03e80530b160f5403383f721ee31028d8c0531922327c64e91af8b1645ea8d4c17b0cce46948d791a91a2946be33c833506e60d628d2c6670cd2469464d51ad8b9e2b1a8d5cca9032e469c38b80cf0cce19a406f80e101b231c464d8ca51956325461a90c32166324c8d2cca1066a173c28e8ac6995332a48d251a98a3a43f62e790fca34f32a40cc91a598ae083c63651698cce11ac2379168a3470934123518f8b9e338a654c1271952463a8d0c19b19351e6e3da879b0c1d467e12682349953083c65451798cce19a48bc834d06a22b2a51bc6670cd228dc57e83551539467606880cf0bed46661039197841e340281dc04b20750d5e19a83569a2f153468b5195806205bc04a517f99e22834662516f8bf6340a38bc71722de463c06880cf204e46548cb917f08e217dc84e519780fe01ec0408c3b231342cc674517fa04e45bc8c4916f032605ec06180530cce19a48bf812d024e326464d9199051200c407b80b702d21abc0b687b10d4602541268253232e323a8bfc0d922fd466e144827f19e946668ae8c34a2ff04fc08c80d1019e037c61a90b322fe32828cbc1b3221f012c8875195a2de06548c2519381a2033c233846b1a66352c2cbc5970bf546462e78d3ea31f049c648518d852233c28bfc5cf22fd462e0938ca0a313049c6495187824e32aa661c2130442330a8b7d0a518da45bc1108c5aa2f70fdc1ea51718b0607d28b7d0a50e2e315c064831118aa086c6364717827e04640ca8193214a05ec06880cf0186014c33386690e2e45ec6288c6118d2037c146916f230e45c48ae80b718621abc35980310f621e8c35186df040231545068c59035a03dc0f881690b0605b42fd809518de08bc33c8a2ca30f42948bd820718b546160938ca4a30711c484e517f8bee32aa8bdc20f024e32a28bcc6670cd229d41a78a20a2d332848248c9e8e2f45a40c990a50e2e081c8aa4717a14a0654634916f032631841468c5101be04fc08c817b01a2033c06180530cce19a48b880b70d5e1ec4351915d186200c407b816902da025c04a8445049a10fc8b08c6518b2173c38b517180fe01ec62c90c3186145be333846908da31948248c62a2d3064c17c915f824e326a8aaccf505f2316a8a8c669229f0a5c8a7508ba2d62a8a34ac00d016e1a5434546f18eda1bc2659c6691966337c043908aa2430dec1985103853217da87cd0f9191528360da8a0ca1f30cd467850f5888633ea86dc293198d1cd63928734a187020c3348261048d423e87a80b6a11b1ac405b473f866a02dc39f814ca05b337c19a8cf4a04f021c3734a0d8cd2021c12f8248918f28344634ca38cfa2fb2642c04b0366077a633c33502992fa619a8234961f017c1884b0180fe08d255eca79016d273e149824a8dcf19a437347198f6a1c624aac05b22e11aae378876d0d552046073826b05711f7633f8b0e8e43020c073826b21f11b9e0dd829b04951a5e378800d0eda1a5a29acc55040631b20f9c29503e50d4e38381e98f2e1b9a08cc1e9023220448b591730696199c3348721010a42948ae80f702d241f40b680cf01a205ec0ca8a0706a614d4093806b194a1f745468679139e32aa3eec8110c3618941aa811b05f22ef45a58c9109de0f840fc4535a2d645cc1a5837b0cd6300c29a82f918260c443ee8c11182a09e412989548a6b30a48b5917306962a3433c89cf185d0d4e50688c70c3618946188c5118d2301c03d80db00a601ac1a9853509de2af41aa8679148a31bc1f085fa957b142c5a5453594ca0d545de4353a2d6199c1a98a8d0a6e29ba1a9c66706a60d545ea85350d2129e63c886b4941b28346288135180d2836097812b1819231e6338ca3024e309a408c8c706aa2042390c1e922d645cc1a58721189a2834604805b007e01b4075837a941b049c6384a07817a03244ca472180ba03d408f8123017a066464381e922d645cc1a5854f139e142c64580750cf230240358b4a823307a48b59173069619a4816882902321c8462680f5023e066464386791916273e1bd883b85321ee623c85f68e43429408c902d03d203dc83e80cf01a2065463486790e2f17dc637411983d219a4816916b22e60d2c08c8379064a440a34fc69f0ea50c4614a908c823319a4513811b157a07a4179882922d645cc1a5811918f60cb4638837b0256049c6428c090a1e03ac03a41198cd2289c08d8abd0232189407b907d032a1c841bc41e98cd207a45138311061e1c5c8bd8c7d1a0e04643338669158e40b431280f720fa065468c8537157a1c86813850d06591c5e0f48669144e0c3c8a68c7b2192452463c43118cd207a4414882b21b507a68b783110e2e1c848a68a3d06ea31c43dc82a1054a07a403947b9a12e199c5378a8d1022186c334862522a20dac626819b190e14dc53284e90a1601d48b447218e2e0c4440886130c4e1c844df82ef230a012c8a6908f22aa31d463c820b20963022390c717063245e238bc31122de) (ReplayFast.packedGroup 6 0x66401d8cc30e2e409c869817b017a014c33380b70d621ecc36386eb0e7a428484f9049230a03cc0a9833522bd46166308c6522df43d421a509f9a260cd484f5139884a317a64cc0cf01a2000c62f859718cd317e8e28003204e0344067919d18be08e40cb8c9898bf46740018cc3238a464c01d8717204e434c0bd8053016e44e4864819718bd44e635a87910ed61ac43d9873d0dd61b1c869817b0cce45bc0a8814f001244e419a8d131a3e412421a8d14a2731ad43c8876b227145be0bd80bd0186199c0b69139214245bc6898c9b209205bc68a8c3f0b9e01142198445015145be3338669066a427c5658ac7209244ee33c9190a14332ac68f90a1066a09340a98007046944e66718ced239633c235cc6b9016d44b619a866922dd0686634851d18c902d66a5851d213500ee8e2800301a2033c33381a10336066411c803b18ce41242cb90d5024e02d286acc6f08d63192633c199227110c68138ce70b2e461211cc23905120a2c68985971a3d08e68138ce319ce165c8c6403b807606840cc819b238a1c5c001902721a605ec06880cf00a6199c05b86b10f661b1c37582392092165c2128431029a001c079823b21aa31ba218c1a1084a066c2998335234e326a212c003204e44b4649423998c6339c68980f318cd00ee0d081990862470401d80b5a2d232aa01dc003204e47148c28cc30e2e434c06880bd00a605bc01d846b222a44ea01dc16f016a051c0a4866921364284625842b084a09341358ab10472331401d86ed0d1f1e8c3475185a26e11ac6784431834206640cd8003204e47042189129a31a4732218c1a1033247040a4816d238a330c38b8003204e434c0bd80bd0186014c33380b70d621ecc36386eb0e7a44a484f9049230a32ac8d08ca121ea173c2188239088a024c12680ad186946160a4816d0332330c38b8003204e434c0b7812718621c848e3509f82da327c0b78c430e42427c8cf8cbaa253000c8139128834306848e9918518d1474e0d086670a3a44e4824913b194144e68e29138a383000c8e280d1019e165c89cd139193d068600191c52326409c8e7871721a605ec0298667032e474419a8289016e068435887b30d8e1bac8ce814d000e08d411d824d238234cc6a590492321470638b8003204e434c0bd8053016e1ad43c88723238a330c05e80cf0a3a426c33c91c106b1464e06880cf0cce17dc8c18d33232646e20d0c16d0006409c8e291cf032e474414483350e2e434c0bd80530cce02dc35886b50f661e443758723233a06846998d4b194a41240b78d3f188e173c84f824d047106868e88289066a199c28e909b0cf20d640d08c9f2092469284dc667213547463338d131a32412428e8d14a39f44dc28e8ceca39b338c1458d1e99331b14145912898bf32640938c5ea39719e429c51c9888a10fa8e3cc591862315484f919f8356467a8e2d19d00060f3c06780c90c46186c8e1c59b03f147061b682b8a37f000c8138717237b04648ac8c8aa3773114625851d086b173c21a51b3a36633b2896c003204e44b2493c6670cf21474493518d851246328b8c6b30f461cc41bf802b00a60fdc8b883d49a0343240cb8c99993204b46284c5f8266317a661ccc31a0233d40cb8c95024e316a680ccc301a2033c68090d70bee340a47fc16f11fd340600190271986337c38b8c79066a034406786670cd2340467c904919f6165c681916f8b9e19d456f50f585120cd4004800b02a610b411d4d018e2e000c81390d31986337c144817b00a602dc35987a30e62034406186671a020ff48b783d506fe0e1487a516f81a2033c2c1858522dd46e68248d3ea25b066489650eba1d634e42338d42a36f1abc05b51aba16634528d4c22119dd469e68c819922f7049c63050c786de0cd44ae509da3360a0c6714cc38006431c6614003a33a000a659c66708d211b468a8ca9a092344a001cca9032e000c033c067051e0a44667406799ba0a3468f4003a35632a40cb91a7019e030c334806719ba32ac68f8d4b000633c412581b504023312001c717191601f40bd8053213a02dc35887b30dd61b1c06880bd0186199c19a81ad046a0934850814d02a2000c28e8d43087e111487b853da166312a033d1ab1952065c8d387170cce019c66c8d19190e14f46768335196611ac237868d8d1a34fa659c53d19da06b438b8c8700fa05ec06880c300a6199c05b86b10d661ecc3d186eb0e6208ec2e78d3f2092110c699837f0712162c8bd8d288a7b033c0618669049606d41008cbe80cf46ac654819702f6014c33384710a7a0dec03391b700fa02dc35987a30e6246a46598c91199e33546648679237132ce0678207040232ca8dcc36f0a3a2bf28dbc7172369019e29e871700ce46d663a820718f114f623891ab0e2e05ec06880c300a6199c29e811918ea46d48698c7722b202dc2e7904908861acc8828c8106fe0e243d18c7f0e6245ea8dac717232b28341008c728a7b11c48d58ca9032e05ec06780c90186014c334807d016e1acc35a87a30f221cc43b580672352465464d8ca1192619e428e824b0a7a009c2658122a32b11c48d5817b00a601f405b86b30f461cc403391a90d6a1e443b586af0f621a8c6548197019e030c33491b70cf246d428e8ce9048e430c1269195188946de03e80cf018619a46718247218609348ca8c3ea36b))) (q (q (ReplayFast.packedGroup 6 0x2dc85e86b30d6a1adc33c87a30f221db439887230f260d64859827712ce441c2f790e9055e33e2883c05f0b0607da874c0530bde0f5415783f719ed1236034828900be08b433390490112460c00180530cd619a405b86b50f221c8c66190bd0cf20d64859902108e609dc21f80d515c6259c24682af19ee2abc1fb8cf8a17b460c1448053016e1abc3d886a31a060224333853d18830944239853ba392469a1adc0b106e24284620835b0a7603641888297231114ee8508371016231041ad86ff0112199c069844307120dfc13e90492306062403e8053016e1acc3d187310a760a5c8c990e90b1601ca29dd0a10dfe014c8e88ccf235e34421adc0890cce034c221838906fe09f430d90490c4616948c1818900fa014c334833506b602dc06c91150a7a19e456c858b220d0d6e13e861b0c4616940c486690d6a1e44391853b0cf20d6c56c81ef2177334c68fc58519b514ee35a87910e461acc3d187310c36188c2d2918300a6337469c8d2b0a760fdc29b83d298830dc40018c4118be4622620c0b12142347c37f828b0cce0dc482480892306062403e8053016e1abc35987b10f461a8c85d919321664084239843f088611141bf91870b16310464850bb99860dc262fc0890cce317a68fd0a10c36199c1b890490c4616940588669066a347c33c91c49a3f45c4661c6670112000c62fc47301de317c221453b8cd22b640f7835a8163000c33480b10a76409c85d8ce28a7702c429d8cc3053a0a4c667820719e9330e29d83710112199c3349146925717942f390f1029224aa37fc6c51a3d14ee0588ce3217a02c4671829722bd02c61b880892142460c0c4807d00a6199c335853b01a609f421f8443088a00ac00b837f07121bfc8138295239e339466f803507ee038405880b701161abc13b87b10d461ca404c83a7195e15940f146ff86e20224333853b01a6110c015827d0cd21bfc149824919864626859918899870934850861b0cce0dc482486230b4a460c0c4866922e219e48598cc3238b2b7c56c85e315c5330e03e8053016e1abc3d886a30112199c21f84450292026c89a8c39187a162c661517199ba20c61038d028dff4284678883101b202c229dc371011242848c1818900fa014c33386ff0a76017c81391cf231a02dc810847319ca45c422141f980be07e237fc089000619a406b80d90162092c00e86fe8a7742841a580670cce0dc40449183031201f40298669016e1abc3d886a30a7620c48a3c24b0056451a8d3c031013120c633c90a1230601f40c4834b00ce014c05b86af0f621a8c30d866706e2412431185a5011219a48e78cc70b162b640a480b108e600c48e480968a77022403e86670cd233c4123824b049a00ac0da8441198a111422a80330132312a1b8c51d10620dc468a82a1052e34021b8c51d234e33a4418827d2142350c8c1818900fa014c19a86790a760a5467d80e1016e1ad43c8872306e20d6229dd0a10a3a350c8d38ce9106209f40659183031201f400180530a7601a405b453b8a3a335433c833503121ad43c887230ed60d6c17c81a10a76132c09251a7a142460c03e8189106209f4029851d052633ec07080c50dce33546a1829d1a2a19e466185871a81330e05b86b70eda1e4c2ff85ee9063428428e8d43000619a48d391c5238e33a433483350cf220cc41880d501de330a8e2d0a10a3a350c8d38ce90516460c0c4807d00a6471405b80df19414716850851d234e33a40018669238a471e1b58d14a38b1ad43c887231a860a2c0c483350cf20d641b691c119f60dbc65051c181820b028dfc5851a8146ae6a186230c3619a48d551a78a3a469a8d5c5a522122b628d3c669010e1b9c1258cd5036a080465e51a588fe17da850d0a10f720a641518cff040e336285ec0032179468667a919f8442346a850c7b905460a6413e80d3018a14740c4807d0cce4284824843f21661144221837f231217c42c190e92327334c8c8c20719f143a6029846d21d2461a8c4c0e101b230f28c3c0530e620f541fb8cd1040e33da8afccdf2273081c66350a185460a64680ccfb040e3352558c669010e092c00e8ab0998733ec674834b0cd619a40748ca106f632766228277193309448634ab18cd619a40438247049603540da8ab0991f132c0904c67a11e025262fc01f01a92ac6074827a8e2f19a4043829f049600ac333847f08851a5e23c86230c36021c373829f007716842fd4003819e034438b803b01b2000c61990b30bee46fa212d0b3188d0c4668c8c3f0a3a46aa058cced187614748c440038076038406f8c951a0200ec06f80d9186a42cc6508003204e324c8ce8cab0b9e199c3348c9b01620cd41c18ac7193a109c22e8ab0816300ec06f80d9186a42cc6508003204e324c8ce8cab0b9e038464a80b10e2e434c0648c9b234a0cd4652819918a203cc2128311191d1096029803303561a5c11d403b80061c5c06880cf0cce471401d8c812092165c8df4239866a054a01dc03b238a1c5c001902721a605ec06880cf00a6199c3348c5f0336066411c8c991986319c824842522721b1c3d986b1214202da89cc14f02a203cc19a8c609987326462f8199033600ec8e280d10cce19a489c8cc3213e4124850d0d522c60cd45658ac70bd6461a84fcc9f21d605bc88a4cc3a272326406780d10006471462f819b0472) (ReplayFast.packedGroup 6 0x2c4019890b1a6e119419a846b085620a48508d48a2d7136446348298cd220ac414800308ca45ac69e918b19ba0be4513516b869619a48b5837b1545464e1a5866919f2327c1bd919186de2a8a69ec6230c360a642fd8c370b4134de233854d194204d469e490b806602c40018667121634dc8968d2d13461204632854b09b245fe0978d3c9a6f242c0588d471a9245fc1518597231a33e41108d369a93199c0018d470a9634e48c584d9025e35228c6c2950bed45fe33380b10006351c2a584cb00660a2419a8cd706b6462c8cc829922fd462e69c89a318dd0d6e0c3807d06b545fe6a380030cd217dc69c8061134630dc637915f85f21ffa6a3c481090a34e2485c033051201f40c38053016e1acc3d187310162000c333890b225a2ac42a584cb19d646fc1eb4ceb87f6153469e4ab188ee02c2485cab11216350c672c2a30f71242e019828900fa061c02980b70d661e8c39886b10f661bac36380b10006199c87a8ce501a60a8c485854a95632ac46808033051201f40c38053016e1acc3d187310d621ecc37586c70162000c33390f508ee152c26583d307fa0fec2a68d4695632ac414a8ce50f72350a672c033051201f40c38053016e1acc3d187310d621ecc37586c7016243d41884ab1879e02c4311861b1562350c2428cd1853200ea558c033051201f40c38053016e1acc3d187310d621ecc37586c70162000c33390f508ee0c442a582991217132c8bf83d290630fec6a443118006014c33384770a96132c1e983d907f6160c2fd915e8067061c058807d0cce19a40198089209211f4221802b06222094373871704960a4c8c9846f22e12096044866708fa110c1c4843f08460d2c09f913719ca11bc1fb8cf1216646942458c3b02f20a64649837b02de337c1b7890a8623199c001847d0a96132c044844307120dfc01590490696014c33483110dce1c5c1258067052602dc35987a30e6245c48c9805307a60f641fb858b19a10c46333847d0112110c1bf842300a644dc18887310f461acc05b827d234a4632019c0b1000617bc418803321d611ac4d1918b21a900ce4188291030e02c403e800300a6199c05b86b30f461cc4019902719d21a6467389a3090231642a584d9025e33aa34cd027070a11dc188c00300a6199c2a584cb07a60fec412403390620a440c380b10d3200cc18880b11562335e001866719a6268c2408c570a9613640978cd69563000c3338ab101a6152c8c889a309b2081c8d3ccfd025e316a558c0032322120455843118522061c680807d00a602dc35987a30e62000c33383850622332462180d30a96132c1e983fb2313153466b4c43810e19a412581b5042632b2188c38500a602dc35987a30e62000c33391888067021c03e8053016e02c400186690526283462082470496093400e81a7062230dc0198d2c986f12041acc0ef01a900ce35887b30d161abc3d886a300fa014c65d8c4300660d62188c07d00a602dc35887b30d161abc3d886a3186e00cc1008cd518720e141884c378d621ecc34586af0f621a8c03e8053197a30dc1c2803106230c4404a4699852201f40c38053016e1acc3d187310006199c6748cc7234e339c4d184810d3231628d3c00300a6199c1c291898b160f64265918788ee152a418c0b10bde33c404386e719ba451c41846998a9603cc17c84cb0d3145fe1fd915f8a9a35228a3ccf1010e1b9c66e820122fd17be24285ef21430a8c2fb45ef8cce000c242854b06e234a42f790a113461364661910799d604bc62c50a1891a1a5c673448d879e119c2464d2985060a3466445ef80060dc40c3807d00a602dc35987a30e6217bc8c98667090a152c265818700fa268c6618cc706b63162661c29f156117be3338003090a152c26580530bde0e141ec83d30b060fec2fd829f104b153467545ef879e123634b8ce886e31214881435b81e60be434c40b1a14202c41ad8371084a34642f78cc2884b109403e8187066a1232212c0d9084912366a5828b0cce4124699846f0112014c05b86af0f621a8c2468cff216611cc29d8c46891b199c8248d291a9634cc237828b00a602dc35987a30e621b7c2468824a1d30a5462f48259a960a2c699846f0006014c311861b0cd233642d281ad0b1607c441283d705f2132c0928c6886e302c41ad8ced01121b9c66c90e906e134a633390491a660fdc8108d28a1d3000c1498c5e86b702c41ad80df1949430e2c28ad2a17b33646a586230c3619a469985a5215b162c5694c418526430a1add0a1016234fc1ad8d191882330e66c8005219234240998ca4988302c42f7c371084f000c856435ba14202c46a5835b204e44b4676435ba14202c46a5846b00fa061c0298291016e1ac43d986eb19b20d6c67685cf066a06b411d435b816233648508d4b08d601f40c38053052202dc1ad8371840e33fa1adc0870d621ecc34586af0f621a8c058807d00a619a414990c3048e092c623824d034e00c41acd1a7012a109c188c147001902c6850800306e202c41ad83590bde036418882a118be00122f7c0b121420dc41ad83590dfe0a2c0449183031201f40298667016e1abc3d886a30bde001467a8c41062114ee128853a8bdf0dc41ad848d852a330a1acc18900fa0cd4246829523120224333848d01a6110c1c4837f00560a54144822d2092460c029866b0cd2)) (q (ReplayFast.packedGroup 6 0x352c67684251a7e1a661c28434850b061c47f41438d661e8c39890270d3233a2070c1870312346201dc0030cd242ac019866700760384232910322c6050c65440e1807600cc00180e11a32326c23b91030286344c4d1917a81c300ec07780330006199c0c480e122061bfc0a18d1300c2412468a837101aa0a4c14243718cce021c8c7889482871bfc66786670c46186c1e7858b0b4a2b6a070c03b199e01f4029847308ea11e468a8d1300ce1bfc1c2858b016e1acc3d1873107aa0ff468d403b8066000c333803b01c20dc40a1828b2092268c86a8d49224e0be453a85eb14dd0a2e3338465006604fc8758089087e42cc810854d091605e4690909f1a62100448a41438cce11940018033027e19a41e7846f21d6022421f8c5f204215342458293121643e455540e18cce03848c18d4b08de11ac8dc828a81c31194881403b81c211dc0c3807d00a6000c1b88067016e1acc3d1873100762b540a1403b8cce000c2a584cb00a635242a688310075038601980030cce19a407091031562336466e867901de2b2c44d889d01aa0cd486d4ab1830e01f402980e12206019c05b86b50f221dac01986670cd22ac41e7904919a2340419a8ac722762b2a680c0610006340467680ef0a7934060c380332395249e0b7892699a3061c03e8053016e1ac43d9873d0dd61b1c01986670cd2451c84d80ef066a06b487a842f1046054411a8445012605b412680ad18952ac601986670c46186c2d2828b1562162c56dcbc9179e17945e540e188f2019c56d847501c12b6e01986670c46186c1e785a515b6336466e8cbb8cf2347c5e74adb830e01f402980b70d661e8c36f80d3018e00cc33386691562162c5628bcf066a0d5433c8ced21c207c2558c0330cce19a46a5914711c70cd4414c677159514f6043829301a90f5e044843e8517199c311861b1a6634e42d28679179e2f542f18bd8850b43f467140e18066199c3348d3319a634e433c8acb066a339c50682011975035e6638c41187102c666e85891a9d00ee1e783d307ae0dfc1c28d2b2212350a019c003016200cc01d80d701be038406c8c9b192a30d414b808308ee2b6a01dc03b0162000c0a1c0630a9a050c4d188c68287327c09a8d30807702c4019814300760a140028d17026a326a142c003006643148d0403b82862ac401980b100fa014c01d86ff08de2b5414287310f461acc05b817d192a081c648403b81622ac4019803b07f6345c13ec2a50bed00ee55883cf028600ec29e84670cce00cc09f866b04fa0314152829f19ea345467190b3087e30fc13b81791936122c0b7825111c509f61e7828a8077188c30d827d007514f61e780b1156200cc311861b0a7a0fec68b82a5007514f60a183cf0162199c0018ab10a96132c03e80530a7a02dc35987a30e620f4c1bf83851a56340229ec03302fa0a2c1528c9a8517188c30d803a82870f3c33380b100062ac42a5803300fa014c334814321d20a548c686ff21d614f414588ff016e20a48e348ff8cd205f41b58c9a90530e1414a805f0996000c02986b30f461cc41ec858303ea008c07788e08a7b409c33488fe82870f3c5588033016201f40018053028e1bfc2378cd115aa1cc43d186b3016e05f40a18ca119360a5c62f414380660f3c55881470dfe11bc03e800319a2014c0588ad50e621e8c35980b70286052c0be872d0f621a8c09f8669084620a429e808b0062025c214817912052b5623783cf0cce000c2a584cb00a62b541bf83851a56442467583d69a57199c693c0890885334613e828b051e019c663808701de2b6e84c80d495ab11bc33380030a96132c02983d307b20fec2c5918892bf257c56f85e715b5257e33490f115a90a16142828f199123fe1b58ce2806702c400186690066035c06f80e101b2325429e8335186a020c47f847711c244546508c9f192201844d18d3d18a232ac484c2f9120b173c51348ff8066037c06c8c350106038464a853d066a035c0018ab111c242cc41448e180be0a5406a4829879e188c30d8669028e16946508cab1922173c856453d9926310461a41478c46186c66840338162000c333866b0cd200cc11683351052108c824847d028e14f447090e919f2445485091930116094484d85eb04ee259a470c0890cce02c423e84432092000c00f822d027e19ac33488ff1a7a33e488a808b04a209dc64f817902de238247fc66708fa4124211813f0c46186c334909b0b4a4454045909f02f2241449589088a7b051c058882900660cd4237853d055e0a8c8d242af8112199c23e84430712007c001843f066a08b41a5866b0cd234f4859854d091609dc1bd88ff12162ab44af82af1529242e1fd83f71a4d23fe09f81790cd233dc61e8c9507ee23fa29ec0890cce02c423e8443071210fc09f86691a56115429e83f7091632ac0bc88fe828f199c0588003105211f42a584cb0112110c1c4837f087e111482480330512061c03e8053016e1abc35987b10f461a8c398890b1a4200d40a38cd721d233e488a82510131051e41480890cce02c423e844307124124001837f0a96132c019828900fa061c02980b70d5e1ec435987a30e62242c69080350d621ecc34586a3035a00340a391349217014c1e983fb07ee153469348298162000c333890b08ca152c69b88291a5a268c26c917f18c9165e15185969053) (ReplayFast.packedGroup 6 0x322c62f915886b3034c0018c5f1076031c00186670cd24604145c0050232322c63a919522b1054e2e78c58828733c42c58cc680e70a3466340698cce19a40428003230100ee04291808067062c0c78c69214a321a005cccf0dfe199c311861b0b4a344c2c58bc8800b01a401d800b006601cc362800501e2081c8934073828600ce005803b0066199c334807302a603c41458335158e2b2c2f5837b19560abe1b78a9c8517002c0a991830cce458c37f8d19209211bc14541538016054c15184650bed054e00584650006018c3338153112a32cc68c8d130a96138c8b5415382a601cc0058465006604fc333846708da0abc68c8d15193602248599021087e15342458179187e242c0b78914855f002c2368467007600cc19a8359055e34da1acc22d0cce19ac3348d3f216609dc623825112c1054e01d882919e905468bc8a3680e7002c01d80330cce01cc8c180f102a211bc235815305160dec8b490491a2a0dbc51b41538cce1a320a8ccf1010e1b9c1038cdc81e3435c6814073801600ec001807319c603c489b842308d217bc67640f188da12344128cec80e71194661400b807603c40058151000a01ca0a8c143001703c401d803300fa000c029866710420d64813909d016e1ac43d986c70dd61cf434b889b084a054437f8d13209234541b885cf086a10cc004800b088a053c11b816d049a094461f80e901590546555909d104201f43338669066a2b1c411815302a2001c079816d046a0934128824f222a23fc8c288e30b9e20c44d18d2c884b226c34b882100fa014c078803b06b2409c84e80b70d621ecc39e86af0f621a8c0198667084a1bfc34c8d15011242cc239853b187d109644d8697104201f402980f100760d64813909d016e1acc3d187310d621ecc39e86eb0d8e00cc00186670cd20cd45638acb1046054c0a88009000e05b411a824d04a2093c44e88ff11c617a421283d90996152a47fcc4b21f6331244ec6690cce00cc19a8823159601f4060847708e610948dd8679014e012c662489b86b2409c6718895807620a6019917906f628da34bc82100fa014c078803b06b2409c84e80b70d621ecc37586c70d2e467c151805f006601f400186670cd20cd44118153000e08d4128847901aa03a41108c488d2f409c8d4435981e2225444d8697006620a466e8cd706b2336244dc69701e20f3c44d889d066a225244ec61b0c46169401d80330cce19a45638acb158a17a48b8489b81e2225401986970c36188c1e785a5104201f40298067016e1acc3d1873101e2199c4148cdd198e226c56a8cbb19b1226e0698c429053081c0784697904203c401d882923361a5a44ac207199d20a623c80f10076225489c4821830e05f464d4697806601f402986670cd202dc35887b30d8e1bac1038ccf066a208c0a98151000e05b411a824d04a2093c61c90fb195903c601d80f10d2e00148cb8cc88d2f03c40a1c003218903c601d803300fa014c67a818701e2340c14880b70d621ecc36386eb0e7a050c67c889d0d2e409c8b78cde8d2f11d467a8d030066226c67f83598cf2199c5ea86230c362f642f1859d179d050e01d8cf5030e01f402980f11a060a4405b86b30f461cc435887b30e7a00cc34b902719be0d640a183fb084a153467e46979a06208423b8ad481e311e4850803b08f233d40c3803300fa000c02986670cd234a405b86b10f661b1c0788cf91986226c816882919fd03c601d8cf5030e00cc03e83cf0d2e337c816835902a605441fd83f701e205b467e8cf7009a131c088489d8cce432a039c20700e5226e00186670a96138c26c91a6912b000c6614821879e186c31185a50cce33d46648d0319fe10c633c858b179d0d6603e80530076466c05b86b30f461cc435887b30d8e08b401980030cce19a4816882102a603c400480f307a6323c62d42858cce2f645e885e91795050e67a88e31a0500ee01980030cce00ec02f9027052a050c2328285086217dc1ac86ff01de035444e85eb11290d668c180330006199c3348831066a0a2c4118c36850b119414a83cf18be440c875414380760a54001828500760a54001866906d6050c01d8295204e017c0198003155617dc47f889b06b22ac247fc6ff01de317c47f80d486b3199c33483589563199c6788ce30cf203bc44e80d4955711dc23c823906222aac4718830955711d468948e38cce19a419a867915950c4623c84751a7108e623a8ce6828700ec14a80030cd20dac01d8295204e00cc03e800300a6238c8819129016e1ac435987b30f461cf43988ab1155608e421290e9028633ac1c2869906212aae03e80530076409c14a88e3220644a405b805f0066000c333866915560d6619a882306b1238e01d902700fa014c4718479225202dc56d84771a312b6e35887b30e7a11e401d902708ee1092471c03b052a409c019807d0006014c23c9129016e1ac43d9873d11c62ac667186ff18be1a6468a48e380fa014c05b80330cce19a44718aab8d6a1e443b580332396451a47fc3711a29226e14a902700be00cc00186670cd220c42a58d4921d2226c19a8ac71046173c61b8d2c9137339c27184d9220d20c633386691a6633b46a59049066a46b469f42398d661e8c39886b10f661cf4363803b204e00cc03e800300a6199c212854b099643a41e98143001208e2212c03300fa)))) (q (q (q (ReplayFast.packedGroup 6 0x337c61d8c9319da05bc1b7851d1219026600186670cd2305460c8c0d20520cd4157406f8b4217c2033c03d00b642d2006c50b00dd001633480050186033c0bd800d18fa320c63a808100ae0a3441d91bd191628346208247049611ac6398c33049a005401b80670016036c638406780063024223902318fd00360338005001a02f4046406780ce003400191431849019e41d8067001a001406780c30c46186c33480d701322834620824b02f200ac0a1807d0006199c6098c07185e30346088c0300ae0be4235803702de036c47b90f7085223ca04cc00501ae20ec5038098828f05bc47841438b3a409206bc83b001a001405e819906e202c205ac6670cd2035c19a80b51062238c4808359195502d6334851d016a329462385cf02de240a06bccf11876324c4938cec8163000c6179029185230344718c15188205e403bc927180501a605e80c9000642c460a400d800a00340018a07183d003630d800501a2051c31185a5001a33546a1910902d603440a38d432212186c31185a50cce066469f867923562f3c19a814919d224c46208178801b001406881470c36188c2d290e300fa033c061866900d20e9c058822d141a3104123824b02f209340d38143084a334c62b8c9101ae32b41c280f302de00dc06d800d00ee0252212c2f90a69050e0a190bb223a050e3338669144a29b40a488f48163186c31185a50cd202c40a18cd3198e336c19a85cf21850e9e30d86230b4a199c3348cdd18de34e417c8d4f0b12289453690f9029231040bc88f482d7319417c8a81150e1794541414385f2109c19a8c58816319a40a180a7866a241204cc003182a0cd41d34069800a03440a380cf018619a40cc8099016201a40b58cec800b00140018425183d00163348005010e0a4c125801d085a029a11cc239221617a42f18a90885b03bc23a80d4884b00140438669052601a6034824a8473199c5368a81085229320a6c68317b1029e3348005010e0a4c125801d014e052e077811d88ee0352053c83b0cd20014043829304960264034c0eb00d1026630d86230b4a000c3338c13185e308c8148431185101de34786a680d30074019c01500d9002e8478098800b188c30d866900d200148de8187030a038468a8ccf19c61bfc63089a30b9e1694689800b0b16052c569400580ee31f40c58033000a313203bc187030a0384630800593460012034d0d3000601dc41d91bd047210cc0308069183e03ac8a0408d8006307c030914080d301a43338669066a023466a8c651a86015c0d680f305f228b451386790bd234fc0f884810a961b84265876d0d7e0472046c069079e0cd41d380eb011a109417c912d18dd023619a86670cd21ff43ff8a21144e10ac28e81530b9e10b40798cdd1a96351c0d6854b09960d6c08e86bd0d761e443d186930dde1b240068235029a00bc046824d02da029c6254433800610cc21ac955183d10ce30d883b0c46169411c91bd00ee19a419a843319aa31946a1910905f22892219c239107646f419a807701620e9c23b80eb00b6199c30d86250a9613ac2858074884f19a417c8c6318de054c8564425a25a33721d3c0030cd2304c6038909185d08e641d91bd00ee01a40018667182a338c6748cc718b233c402d80eb05f211ac0a183cf047212042a584cb06b6105464980db219a30ea11cc66719da473c33c8a74828733c4311861b19ce16940a18675150d01de03b883b047246f21b8c41521dd0d660b78c4a847308e4075805d132902c619a86690162173c56f8679217902c630d86230b4a34e46a5851d0cce19a419a88e301622b1211cc0030cce188c30d86691826307c6128c2f066a173c5639029134616948568c2282d733c4311861b19ce16940a191b080ef33a441d8cf108d6331c02b8003182a03ac63b805d00d2434c649807702d602dc06d90b1187505ae678846b198e015c33386b30f461cc40b589a30a96339c265838502860f620b5c6b50f221dac678846b2366338a03bccf10c46186c11c847708ea050c67685a5236101ce021807680d301a41448287199d01a60398ce2800b12140a3400382d6001400190d0800b01a4002842702d50c4623284670b2e344a0a9c15318dd0bee67d8cdf0b9e340a17bc2f90239001600291b482d7000c3338669007605ac0028c79000a0884644428ba336427466f416b800a000c333866902d600ec63e416b9076000c0b59027052a20e41b8416b8622001400186670cd20bdc14580892092110c640802902d50bde41d80670622001400180530cce19a41ac854b09960a2c2118089087e110c222802b00520dfc1c4907d18fe322c63a9105006a0fdc23783d90e5a1cbc39987b10f661db4394868b0dc20e9c1d289cf000a04642aa805321a631dc0d69133001a083c10082fb05ee126c87f428b800620ec41c828a86b3186c41d8623079e16940338311000a000c029866700660d642118089088600a41bf838920fa31fc6458c87220a0fdc237867907aa22f439887a30d6602dc06c90b318650d6641d8311000620e430d8623079e16940028003191631d4643835901de19e42c58087052622ec06a4359800a46f2188c0050232000c0698359204e109418882390b9e317c23a8d2c884b034c066883b204e0dc43338669018e000c0b5802703ea188c30d83cf0b350dc600281190006) (ReplayFast.packedGroup 6 0x34b42cd8d4103ea161400a81b3204632f42bd8d230ad22b32046c00500de20ec046829500be188c30d91c3016303ac20a80710022005c61b8547203d02368138003185e44b460a403381d6017c01981f280df001481390d300be000c33380e100de307c68a8ce31936346407584690a3a20ec37f91290b9e224c0468d130d321cf43d986b1016e036c8588c3e80df02c469f883b1a8619e4002902719d232840018c250cd601bc8538c4502f209e465e816f04a623aa058c005107602c40758295204e017c311861b00de05e405a83cf0b3600cc0fa406f81d6433a006c4830b2d00160068c75000a01bc63c40a7810e406a037c20919110036006800500de333a03bc05b008201c2037ccf50412346a034c5e3179d003603480051a52061c03e866906f6003406180cf00de335467d8d431942015c1b780e3023a34fc0cc8c6522e60be450b8a43066a17ac2f28ce923460aca037c00d019e030c002837b00d219a4037819900ee091c0d18265014e32448958c94814f09340a88d29030e01f4053836f01c645cc21580d701e2315c02a85ff056503c68b98057056617940fe8a4305f2315206bccdd03fa3312053ccc91a0645541b982f680ef0dec694866900ee035c6488c931956314417c80a681af05440c3807d06de038c8b9842b02a6015405b86b50f221c8c06b85cf06b2331a06bc18719ba33c417c835680ef19a417d902d211501be002837b00d2035c03b8cc9192a03c46818cff00ae05aa006c00506f601a4694818700fa000c0378c2519aa33ec6a18ca100ae0dbc071800d010e07c4045823b0dba1e4435a9085016d07c667d8ca101c601f4622817902de244c48785eb0d2104766508d43030e01f43338669230619e405b8afd15521abc0a4841c801b33ec650836f0006309402d837b054e33a42188335010600f4072811d001901be002837b00d201bc0f88077046a0abc001806718190d6617c82f78cea290a157c0871a52061c03e800306de038c1578cdd1826449c11d86dd0f221ad405b805521c6268c62b42af81c60dbc043818700fa015c157846b016e1abc3d886d70476061c03e80e300ae11ac05b86b30f461cc4001866708ee152c265835b180e268c86e8c22855f015c071836f010e061c03e80030cce30bc23b854b099608ec36d86dd0f461e4435d86b5016e119c8c580f305ed08ee072803d00b606940b6843f015108d62998d29030e01f433381790346034c2a584cb046a32446559169186a015c06e80b706b61acc62887a313461cc486e8c9e846b061c03e836f01c608ec61c816f0f9608d211dc18700fa015c11a816f189611ac1ad80b718621acc88087a3070a162c39883d8846b199c1574077800a0dec034807700ce000c3338c2f181a40a4614836f0cf22bf203bc1a3019602fc0bc8995000630bc6068077185107c61bd8d29199232540788d0300ae05ac67f842500ae061c03e8667187a036c05b86b30f461cc40d180d30a96132c1ad8c5b1346437a0d1c0870cd619a4860824682d734a40c3807d0cce147433c8afd034614e405b8a790ed501be002837b00d20a9c03780d7028e016c0b5808301ca04720b5c00500d20dec037866b0cd209dc0bc81f1046a00141bd8d2902d507c66948cc700ae0d620a3c0030cd230bc60a8c0d0b9e0cd48c8406f99be44b46814069800a01a4043829f0cd2092c0da801d002a188c30d806f017a03442fd81f10476051a0f8c01d002a000c311861b04763062037c66b010e0a7c3348247049606d413d801d002a01bc85a8147800644c4609406f80063064072915280d300140348cd5223633ea034c06f01a2033c2fd80bd01920014311861b06f6035c0cc814700d20cd40f8803d0477269c2d041f1800619a46098c19181a301c1b782f9142d051e002837b00de034406785fb01ae06640a885831a52061c03e866b0cd209dc0bc83a7066a051c0f882359922326461c41f180ae06b411a81f104120be46364235835a015c37086df0eda1e8c35b86ed047608d42158251229602da0a3c669199232548aa814718790e9e66f8cc7041233ba037c005074e33a419a8003184a016c67d837b19420dbc21880e5007a003424280710c46186c20a806e801b199c3348a9d1552000c612805b1a7e14dc54d800d0a9d10c66748cfb0cd619a464e43a7800a34a40c3807d0006199c334837b074e304c6638cc91922016c076833506de038c40e8aa3153a10a42158a97016e1abc3d8848b0dae06940b790cd18710e9e002837b08f234a433380d70a96132c0b583a7066a10c40338432887f122c03844338a9a000c3338669181a309c888836f15462a74214842b152e0d6c22e848b180e308454a89a307e6308a218c0051a520dec0b584258006019c60c43a78006019c60a416b80ae061c03e866b0cd209dc0bc8359066a06b41d3816b084a30d412880dd12c608d421586e8884b109419a816b0cd619a41b790c7154632bc2148041152e109e8118462884b000c3348c0d1932300a1d3c003228a30621b8c0ed13290d660c3807d0cce337c61d8c9302de03741b782af834a243c48686dd08562af20a1c6b5016d035e002837b0132019c335866904ee05e406b8335028605ac28e8ca51932311a0b5c6670cd22a744b0836f04a230d20a1c6670cd2325461e8cff02de147448040d78cce)) (q (ReplayFast.packedGroup 6 0x162c73c4753807a02a22fac29908f217d23a3c5490e8312ac2134527832203f40b143a78a4e0e9a39fc04f03c60784015810b07951cf606080bf0bed1cee0c8811e8e7312ac29f842681ff058c0b380ff084d1cc615e80d30925107e20f807489bb1374091472d8a36152a1c9c393072218ba395c07f05121cfa394c47507d11b0e13786c28e4f008408f472580ba065c06a4723804e043a388c199023d1c2e14c82be8dff004481946fd882a01c237cc35f01a9052e14b819b02951ba60cd86e88deb044408b80f905dd1bbe28384a307651bb61c083d28dd70e2c1e446e9854a40e2373c19b0a951b861648336846f038c0b78251046d1b7e23a83648dbb0e1c1e246db80560f1a36ac6310cdd079e01381e68da7413c0ef46cd817a0daa364c46b0e011b1e23a80688d87117c05546bf8b0212321c6c0e908ba02aa11bc0950d5608da1c5c38d071618ba138c2710cdd1af616e82fd0d771c3438046b7808240ca005c07b0015139e27384e88d6b01fc5f446b380964112358c669209910b6030842c8d5f000c81446658c62199211bc07f046d053e03e814e87ab01641ea409580f602521e9c05907a50f6602c83d8885f0204217409780f6025a04dc07b013501b6318806c8d4f1ea43ce46998f521e0234bc7a90eb51a4e3d487108d231ea43ba468f8f6a1bd2346c7b50d991a2e3d891b68cc71ec439d465f8e4e1c2a307c7270df917be39386d48bd71c9c36145978ede1da22c0c76f0ebd15fe3b787528afb1dbc3a3457b8ede1b4a2bcc7970f1514ee3cb87828a731e5c39c45358f2e1dda235c7b708d514c63db87848a5f1edc3be452d8e4a1caa295c76d0f2513263c886dc89371e84307448d8f3e183a235c7990c1d07ce02f81f28887193483b4441810e415a21dc089087502be04180ae8157020c055443f8c6615ea21ec089087910d6044844083ef017c0fb41f580be07d2125c0870495090e0438242848b021c1224247810e091a124c08704910d0e33483428867199c29644318cce14ba215c6670a61109e333852a87d301841f4411f80ba047a092c05d024901d602d80748153020c05440ad810602b2091c05d0245048602e8120884b18cc2bc441d8c6616021f7c6330af90fb6319857e87d718d4264407180b601c2177c63705dd0f9e3188662869319a41a443458cd20d121a0c66906810e9e042901282cb02140b24163810a058a0b4c08502d10dce03083ea86e301841f6436580c20f9a006c42300190d6e001912486b3193483343578c6e410a188c38f207d07ee02f81fa85f7000c61742f7800630a2159c003184d0abe0018c24854f000c611428580063082132c003183908ee0018c188473000c60a42358006304a0f8c003182106860018c0c82d7000c60341538006300a0a8c0031811051e0018c1e823b000c61640f18e0e03863cb86f880df1764337406d8a1e193c32f406980c20fba006c00522a2001414b866906d603440068c4102f217dc362836500d2035c08c4069800a0a5c334836b01a217dc1b286c50cce01a400282970cd20dac068800d0bee1b14061806f002a3104506819b032e4324001902901c20d9411c80f118ea313417a8c7a801b01b4006811d000a432414b866906d6065c3338a6f028e00f40cd9099212e01c420f854e828f000c6038c1d05ea304a08ec06d0232001414b866906d6065c0cd90c90342147465281291a1100360368005052e19a41b5819b140e000c814800c80db001486482970cd20dac068806d0b9e17dc4c440f18a3a336468481ff197d035e33380d701e2052449b892b126503c6334895e81af2f5414285e7179102d6392874080d30a142f2806880db331c670820d19dd00360018c0d0232199c0bc8c0302de248a002c005001a01b405a80d681c319ac21340d786ee02140018c1f1832307406b86e7040a304a05bc07b01ba095401b809480db001400180b7001a01b4813837b000a02d406bc003183230341b78003182a3064335915d01ee300c13b907d04a206544b98677185102de05a8c1e80db0014006837b00da02d607b8a0720f901b60018c13183244c41768326801b003402f8005027e04640f98015004e41f405e806d001a409c0018c25182a20ec2e78c2e813300a41e5406f8cd2273a006c00d000610d2006c00512aa003202bc05b1329003609f8119214a021400186670cd2304c6128c0d180e015c146808103020be441d8c2f08d6173c60a9161141a3104149824b049a3044601802701b600dc005907d0852065453a8679185100160068005000630248ab8762800b00340029027107646f2006c005204e434c02f800300de026460f8d1519c6003437f85cf01da43b437f8cf50006307c311861b082a346c2cd8d130bfa444a006ccf51936038c0be8003183e409c14582a3001a0c446898059070a02dc35987a30e6211e42fd85831a360f541fa90871a210266037837b000a409c0018099184a3284218803d00be44ba058c1b303c50266002806f06f6026402f83708133409c0018c190132051c046c2a3090a17da037c005204e017c00186130c46186c335829500de20ec0468c1f1a2a338c37f85cf0162344c2cd8d1b03ea161400a81b3204632dc2bd8d110ad22f72046c83b00de001414a902700be000c30986230c3619ac334808d184a33a46a183350162) (ReplayFast.packedGroup 6 0xfcc7094cb7995a32dc030805b198e32be6578e18998f018402d8cc71c160ffc70e4cc780b60fcc1fc8e12996f32b465b8cc707e2116c661866e998f0334064806100ba189430d866709d6152a662c5390815330e00f800f0c6a18cc1e44cb780b6018470d8e2507f238aa656c3f100c2016c00f800f196e153417b8e1b1c560fd46564cbf8072094400545a3898e168a656ccad1c21168e2d18875898e32f2430c00d055d21264248861073e21d265bccb707ee100c030854d200532f600f800f079217641e24cad898e32b265bc00307e2007c0078cb7098e0f241e28cbb8c6601ba65bc05d196d327664e8eda996f153476e81271e5932ce6fd83f51be132be70783f51c4d32b61e483c50bb2168a0d8c403200106be0d881af08d532ae38381e9044d32a62ac843e994b18a430e84ea98e331c46e745a38036003c4d381148b3f168c30e859e99430fec7ea4c9f9d8e049c78e4c9d824e3caa612c64b092e309425f4c9b8bb619ba64cc05f00ba325609781351d2131663268c58992713347504c919e7a084c7bb4c7d8c9e31f2364c6c905b9323e0fe82011bd132267568db9024e3c32643ceb9024e3c5263fc2c7039a154c4188649216d31f6030805d094613aa63ccd690262366a639c1271e4531c60fe8dea98df1c0c16f4c6d841236ba634cd9704123662632c20f04423c42389c25f057116062c0871298c745dc3848c618afe21ea62fca6d22ed1e862ed81d90f420bba62dc5db08393166030805f18af15642d04c5587d60452622c03d1889314678c82071e2d313606080bf0bf510ee1c4843a989706fc4724c49872e18ba623c0f9002a0b440874c4581ca01c247bc50b11ee405201dc03b02f11d9e2bc87668acf1c0432f846b0f5e159c32d4175812605d2621c6690cdd1b1e3638420988300fc3ca4c3f8742130c3a887550a6a197c2b8860b05c130f61d086078aaa15aa302c6050c0e29e261dc6c5054a17ca61cc179186f01140554c358ab21092619c57d0ef130c62f185570ba130be1d583bb005905d60ba906f098102660098098985b01240574c299f9e37f41fb8fd68f47370c7c083f71f0515b62aa856d0f461dea613c083010e176c0ec8278984b1d2c3ab84d29847072c2b94c218a1e262260fc64d20d930760628c198046239260ac50d1311304e19c80c501860dac1bc448d891a30462bf84ba955315fc246433995520ce4606c68311af19f446b4c098a220faa603c56d180714d43834be9858e0b7a56fc5010cb51bfe05c86fe95b70aa41a5837a95ab15542b64ad386d60dea566c0c501860224565c36b00092b1e05c80c505792aa650b8aa8958b08bc2e94abd8852147a558c5091557193c8334a4d811202145264aa980420044192810e9347192c838487b892e13dc25e4339905e1c9c19c8a170fae052444c8819011202144d184310856223c2998495094a21ec551c64b023613dc54ec4d320ca12f253cc4bd14df0b7c536c65f0ea92936252842a946f0bb41964a17810602140bc43398606285c19c81c7221a0bb43fb4339942e0ce4062802311ca02e40418011010e02148198a371c763bc47418eef1b0a09441ba81271dd528de0438085118a08bc6c382011de5285e50b88188673206416587e50672285e1aa88de91530be46b382011d050ce605c80830022021c04283390e361a4450b827704e6176c0e388a911a22314513c555144316fc2b64a1786ea3a1c8198eed024e3632393c0c30e4d28362bc871c939f072c41849a78c6e19ba4d1c089010a12ac21549958d760bfa34fc69f0979262632783e692c710a47ec4961809202aa4afc1c1038618ba49bc07f04fe45f211bc039046d24ce04084690d1524c606e80e31aa524ae02280e704c202aa493c193067e058a22bc4570cdd248e149824484870a4c12f81b50485087610e8deb04163df210ec21f040a08746e7490f8cfa243a48ac5c10b762d02487c68317ed241634189048b5f16bc2da85a916752436341867d169d242e484890b0cfe1a04588490b98021a1c58a49098d0619f4482c685162523de02e88f6920712ac3c248678aaa15c2424c90310920e84433490387460e7442849018c9e23fe286906691ef018427648f59dc23b8c2c38eb691e7147421748f180960452471c087053a035245ec1ab04a62c0245ac19101fa048244ec48106e11ed623d87b4913709bc161c0e701550aee16180bf0575225644a85c90b7e280a44aca110b862802449c14b06f920c62a9856c905314bc3b84825895610ca08bc0f702c5044e08b80130225208631890670c3619ba40ec62908490ece25283b28ffb0a741b447cb8a8210f23dbc4a507d51ed61c783e88f67199c33743cd8aba074c21f43c38786005c1e647b181d202aa3d4d0670c3a10fa3d1c65f05b91e8631583ec8f3f14fc2a7479d917a19fc45a4799859e0d1a3cbc74d0ee615ac30484ba8f270ef41f64791a0ea45da3c5c5e50ba91e160ae84328f070edc82a47818aba00b23bec07d01021d7c24c87650e9e12f23bbc55d0ab600b23bac4a5084d1dbe307825a8edb0b2419d476b836a09123b4c08100fe1d8e2aa85d68ebf1264292440f8026077a0c7c387081e0d920c6c0490151062e176804b03c906260c581850311062e0c58e87031a3c0a0c5c18b030e063c74541898312061c76b475b9cfe))) (q (q (ReplayFast.packedGroup 6 0x3f607e873a8aa303a4361416780fa199c0408c832092320403f8c77204e31d438b8c8b0c46186c2a840cd8cce19a40b4802902ce034469381930009007e33480cb0192007c33380cd1a4e2b2a2cbc2cf068115f62848c7c874f06541d345318cd22b32225c5ff0fea01f4040807b00fe112c46086f70b4a39ec7318e430afa1f8c298871d0b2e20b419f8e770cee23522bec07b00fe020473186f30bb6099c4538e4f0ed21e342be844d0ad239f22d2c6f70fea17fc22586f3088a16943f185310da21c742cb882d0f0a1f543a185d50f3b11cc1eb478580fa01ec0b9474380fa01ec220874301a611fc23d8245048e00ac0e1843502ba10cc71e8e471c82187c2a8474387ae10f401583950f0a092237bc7f50bfe1bdc07488c10e861bcc2228c368f1f057421847438de619b4335808100f601fc2ed827104d2229c7a387690f1a15f422685691f651bde3fa85ff01d21bcc22285a50156005c2f0c473087917560ae84330c5a0d1a2d2c8c10de6020403d85db114e1bdc3b4459780fa01fc3b6444b8bfe23043fa85ff089515462c585a50f39112e37985330b2e11143f1844b0bbd14c603d807f01c2072412d444b810201ec03f878f119e112c3a187490a62183c2ea85d704b617842a88557038e1e74326906707de166c24084d9031d112e040807b08951e3e33e88d48b2f01f4040807b0bb6229c3b4878d0afa165c226852307360e8c1cf889710ee21642528c088bff1fd42ff867f11911e2e33f8687108d1dbe0ae88628bff1bcc2ff808100fe1dbc3b4878b0f1d1f660d988e48f1f1f9c2ed88ac8edf1bcc2ff87890d2219fc3f385db115a1bee2aa87fa8bff020403d807f0bfe175437bc6f70f1917fe03d807f0df617fc12c46fb810201ec37d86f78afa112a379c08100fe1bcc2ed85d910d621b43ec86f70f1621c237bc07b00fe1e3c307876e8de71bdc03d807f10d217743ef88a711461bcc3b7c2ad04b11bce040807f0de614c43c588ac8def01ec03f86f70fc223043f18769039e1dbc3c747e18bba21b237bc6f70fc2177466f886a8def01ec03f81cf04b61bdc37987050a621da4510860b0aa60b743ce86830606307c4614a2180fe01ec0e7825b14421bda3f0c7e119bf1da42aa878914431a443fdc1cd14411fd63fd87f499bb141c1f54cdb87d6336630f90668ff719fc3fd49cf8b5a273a667c29503f132ce013801303c932b60d981f6993b18ac2d04c91859e0d0a5a1c0e901592cfe1d18866966f191c31f864317f1171e2de85b10b8e2f8249bc933168a178c5a549338bce179459f4931868e097c358488b8b96172459e487f8b4e16f42dd8b428b5f2cf42d78b368ea703943a94875836a078a431c4a5086521260ca81168f83158401647bd870e1b7a2f9c34706d511060dd844080173244103800a8be317c406985f28e6b0fe46c046af893212ea2fcc52902c9168e58086f1126d0afe25a862e801708047a940038f82168c030805b0006368402d8d9f00b60fd46d340038f82168c030805b000632cc6f9400390ea1f042d1800300c2016c49982bf1c16018402d82a707e2002c6b085f90cdd002e02d8061054e060c1f880db007219bc06680cb0176018402d8051003a124c22285dd08a6091470b8ddb08d20a1c0058251057a379a15fccad0b461f0400182bf0a2614143578c9d099e22342e3888a8d5f0fc43e080030d5e17e40c1805d00b636046b180db109117e606680bb08be124a15fc8750f82168c02d801b001e045417682bf07ea080c6da42bf8f82000c02e805b057e133c6c042bf8b461f0402d8e1307e232b42d187c1000621d443185190036003c08a82e902221abc23681830196032405d801d070221fc2ee845f08a61ef412281790e7241ec1a085f90e6a0dd415f473580b6014439a86b91262036c6ad4735850233622fcc46d019a032c02d873507b2160c2c585f91c5921fe1f880cd0176124a357c0030d5e24cc33746af8a660334064806100ba016c00f801b0c4a186c333816b1a5641f427784cf0d5e21fa499c01b001e21ce31b86350229212665685a30f82000c267886310ea016c615811d0cde2124282888d0d06222a424c05b1c2600e429983f10036003c28c81150222333c176816d07de212406580bb00b6014422285dd08a6025c15e8e230d4637ac140893290c7016c318850d0a26384c08e887307420e74442806f10c533661438dd2993b017402d8d7707ea360243ac7c10b46018402f805b1b92371c1fa8dce8f833274201887500c2017477081271e611ef63de86830f81327603085a310ea017464e487587fa0fdc2d1887507ee168c1fe81271e5d330e0938ede90eb017476f45a3998632b41f8801f0036003c263887507920454176843f0c46168a445c5051115333e030805d0c5218742774cc387e2330c02d8265199d335e3aa865f05c9334608e866e87ff0fe41ff8e0a995b32b400141b183623fc42028ff2836310040d84cb787ee0ff41fd8ff6995b14cc2a74003995a32dc0018cd099ab073c1728cd3980615ca001c3f107ee0fec0018cc31a49000e1fd83fd07ee000c1f8866f19923fda668ccad196e000c1f8806119a234bc8008403199e3fc2668ccb7080a100400183f100c23fcc69a8ccf8cde332606680bb08b6124a663c45b0cdd32de1f880cd017632dc24943f39c3a) (ReplayFast.packedGroup 6 0x2f2c59884972059411624b85a71a3140968128bd50cfe2f42812d069204a29c45d0901b207e27f2812c67f174a411424b832507ce409428b8b34a0d32df433f8b80886f05741a1835d06be10da69fc6690daa34fc57dcafb20cb1a043438bd895f72bf43c7c67f15f510de720815d1a5a027c00e80d5086e15043c74d3f82b2057469f8f10a0c31a5c52e505787422c6a816c3a10b563042777c499093a2dda721c48f090e03523b3c767202d361e81682dc9223073c488886698fb3bbc63e4d47865a0dda65bc6510c5e1f062af87c08acf19042b344418736351a0e1ce4102ba1ac469683470882070a4e9cd87063e274a2a4c2c70c8a1a9a0e1c15d068e070c015834306be240c25585490856390c04f843c967f0e8c6748b3e8cc7198c35145a3996e404a2b4c27f0b45159e163830b08d612342b387a505ba15a432d46c9858e0c2c36446978c961a5a82ac32f06ad413e53684c09dd73bac380469782361a5a826cb911306296c59081cf058e0c2416e87070a6a171456a504593fe2e9453a9043970240fe163830919f540e65668b3ea05b300c43346978d2e1482814cacd10cd2aa655484c0a04b16f41d084ff1821147e214851e82b3009c0ac477188d61dc456a502387421232612c11b18494086163830905bd407e327901b864a41b20f3c04b03cd25260e68948a02715542e9425b839e096c07882e4887310e47054d3f82ba0b3c72087fd1a7e10c422cc45902f140066018ad49fef16f416383091fe7073c2b64ff1861e26da7ecc5570c92178c7d9c1ef0b1d1a5e34b84d29063130456686068ec716ac418475f88520e8c357875f0ea204fc2bc8763068d3dde1938c209e8f046c09d44b58cd234b41a3802709693cb61c98068896b00ac25a895e9e47005401381149ddb0b3c1928eec8c030ab43004a79858e126453c4f1182f2011408a4f038546312a778c7b102f13bbe23e83d69ddb1ac41774eeb8ec214824dac7611369344e1638d129dc719fc4c34d138392344a3fec3470ffa0d0a76fc3bb07dd3b7623e843c9db70e748294e878ab23a1a73fc6511cfd3b5e0da89229d1715641f74e8787c211ea17fc2c705fd39fe1f085a0936b126480b4879802a00ac1e2432186260c844da48039096200c18588789cf741242724e79855a095a73bc0c31a7d393e04280191c21391e70583409c8700740e2824101a9390604280231a59361e18e83171b0d38ee31d86410c7a2a1a712c5570bc6174a70dc0e7057928262e485b7141138461a18345010e382a707c085010e0d120acc1591a59382e16a82d7005937ae2ae81c49b8f034c06082bc98fb41241eb8c7d09dd361e1838a4099bf337c2314d85864e0f9a42ec85d102e0c240014d61871210f26a9c6330cd20b542ae862e9a97145466d4d4983920b726a3c49507d5350e251850907d535062d0859d09060d9269fc0cf0336418a510c5d9144134f631985d91885147e24e851e9a730b743acc7030eb134de1c4843495e7128c57946978d2e1d92699cc0310612bce2848af29a6300a400b810e9a5b0d1c1a1829d048934a6163830920c205ca691c04d078d3486328862e9a3f33f44334c07980e0b9268dc6210b41304660886069a330e8461e8c1198221de268bc499092e2e8a68ac3a30ebd1cce310906c8a5714ac3994b1787460e8458b4d13860e0b72688c3a30f2d34264ad811b1325340e30886150b351d8e116876294df29bc2614ce999d21de2680c9e10cfa277a42cc5570bd221623c0c41d087e0efc3c0484b8006212a67fc2c705b933f660182e499f729bc43d4cf98ca20f842724c33858e0c1416e444d889a30cc2b84cf78a2e419a67ac047015d19ce33985d098930b1c18582dc872b0e546244cf183962cfa677c495097933b617e86bb17d1244660182e2912f2444342889699d703a40544ce98afe130a488c93d0d022442673caef0d022dba671c13f104911ee328859a871f0e3c23d843c99c305245e9451f8a6e147a66fc4731a4d32de3c486910c0d322e07b810e8e3f1c7c19d4c83990219fc33e8b9699032e643418b9a98fb034408f4c778526092a63ac0270052092c0698d269597033c0688aca98cb00a400b811498a3005c0f24c378c52166a5c4c4ad00592bce32784e48dc341d43704acd8afe1de2565c24b0056349a551c6290c3a1392510c3b51869279e3d387030e9a0b7c4eac60d097924ce2ac88cc922b41a426048c991922e42489c0ef05812336326859a9193179c5c448c38bca17a45a048c18bca17a45c548ada06e18ba257c02d05ae12bc317475f8932228c3af48a799ae1302451d0690975225e33e891290ef184433748718a7a0dea436c86d15ea19fc579486d8d021a1c5cc486b8bc62e3a434c9eb0cfe279a42cc3d10b19175e35387890bad1f763ee868122d9211e4998b468fbb1f74586482d860a2fa23f3c30b17d11f8e1df87e183b60fb23efc7df0cfe19f45fd47dfa2ce2ffa3eac7d50cfe1a0c46d47d591a619f4466478d8f1a19fc34389d48f1b284c34089d08ed319f43418a128e871bdc39dc67f0d062852395ccd709851c762de8c3c8e2f06ec14d824a8def284c33e8a108de70a7c2fb423784fe08da368c1870e551b0e6328c508d6b18ac1a141b1996e06c22ffc5a9122917e624b8aa28bab0a2435a41bd837a07da2d2c1950bf1)) (q (ReplayFast.packedGroup 6 0x271221cc4a508b1070e507866902b218d43378b7b0bbe1a5c28985050a22217435f82c5087226ac18181c317a62a2c5ff8bbb0c8a228c3ac82de8387070c59949ab942e0df41bc829706be390a0e1c9ab0f2e2bac33f89af0aaa3fcc16f85bd0e02070c5df49ab973e2d4235fc6970a26141421b86bf13562f4c5458bff1776073c32282c7061234e445146bf8a22144c59986bf179619fc1848a8e97970c1c54946bf8aaa144c282851115d62e7c3cb867f151e2efc16388a3093a1afa5cfc9b318022a4c2de890296672f5c4cb8a731fee2cca5bdc66902b218d433789f30bbe2dec34bc6690c6a19bc2a7845b153a0fac25284a30d2d2dee289874289cb13ac38884e4887304240ae843896c318ec3208a90965f049c7654a0f941e242a34bc6970a9d2b9e00e88e2941f19a436a85df02b2283c22d8d42941f056433486d5141e177c3afc6350ebe153c0ae81550d2d1f2e3e5842a948b02fc05e8368887318b452684390855283e0ac851312151d7e334875e94170e6470549fd870e0dca4fdcdb11d4e049c78449f3821605624dfc5ab17e9159e2148b5c82b3159c0ac89698caa1f7a451c537114523fe3d3865a8acf0564341867d1522056432a8c830d0619f433488ff0c5a1864167866f1426177c2b3845909322f6247fc1590caa320c341867d11fe2f24509896917b123fe0ac865519061a0c33e88ff0cd2269c2ef843717b2126424589bf169d279600e824493af046c76549bf874217046084981852e0da24b4c4990acf15542b34903858e3fca47fc90902b1228e24e905a8ebf1dc40bc44498746415a0acc159089218643348745059e1d7c64187df10e22d823b8c45f0cdd1d7e30c82c50c5a19a43378c8308b21f7c2aa88a30f2e26b4777846b0e9612f2224c44914891636193906c8893163422446af941e19fc505458d8c4223fa268c9ff0cfe27f2224c2cf05ae1124357858d091604fc19e815d116a0de418181e10ebe240c4b484990ee213424b4cb2f039a30fa481c9f3141e26fc67889fa8ebf2dcc5c8898113ca29642df81cf02363aba357c7dd08930b3c16b82c50d5e1634245813f067a05741bc83030ebe1124481849912d2275c4c789b1204a255a4ebc49916f619fc4bc4969858a073c16e87090afe12f2481c1cd0aaa0b746c38707074214d43fd8b308893112424c890316f619fc4ed490389322f2c4fa8cf113811d7e43484bb039e413416e85bf20011abe1678621058a21b448189d709322b9c3af86af12d22e7c34089b08d5f12640e786af07422e7c5e8cb4f0d022ba2573c5171b09275e4eb848b15ce41944b44ae795ce0e844884ae7966a1a0457349d789161122481c6690daa18b422cc15d08b210aa3afc4990aaa1d7c4fa89d91382192c811475f8d0e2dec4e444498aaa27b44fe89bb13ae125c32590b70e39070e24e846a82b3056448087df02b2070c480887108922ff44d6875f0cfe2daa3a2c5df0cdd11260ac81c3120221c43348b9316ae2dfc214890316460e7c22487450d22171430349038a1612242ef83d71a7619ba438c53f1205070e0ac89010fbe21c448581c319062d86245896f09322bac1d08b7b0d5e2d164d781cf142121c64858669134e39043ea848f090e117c0bc815510e2390a575cb510cfe2d324b7c9ad17b525ae5a8868115d51abe81486ae90e30d74438834092d325ac4b7896909322dea43ec327182912ee771898282b305645228bd1168a12ec5dd8bff17a614dc43e8a8a89772ff45b0875f0746265c25d8ba296c32d845ae8a5119e314dc43e4bfd97b61d7c5b74b4582b20574696801516892f460ac8a4516ee2e6c5e8813f02ba2dfc777853720c12f466968179002a1ec25e4c15d1e4634b25a2c15d1de1291633485df0da912ee24b84bb0ea214d4678415982b2291254ec1551ced29163ef890b1146291454e867f177d2a7629b8c830cfe21f45474a45886e26b633f8bd691472f0c5cd8c01092e2dec2458b5090fb125c325811b15391e5e321864514d11d761928378896b193467b415982b21e5c451848b0b1a04fc25a84d10eba12643b8c771074212ec3a587610a4214dc33f8bb88ee32c9c8128a448ebb2dcc69f8a5889a3122c5ca89ad17fa2d2c24c83a10b7a12ec3a88535184512d63cb88a302b2163409f848b0ee219fc2688499096a193481683a1182216ac5d9902515051a5e243854a8b1b3bb478844b589a2126428d8631096a04fc5e4902c89a315545ba8b210c8614dc24e86970c9a23045c585ab07a213442c6853b0eb91a5e5ba849d14b6146c31884b5027e1a5a3b8c48b1c8221f424c901b0c7219345e88b7b1492217c4bc8b450b4e1dc482289daa0372f2c5bd901b14922cb4834d03f13b521f62458b25130e2de443e8b9914be16f424e864b0ee227ac822c3251dda0de40aa835d1c851dc62aa81cf058e1dc2816cb29148e409629b86969a7f14dc24e869691471f743cb886d0932228c326848b173e2f443408ae9205a2c225e8cb4f205a2fda451c86d0932146c31884b5027e33dc5cf8bcb0d022bdc57485370742228c2904bcb969e2f261d085c518212e7e343867f15da2dee1d085bd18211e5e69f8437204a18e4326848b17962cbc5cf8bd516f62f445e483a10b7a0f442a985e70f2e1dfc2c64bcba0d22f2c33f8ba5179e411459a4bcb9742) (q (ReplayFast.packedGroup 6 0x165c06582630579067e64581051b22116c263854f08ee05bc843819f199222441be8325102e2232448c0ef092522368918b18902f05b40458085124e052c1be897705da09ca0cfc4c70a9e066c645810508ee05b484383b7092210346b38085022e249c0b285a506ba134439c872507aa067c33e881b1156234c448811b0b7613ec772419f80be01440cf8817023622321eac325205d067e0cf8d7d1d72083c772419f81b601ec09a8d811af235bc6b68d7b0b120a1c1c2846707aa43940cf90e69acf153c0cd816f023e2c62645c4c7009a05b48438c8b009a359a744c40d0f793646263854f02de05b48438635188621240a8866e9acf05bc0b6810f01ea2c6658c81350256359a58ccd91024e3a224bbc9770d062c640498974a0b702f40688492963711cc6b0497792ee024c58d50578a7a165c196504d832a058a0ccc19902494116684809314a6046c5af49218236248281ec02b00520b641c546ad8d5a3e0c17c8fc48d5b0bd41798f8e8a5b14b4356441f81da107a816ca0b06810a6e0dd829b11c940a63ec8041017e40ca37ec03f022917b60928123017a004c038452b81de1bf21cbc397085610cc1f783891db90f662c283d90a5617b2812c0f50245408e15181f8a037065c09250018a8211cc2134e7b89a2165c29e837686170b1c1858cfa98671aec61947338e660bba1cbc629086610ac1cb8edc9603403c1f546b98cce269a217d03d1cf502d61a18619068a021c62185dd20c5026e1c2846700b202040c286b9211a02d486c86a5085e2c040a4809a837f06fc0fb4ff788ce0e141e94ff38e9a1cda766c1271d5931ce7668c731bf13ea6164846a9f4f18d4262862e8fc717743f147938bb21e4a1e6c5db07992b9e3348ae69f470adc15a80d49f3f176c6214f49809a41440884f098ee615ca778c5110a9d05c60b8905f22ed118e041808908c532be0d88cae9c9f030c06283691c9d039607280aa9ddb156c1d884249dc71a0442145958b2a18ba753c49909810d9e0cd83669cef10d40024e6982f203dc4784b15809a045250cca1916292cde31184248c7b2cdc31e4e419ece389c1008f9e958b17a42ab8ac484af08bc12b48258a7e20926eacc4316a219ba6c3d149047536161988f4e9a7f197c3d7865a9a77021404383469a7341ec0bc445981121162678ccf11f4639a41298f5499e333c412782551cc933c672882511e91252e1a8834f1295304611d914900092ff605d80cb0571056e0ad84b297970a4c12348398cde20e40bc4bc9845e0cda021c0430f292e7e06790b8836b06d4124431d8cfa0c724e1c30f0632270a5bdc19320f5103e013840e8acf2e8c2b38bba96a3007c0bc808515ce03dc8a6804d000a11661c4802c863b0c7422c4b33886a156c1c483ec965b188c21f4b2b853a092a593c32d04c92b9e01580270cce41ec85480d1154f34ac0024a9d9f4e37541fb8fa8941718b43158a0a95330a840fa42a5854a17ea1f4c48107d129067998e27143f049c77249db93b626ca17fc64505fd2866572834d1525283e0ab843290fb040480e46f98df221f24f9c34f143108960e4822493cb07248b249db97fe08bc57249b7887e18ac17749ab887e156c2ae8979820200b24b7c32f05dd0e3616882d300590126024838c922b36042678e1c90fb2a9c1aa8a4090d318cc21f86230cdd219e6fd8fb9040e3e2a42ec1030059200e1a78351143d0bfe1a8830505fd1e5e18f830f14811d6654c835514651be61a8834f1455087610e8223043e08346e046bf81f203ec31746a78c761e5a290c5211eea083c6f1469795220d345714691813a05e2259c4b3086518f631e8bb68a4308241108dc28643274c18e832089a30d7437c44bb89fe2cd221bc4bb09fe10da25dcb7909f22c9221bc4f7165905660ac84f10d7e148432a84370fbe13c42a787590caa2a742458487091e1a5c50b84d10b8213f443488031c860d741bc885d06060b147f984ba89a313c42a7875910e22a74299848b090e123c34b8a170d220de442e8303058a1864621845f02f204fc2e184d11fe61a9a42ec37b06820a4c4f2853c8eb313c42a78503153a285c247869106f6165c38ec29305791a46245835d0cfa217c72144378a9e2a742438697086e21f2290c1590d7e1d64290885d0fbd14860ac84f10d7e153c3ac8871153a14cc2458487091e1a5c4d5885d0d2218646418c4312de117c24c817915d604fc1d089150a411a464388ae7190604fc4b7849915d614841d087650d221c745a288668d4f25e433f897489a31554268886909321484418876507421a9c4db864513b526ae0ac84f10d7e1d642458697203e320c507867f13e51d66278854f153a121c34b875910fb152c0ae8bc902f2186422f8c428eb313c421bc54f153a121c16784370a951c563ac87148387070c27f84f716551d7e5cb84f7177d1afe48589ab02b21afc43e84f10ebd1afe4d5887d02b2122c35f4ae7868634b45738346941f13fc5a649f389fe2d424e2c6510b3926ae0ac810b09161afc485815910bb13c4555475989fe13dc593471596e613e458f46bf90da13fc27b8439965219fc59641c396ee13e459141598cd2056431a866f0bbe056433486350cde10e434b8505038627cc3b486550fbe155433e814d0e2a1afc3418a908d7f073c32086c90d0612745e044598626) (ReplayFast.packedGroup 6 0x376c7108d8e8b1316241ec47ff8bb609da35ac62119390d26043808506921ad468d45bd91be0314061836b1b5a3b8a2c2c089010a187c21541a58dfe0692143cc6d1b55069660e8d7901860084008802305f20f642c488b9101e161445881a50f32419c08f81e5050e046c1018d6a834b0314061836b0349161606280c70bf50f6606280c70bf60f6219ac335103e1ffc1a8883287b3031401181f50112372c0438d7b1ba2161445842878b12228404480250022021c444806d0a1221541e483f50b7a37647068e15050e119c1c285cf07b10be631080c5004607d40618087010a17cc1a481a5102622c4465882b0b120d546e241a58e4e031401181f5018e021c2fd81a505f235ec2c4880f117e0d544134d7b9b7e173c6e842f99bae173c70441a5818a008c0fa80891c0635ec6e581a505f2203a70cc4c7079137a606380c31202152a60ec0c7018a30742fb859e9ba715348334dad9c1e304a3ccc087010a1e626accd591b5a09546e94d799bd235e470c4e21866a380270cc8c5010e376c0448e170b9e387c06380c50bed35e6326906d0c9a03140438023010a23942d0862b1af20d1c19c4d79818a008c4728dc9010a363c0438ddb018600841a3811f06c235e4700833522bd37a66f480c7018a008c2fd81f51c23387c2c38dc89bd322e445080c30042171442a806d024222246bc811b101d37760438ddb0112385c70f85cf118a24cc45847818bb21e02655ccab05c13646015802905b135f62ec84249adf10ac82684269acf359c11f8e469acf00b40b08e108fc3176c1e087e09a7709e466ec0e7015133263198f9e93d3429c1be49df93be27a2645c67d1425277e1d189de98e3186469d8c1291c323842ce4c198662342a5f0cfa306f5115622a80e908e6124a47bc8f701a92cbe074845d03192c6e0cd854e91ef151447b433b859208bc19d4b198c923eca550cf8b1d9e0be47e4422586a60892501c6350cdd26f60e68307058e15b2424c42b1092109a4bbc23f068d1b6e00a86da92a700ac472493f85a20bba493c5db03b232a245ec5db087d22361de83ea8f8f07bc16582fc8e7f1cfc6388dba8e7f1cfc10382011ead1cfe7a182131ef90156029805500b235e216bc34705d20b5c08a471d8056008c00e80151c8d039631a87b2807b00f40724047808e1ec236cc26305751b5e28286a9809a0faa351c35505960cda242c48504f91a262ec841c896703dc25945a5894633722c5cfc50b123dfa264cbb509ee2e3222bcb0b15420d5451d421f853e092a108c47506e10816108821f040a3ee40fe8f8a843f087c10a82031ee9087e7a782091e750846108821f0432083479c4211840a07fc1088f7c840b3d5c7a182051ebd10ee1cf856a86db144c833433f834a3e6c7fe858b201106960d28f990b0a3e720d2c5890b0e3ffa0cfc1a5033d0a060e481cb140509fe13f89bd0392254a13fc1cd039624fa0d2c5b70b8617245ef419f833e2fac2d98be0833f16b42df8bf482ff17145f540b798320352059c2071cbd0196176837c80030db431a808b01b6421c0cf84c70a9e115c46387c3016605e4337843b00022244032837512ee02dc3548213042a13240d2817f1b01019606d9087098e115c0cf80b3118e18d4337854f011605e421d8001112200dc22d847706da0dec40b83b700ca177c12680950d5213240d2818102fe35d2032c1270f8d000622d857700020dec136873e80031f0c06d836d06ea42444bb8065000206940bf833f026a081c75c400184ce09344bb80db0db21a94000809504fe0a040188dbe80cb15dc22d85de80031b6435286d712ee15dc22d87c301b6022c03d824d04ce02540008065199210342d2812b067f35b41048d808167421c26384570f86231c0cf836d0c6a1c74126866f0bb602cc448817b85da1aca059c0db006e025435186a90d1213240d2817b016606040be817f163203dc08b8333117a223409a8ebf067e3b52446cd75124e35ba38ed087098e115c3e1871d111a22423e1c7c3163604ac0948df696371f0c6b981371af91f0e09a8133165d1c761b69087033e131c2a78457163600dc3e1825301de322c093812b0e3a3772645c7c70e3a35ba3e3c13504363b923e1c0db0f861f1c04a814b0d5213240d2818102fe35d409a8ed49637115c263908712ee2c6c6458891042608546c04c8b86fa2236026888c9637036c84384c708ae01340cf836d02fe049c0958129034a37dc36c86a5016e2244446c2ed111925de4bb8135024e3b024bbc9771ae1224644881351d9925de0958de8912336e40958d6a911b103c08747bd804a0f1a39ac67d0d0624ea2d2cd7d1c3238840bf84670d1515a62288b1a8a531afc0874457898e153c07a87108877115c23e8529087506b628d8164833f25dc843816d02de22440cf83f10c6a131c2a784770336205c645833306ba448c44680f7124e05942d287390f7a01ac0d6812b0e6a35e20d6c0db1afa38647108de91bba01540bf846704a215a40d381ad11ca3732664c04d078e177c015818b04e5322e263854f02da2124843816f111a25de4bb84c70a9d25de31a819f07e2421c0b6816f112211dc40b837a91a70f1c014810e912303340a848178cde116c448419f82de05b484384c70a9e11dc6c88c8b020a067c1bc837b01de205c3888b18902f0c940ca811720ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c6e14889864a0bbc31083e68f37144c817476788521d9c2e846e589460fac02683c700520e1c272452d8dca089a1d2c2cb0f3500e601c83a50a5a025a106c61f186d07fe10681fe910734c42b1905d002a043a344c3b50d110e2623e838882c7058c0b48195084d095604585851d46095475e487f863e0c3c517486787260d9242ac015004e0442427c027005621e43c083c8908703dc0bc4841820e04043e046eb809a1baa41bc2ed11e120d61a6835515d911a623488f2906701140bc4831874620c2415c0fb1711174e2a2847509d90cde2e98a0d066d15be183856e903f1ddc0ec87f68b8f03dc0b245c1808a33aa054c045015116d61c983728b5f07342e18c06843318dc1c68aa70c5d085e4018a34841b08641068216841716bc2e3820b0b8216d45ef420b8b8e207c5f541ff8432085c10581ff1b75209e2a18a0e9047184430d9018903f15942e389be8adf07342b782e483c7009c00981e2903b1ddc1f7434986923e847b482011c590d261a48dd104363d122b5c3a30ad520662ac8ede8adf300c2b7456d839a15b2409c3e118ad0e261c48d2684a3142c276424f84a239ac729824f1ccd203e0ca907a901331cc4048e9b025a3692404c133025235fa3ffc63319351f0e2ee84928d8b121436245bd8f8616f23fbc5db07d91e0e30f87828d4708bc35145ff8cd2280a128c2511f4a094c7ab425184aa09447a545af8b5e17fc43f8b4c8fa74064249471385261c4a3dfc29b161e09e2020c0410f291e4607787908a37146c69345958686092a2c8c5910b291e4614c91528e7f257c125468b83020a0c34546ff80fe0a2487346f98f2245d2365c04b02211b263648c0b025a313a364c13302523012361c22104263d9a22bc45715b20d3454346bd94fe2c1c1a68ad08d371a6c51c8355153d1a6e1a8834f144517ee22b8351069e28922f9c5f3129a25741aa89728be7252c4ad834d12cd16f62de8da31e4204b474c45bd98f204bc09c8e928b131be450c45858b0a094c1278e348b0b38c41288ea48a43327c099812d1d2d13d602783ca8447049c64b421984323d7c7c582011bf5086610c820f040636c210ccf3b0436370a10bc2171e86088c6d54217842e08646e74467868e064c1a040b38166119c6ad82091aad119e10782211ca902ce73580b31ac5087610e852110cd118e3618c691b4d113e20f81428693080c1078dbc850f0a1c783820f1b290a1e10d82031b2d050e39f834902860a1a1ecc35113e50e1652f8abb069a2bd21b0cac314d60d3457c43498e7e085410d82031b8101ce0758072866b03ac03a43058946348217cc6410d9107d624b84f5097906962ec81f4828b05040a240898112020c04380850126398c71f8429029220aa00cc0190d060692152c3b7103a30220fac3bd08c5069646b801883130edc2d2414f8022008c0f241458d0a1a0c42041418f32304a079c0c501720b0200cc019018e00940a7890106ca12d403440d98c4218ac2cd40b78126113a04dcf1b024e3b1203cc64b0236265200cc09b01e6030c062814106d2383c00c8de90b0a374a00cc089010a10c40a080190186031c05c80c5016e083c0a283690112021c04280791de63dbc7b6851d104620d41a6880880f3050400c80c3018e02e406280b7041e0514393808506d206240298089010601e40d28efb1df238f47428ef708d20ff406c84cf05121a6c7fb41a58e4e050406280c306d2083c00c80c7017202dc04483351f223ad47c7851d099e0ff4427806d1105051606280c306d2021c0428f711f2a0cd477e41419826006406180c70172031405b8011010e008c04287991c1e17cc310906d06ea05040ef8143841e088410d8f3882831e640418011010e008c139814303c903ce50b809b041e086c11180f3105e1e643fb8e0f10320d2c46f82c70c8a1af2079c8c50136088c10d820f018a008c47280f281e32794078825681e70ccc3eb809b00a60314061808300f202140798145034a119c1c281f5046208cc40c833906c2210c1a68e591dee0364018814083eb0084043903b1e6d0696044802120763cfa0a2c02120763cf20a0c141028a1a52079c0530112020c03c8087010a3e1472b8ef51f063dac06c8031028205142338385046208cc34a409b834a026c06380c50186006405c80b718ae03cc32683490b79026e04d8ac701361bfc043808503ea304c707834706ea1624310906d117107d60d285db184e1bfc06380c503ea163417c85fb0b1237720fac083010e206445c83290fee274c421864903de07d41638e0f069609e417e81c7186507d606280c306c2008c0fa881910861fdc41788b9060a0d342c5409b8dfe026a0a7c8d10cfe237a0a1c083010e1ffa04dc143013606940638083010a0a942c48ddd07b2285c10487d31ab636240b78d988287026c062802311ca03ce06280c3010e021435a85f281bb356406e8d55049e356a06ec25104a636ba04dc089010601e404380851b5a1bfc40787bf103223144218e0f0e4e20bc409834d1b1a375c6af8e031bca35d4118822f046603742338385030a03cc04d81430d2a10a43658091029d203e0d286ff1b5a203c40f8589106d203e0d286ff103e203c2c4c0c5018e17ec01181f50b123842407c0c5018e17ec45b88bf101e22c42f283511c11207e06380c50bee24ca409c087010a) (ReplayFast.packedGroup 6 0xc25741b9800606e2422c00311252076001881c903f000c40f48418006213a415c00310551f0600187c0907b000c65b481b8006210210cc0030431205600188e68f23000c3c8480d800623da405c00317c1201e0018d668eef000c3bb48018006415a3fcc00316011fce0018e468fe3000c81647ed80063e8a3f4c0031cf51f560018a0a8f77000c4d54459800611623c0c00310f9134600184d08ef7000c42e438d80060e323abc0031c851ba60018e0a8d5b000c3c046ab800630ba29ec0030a7916ae00188e28b17000c374414b8006052a2bec0032039035600180d48adf000c80a402d800600b2290c003201d134e0019010889b1e1c3bf431790f60c5c66b44498bba269a221c57f03e903fe07f8430862b000c3c8837c861b15541d242cd9a2223fa12bc5dd0da9094e16282ee835f06bc56a41ed8bba029413c41af84ae1dea0d5c149012605ca0c5c0e90925032e211844c81932c8c2248b3c80c30eb41f54037806e094c0d580950d56175202fc003020e25e202ecd8102663a7202dc12d0252369a028c1d90bb626da00fc7c3057900762ec89a6803714042b54003861a0c3c001400f81260972001c7d5001e305400786650192212c001884d092e1eec007801d00c2017c02e805b00a213dc400811b0c963acc7648d73003e21ec1bc8cbd0e963a4c1a58ec70e1a1d5c0d780df070200d44d184d3059a11b40c181ed0d29003e064801d064a003c00d81148193032c33280cb17e600742218325019222cc406889f0fe216fc4de88ae8193007419280cb17e614540c5857d01920c3640a867f103503260f7830d110a03243f6430d80be017408d8eb900be017402d811b193235b2065c00301950bd6326836c8317000c0c580cb088622cc33f88ba8317125400180cb18120e6c5f9801d0c12062c15cc3250cc9062e0c5867f115622e43fc418b902a22943f985ad0add032e42b867f10bd03262d68c7e81770804758401d80b602ec065818b0572017c00e80c9221e050a143c2871e1e369c1008f1683170bd402f805b019602ec16081430192062c0ec801f0661062e02f805b019602ec1608143019200740c542f580be016c06580bb0582050c064801d0bb6062a179c0a50bba09ea178c5211be1032606488db1079007e00f86d48193199406580c906d220f4030805f00ba0c34001831505e2211417983fd0d5a3b4a179c05f00ba016c6e282f51ae90bc6001806100be017402d8aa105e60bc46b683fd1d6d0c5641e80cb01920da418680030b16017c02d880b062a07fc10e87e903b22ff2186c58b00c2017c400885f10a20d4462c830d1089162e030805f0b56200442f8351108a41b4326830d90a60c342c545ab800641b4326864f0b560c3440645ab8006018402e805b0b5635dc550880707a23b840968e1c9aef01844228fe707a2201a64fc5211aee04a46cf4aa18696017c02e8aa105e60bc475d484580be01745508c9f1f2d20f641e88449af7084c6e6483d8cfe20f206cc62b0c42189c31685a11e0603626a9d0670c3a0fba5a6cfef1fd2173c7d6488b911607da257c6330cd2354c25746bb8d760c02445c55d036610fa12bc60f04ad05fe0bf85c31116173459d417f9af605fc5a64d7b8b7e222a35ec6bd098535e64d882ab162534562148d149abf0aac15889ae8c7718fc31d4aa586aa2a926adcbef0cfe2faa6acc2a311c9352e33e8d338d062db2693c6811781346e58185c316211b163628004922b24547154cfd825e3cd2675c12f1e292a8e3148aa3071e109a652cffb1f5e173c7fa43e987d240d264fc2f51db125260e58948993b24f433f893899372efc63cc67f1785295652a84f70a0229a252aca5509f629725cfc19706f22e7a506ca0f141931ce172835386a608aa2b5c3a319d215aa636c6210c5616723b3c49d02921d9a203c4f320a63fcc203443b8b56154c21d4c69911a18a43c94aaf87b22aba62fc95f04e51ef600887bc989f155c58c48db8d021a1446d4c37810609ca1f4c3e9194930ce25183ea983b317c8394c0b8a0a1e7a2b6c2c90ad929b613981fb02850a3609f915a85130a341448f6a831b063413948bf898629b445f46bd94da0b8a34dc69b0d79301e31086190c4e18b439f463b8c8218ec5354c058d4e192c5494c03864a03ca182c63506092d463348b5082b315940ac4b898c2a2e224dfc025137d18f632a863c8daf128c36b44838c36188c2f885a10906199c824827d0009228e32188a2937f0044727463d8c7618f20e1c9bf03852fce1db8d4a8373012c0dc4b898c3a18ac31185b4963b0a840fc46e58a121b923e3c6490f8d2c1e326893318ae32a415187d889d7038412e43a7874e13aa046c55918ae02342cd4af58596268a449c89306f12b662ee8a02958f15643c94a9f8bba310a51cc5531631289627d89d694471c343a541758746125c0ba4a1997b2052449d4a0f941e2fd42f48bfa941f17942f38bf2941b2fe460085e317fd026e04d8dee93e73c9c76881271bf927960e481cb1401274e2808b78937f140c27d85011639268603f89a08b0b013470c425584aa161471949958ab234824aec4eb01ea13924a6c1ef1297046c18048f383f20a841a048d78b663f62465c04d098e414408a48bf85920b8a45cc1cd19fa1fea45bc1cd0b5a34cc17248b182363b52450cf131d66)) (q (ReplayFast.packedGroup 6 0xbbc1d583bb07191106220846a9b330b5411f8d95868e119c2e347cb894a1f2c4314d8f876e207a25cc4b90c0d3636574867f15d933e61cd8cf89aff073467f4d59871a0bba20bc11b1ae5038e071841699f312546044c7784f231dc13d4cef90aa0b3c1ab8d2d03ba22924a6c2cb1299337e08481030eed25060e681cb128130163108d7f07b60e32580cc41145f0fdc6fd484197ba0f4459c47bb984e176c08387ba8f271e4c0d28b00903f0414086881e9003309c2ed8eed079a22ca1f4c55907d118fe31f8c048d17008c34543af8ab60eba372c4d1100116be32786e486370c6c2d747f19c1e1fc23f4c7990fd11a2e00a884081c7038c34544c9945e132240fcc27103d201e70788068f031e046be4c99a04a3b3a37ac04d0de92d4e2ec843e8147005c051804d19bd292e1d0839f1496046c5a94c259ff2400c1fb8e2a97173f9c70383f71fc911f64e9843d01a2045c23e421f843e167a1e5c04d07952dce23c849296cf19441f084a30a0e1392527c82b181120f633e88e6895b18dc25186d7020a20f206cc0d914b50e26824838909dd0f9601483e50959260e1aa8af492c7046c5b9482b875222ca342c3eb0cb3129c45946578a220caa2e6c17704e516a6677862e80cb1a0c032447b8a1611ea1c7c8131ab23a1a161c0fd071d0a9600c865881b32e445cc89830d462ada032cd110b9a019416180d90cfa0a9457885a8854b1a1432a85cd0216144481282a506570cb441a42a58caa0cac15242c38caa173406c80650216122c28883b7031230243db902506460cb42538835086a0b0c5448a4f1b1e258c53842c38d0a0a961898af680cb01946c6408d84d60b0a032c0d91056195c33e85cd0caa01941968a1312162a44152883480cb242c6418a9100ca3a2c046839b036a19442998c251781019649382ed00ca2a8e1bc8a25852e2a82504c02b0722134a415c67d16cd06d620c854e81b3173400c81b51b1a036432cc3b719322c8a06cc67d127619f4548867d16ce363433e86570cb206d42e68a2107ba249c05780d910562db44d8809302220bb407a8e731c6e142c08d8bc0905728841ee8927015e156431b80191d1632a442a86ab0cd620ac8128bc116da26c407b80fb0236024c1cb8d2d143238ba189c3131449236e28883b38f6e0ecc252900113a60ea421e472b8a02296a06cc637003203621eec1dd1031036606c83dd071916de5e0849d17b10a9628582a488f712ac29f8cf8861713ec2808b74854b2e641858bc0836b173424581b5054a17341db851118122cf4254804b021d110e7438ce510250a9634182a50caa19f432c86570e86320c4d88a9112762db45f480930e1215ec2bf817303ea41cc09f8bc1104a2f620dac683036a122c2e641b5888618d415285cd0caa2d0c2ef867d0cae1d0c3ef89b117da24ec5b685111886073c0498ae31ca208bc0da8e6488870a942e6848b0caa19f432c86570e86320c4d88bed16da0e8c0e7872a854b1a0c2e68d950bb60a9424584430a162a8c23d8a09063616dc5c58be90e1219f432b857f20e62f62221c6550cfa19643a18c8317822a442218be88b53236c2d48bec9b2b1a0c6c64d8f89f6299a6c6c67d0b862fb22dbc5b715052a8e39c853f0ad22a8c212447b87c20f342ac88131ab211ea4d0cec5025e37ba2fdc5cf1341115e2fd8456957b126455e4d898a022e1a1c7c38f09d92bc632883e10a0e2ad6251895c869b2bc41a68ab4895b12b42724d7f8c5a0b4c2724d7d85de041c1c64d778336065c27646cb85de078c3654d67819e09141af8596902719444094d21877e1eea2ebc2cb0bad346e09f8d28878f34c41e34c338ab2194425185050dae30cc1d880029a2319f45484a1994322b8a65ec5470f69217631a885c996f361c1bd46b98bb21ae22e6c5cd1219110e221870896071a045814c9983aa07742908c08875f0ebc6be4c7f8d7e04425c5c5b71715315e2ac8c57070e3502356c5d90d5931661de8d7c985f04fc19d4bfd8caa320a5f0c6ab07dd2dc61db85111812129c363849100ad052e1bc814b0a9d103639c90010879023674584191d16153c206808c96cf16dc5fb4b3d87de18a41f54b2380320fbc580c55b0aba22ca575c0cf155f02f415e4295852a2a8607782bc92f325e40024a958082010c20e46ad803210741d786ac87d3156c1f44a2f8a0213ec5b8477b87521dea505c5c3141511f6431847d13a5282e2db8be293a7129442449b79252267c0498b66935718d433384a50c5d25e64308d8691ff22d4648455f8abe22ce08688b2878f1b5c1e348f78dae14141e3c3c71865239e27d89d291c711d443348db8cfa2fda2ddc8ab0b761a1468d48bb8532167a42fc85f22ed22ce082802c915f1a0c3428b0291571a0c651482b90563482452c0f702211fce26887f2913f126482791769127141461947b58a0a153a273c4ed09ce0f943da4891814a05e2422c90d15d520d650b88450a9d0f661ec8a2f07b220d454a43d9955e0d341ec8a48910b3b5470281271e511c7e165822f0e3d175e11785d68e3f10a424e81490e3e149212ac255025e037243ed177093a217e0a48eea90bb128c41e48579122215c786812f1d1d215e4488d9490a70c647f848519c4e04b4772484f865a0df2426c0e70581212e0c9905b08be05e2257c5191a8902b607380ac8007) (ReplayFast.packedGroup 6 0x1c542c3888910aa07747138f671c82084c0f98fbe8b0f014438a81d707aa077417686b483bb01944eb41d78a320c943998519064a075c836862110821b2a0ebc1d70a320c9431b906d0c3618842c3405198821d7442a80510caa070c03285190566077440b8e8b03ee39020eec75d00a219540e185190566077440bc01d1e9107763ae81dd00a219540e18519108a32bc36f802902211d7602886550a32070c159875d0786200622d89a68ebb014432a85190386243465786ad0dbd1ad681288511fb91ab6014801702210c4e341867d15220c4c5e045f78d0619f44d845ed8a9e1cc482d847706f6424c24945a98c6e0ba42d4436b852e416c1b545998cde1d5c2ef4393823a194c2f883930cde177c2298593849e32941fb85ec87c731b435a83e30bed01462c98051060614648128c410b79097e12f8ed687270e4c82088668b27014431b830320da186c31082ef0096161e08880f70cde0df4498826d0b6113ce398837c895319fc52343c5926e2a2214ac24f078a0fd414a43c59bb238542e78e0c852b385c70f85cf1bb5093e7118ddf0b9e38b200fc051078a007c27882951882093c46183eb094e10de36f83f383620fca127d025188218dc5978915020a093c0bf86ad0b962004279424f89e204741b88143053609cc12784f913210dc640b829d88ee153a14ac29509e2310413289a7053a0fac31684a709520bbc2be86df02fe06c46fd429d98823a2421b817f194237ea14ac4f9111d007e02883c50c6e007c6208a8d1186047419c82ed05d20a54224905b0b820dc414e847510ce1fb42cc8142853b041419c811d0892170409189a7195e15342628c25053a0dd43f682630f2211cc2cb85ed194a1dd40b183f70b0d0a76139837b05360a743dc859e86e30dc45368479199e27ca14aca8d06720414086881d05d23104461811d134e18dc2ef848f090e114c1b882950dbe219c01584a70b2616641f583490a9a113c1ba8923169a165c3ae867900d6276c6ef4295995e15342628c250eea29641bd829511760af252cc12309a2058c035858686e30dc46578b17199e296258bc44f155f2c741bd43398f320ce2546cc41165e24540828123151a0ef4400873109e6131c2e586c39c4e1b0c7df4a8d82fe131c74080011e6529662fa89f3941a0d2248ac569188224541de857703b21cc460889a6922b31040bf811d134e116c2ef826d06f64244231c463000202ca398c0ef0e61230e0bf82ed16451d768068fb50b9e401a2f6d0051ffa173c7d845879c4624546c9851d1745161633f8b6e89e724e45df89af151e2dac03580930236354206ec06b01b9007e6208265134e13cc23a837d06f203bc14b801e89e7310413289a70c6e13cc657837d06f203bc14b82bd155e098c3e9817f1f5611e42398fdb0b9e30a2279cc4104ca269c597843702fe39d40008f24886f15dc1d883c105de0d5c609838c88032efc5eb853718010f9e2ec8a02878b144c1ea405180a213c40e18325204a0f9c32684370be231041e288c31da204bc6fe43c5878a10046fe43c58bca23042f484f317650146028884500a2146431b83c50bda31e42c2811b0b0d17b6092901b0bda033c05e80d106f60acc3e982bc8b0f310483545858cfe2a4a259c67f13b5105e5bb811b14b90f160288bbf172e21ec3aa85eb151e046c2034051864a01441e28c1f20da17c449b86211fc20bbc0208cad1bfa083c7c643c580a20c948128c1f205e41b42f8861b0c420bbc020804b022200a41b98417078a00742c244179852105c2f185e5176e046c54341af839606ba20bcecf1d8e0fd476442538a5e1d2a028c32500a22d3c5238b29164221ec2fc874b0a6614dc3868b3109661d74088834b0096094c4d14051951a105c0288bab0b8a161a028c32500a1161e1d08ce91879105e5468325204a21ec3a881e90eba0df414b8855188223944508a59183e17c44f9858700d6105c5414a59864a0df41548497204a34640358d730456046c0e38a7b06ae29642d84a8d96ea2e64192902514b6046c60f85f111823b42544c8c3169d100620083fb1f9e27f47eb4a81892e2f023eec0d3222d035e3ee826701ad283e177804b2061099e13387de93130edc1768e8a84cf0c9413384f1205d099e1928c21183e145c4c490250be23b2c7ef82670bce2a3408d8bbc84cf2a0408d8bb081af1f7406b8b17118a24d45a489d709fe13e45c98bbb18162ffc65e810502ca099c1748c41151201ac33584ad0be2283c716426798162f4c6868f01134e052456e82cf06ae1ac41338346962f13c41ea40d78fba035c3ef4a898c6e310c07289a715ba338408c49d79692172c5fd4989864a26248128a8913ae2ee2557c4c70f4129663d081d90de9035e19280d7205d211e4238b4a81af0c9460a851301ae2a245c88bb9168e125c08d84bd12c71d542f5840780d604ea06bc325182a144c81280d714b22c7c4b1806b083e35ca06bc325182a36ac06b8513162e101c028c051108333bc2d8c37d06f242ac14b8aae880f2f745b18ba9167221042d8839d080d2c5e2b28b17078616fc7e640d78a260c946d685d9134e17c408c80d71a1d36b6192906d0c42208c3654dab864a307a2b5c5a70aa615aa39fc6670ffd0bce17981ed05261cfa6d2c6090981368e043808304f12c662ab85e91631309e0ec8c270f42))) (q (q (ReplayFast.packedGroup 6 0x199c30d86250a9e0dc424784870a8e1b1400282af0b5609f41ba82390476173c65c817d0231093e0bf811c834f0074333861b0cd2189402e824f000a425c3ee8492803b035c19c832500ba18dc0d38449003a371c07782950ee20af439c884302f2033c372907a803b017419c80d7034e269c1bd884b003a112431b8101072615342cc845f08a61d041ae8d388727153c22f848f090e14fc421817909a241ea0d3c0d7034e0e4c398839983b21eea1c9c63700ba035c0d3866f06ea041c44d8745056e098c2cb849308e6416c3a3803a83db153c07784770925069e06b863703da069c085837b0cde21e485f85770285069e06b81ed067204040d342d78bee420a0f6c63700ba035c337837b03da177c82d82ed0eba00ac2f08739007603a43ee87d283db416c31b80d702160dec19c835d0b32035c08382ed0eba08fc2e682d681af0c9402e80d706ea07b4312861b0cce001412780050cce41244228451054e0e2614283f502390dc682484e5005210ba127cc7d005210d20f6c1ed003a07b422481ed01ae18dc0778295057a0a4c14c8325108a05fc192824f0fbd0a56229866e849f01ac12741ed83da0a5414fc4c71e910a5614f829503b2316a14fc05d03da0a7c28283c286d7177c4d3429f81ae03bc1928637052a1f4c0bf847308ea11e43378263108a164c3ef42958e62035a0f6c0d70c6e0dc406b832501de07b423a849283db06c442241bb9912080464341b1995e06c41ff83f281af0bb406b413d9c5a081c7d040d780ba035c09e801d0bb21e4c35c86250c36188c1f683bf022203d41c48c10827b035c02e813d0a0a3d2474583ef0c5218742ad837b22461ca402e854d09dd04f602e80d705d20ce41bd912307d20fbc21f8f490cd612b458e814281af0c940bf811d027a035c4d3805d08b6224a09ec0d705d20c940bf811d0672017408286d71126217404f40d790aa1d7204fc6db085902367978cc31c250176620801f00ba0234192809f06f20df414b80d704d6386a06bc01f00ba0234192837d06f20a5c50b817903261d5a04fc32506f20df414b8a171afa0d5c0158b2b03da453c04f82bc811b007c083805d064a0de41be863701ae02340bc8193107209b427940d7864a0de41be835705de189c36a889b229e05e202ec01f00ba042c28c405d87aa007c41a82ed003e20d400f810b0386035c09e833900ba1764690413d81ae007c31b81bb0216070c159813d046f15dc337413d803e035c0dd87bb0a9e11dc024905b027a05e20ddc10b0785035e00f883501ae007c08581c3056632ec00f80d70672153c23b849301d2210c0d3c10705da207209ec54f0a9605742f640d7803e042c0e1805d82fe389c35a8f3280a341b430d86d4803f31041c9836b05da0dac06b832500ba007c38a86da803f017402880d7098e0f341de8731003e0e6428186c280bb035c0158027002a0dac19c8325103a05fc09e843700b904f61b5832501ae005419c8027103a05fc08e80510056048c16883030c6e13144d384090bba007c09e83730a9a114c2478487162e30943ba8375199e17d415e868310820d24067867902ca1b9450c843b152104f6278811d002a009c0d3802b0c76196c3d587ad03d21b0422f86df08a6123c243829f03d606ec2c887f302c601ac09e8e131ac6377c14a8d93046e08a214fc5610b3e071414f87b888130dac19280d7002a0ce4013881d02fe0474028802b134e048c20483730a9a416c6128b1706ea333c39880ef0f220ad4420834904c6205450686790b2e1dd43418a191522045c21dc8a91dfd10261b5832501ae005419c8027103a05fc08e8051134e13c416883030ac23e9c31c840903d606ec2e085df04e6007c154865b0f5607a403582288813035c168836b064a005419c8027103a05fc08e8561134e07140a183ad84c61cc21c9c36b064a211206bc36b05da0144086840900a20dac19c810501ae0c941c9817f023a18dc01683ad165e0dc44d38143053609cc2ef440980a2131c06b439980ca007a1c9c0d700a20dac1d883391165035e1b58325108a0dac19280510672035c082840902fe04741cc81f70cb20c0c31b843b05d20fac08689a709e2177400f863d0cb61e9c3b9814312461a0c1c98bf11352273c5f2443b86d60c94028833901ae0414204817f073207dc32c8303102e13c482d82110a9a3094216879106ea2e2c00f863d0cb61a0c3d38773069219e45fb8b6d08762fb2216c1f702851026086881c873318dc028836b06720c9406b81051d16211421682e902fe047432c810d0f8218bc31c83eb09e20c0c00f865b0f5614e44d388b308a60e641e7806b081110b61b5832501ae3a2c0bf811d067218dc40081f30cde211c15a82b70859211e74585de90833d8c7cb82011c0d205e1f580509003035c3aec3c90285035e176836a803f0dac181801f01ad0dae620836a8e2b05fc08e880086d70dac551837c8d970a5c15e44a9895229221b5c6cb05de0d5c313844906fa0dac1bc43e387c63502365c0510d96076431b879b04160474337826d06f90f161e288468d970df40ec863704da307c0bf8cd0885b124c82d842d08f2167a35ad025143d161e80d88fe879307cc85f837a83bb07746478db9040e3d520eecf7b1af63d020ebc04d0791017636f8cae80a33104028405b80b60172028c05103ae) (ReplayFast.packedGroup 6 0x3ec07b83970cfe1962152c93d16de26cc23c89db012638ca129c0a7003e03dc07d82ef0606094c1524393940e015c4aa80bf15a5094e181863b00ca0e5c0d0867d0d0616da053c105003f029c12983931686048c088804d003e07d60fa867f17d626bc1e6827d03963aaa23ecb771306297200fc819003e099a1c9c253014e04444b7801d05de0f7418182a4861b246c5ac8b7914be2e1c4c380930236170c71c42a58cfa18ec4738c830d06352c65185c30599099e1b1832f0576099a0fac93d16de26cc23c81f50619094e129896f11b60072133c7390b121e5c7db425382462d0c0b4825304ce0a941b5867f17ae2fac49c89af079a05240e58e8286d728ac4838acf15822594559811b03960c360498e30854b2b9449e8bdb08f207d40a48e8284cf048c0b4825312de00745a180650cfa099c152836b03963abc729830d208a23f21b5cd09133218f4475430d9d5e394c8228920854b2f1c4db892902923912133cad1145a2b0c4b3811b09f6072c2888eac84ab01ac6ae4253814e25bc00e898905dd091e0fa86810eba25c20facbef039626ca098c67d00ca18ec473865b0f4e1d3425e8abb170e2e541868a5e814f194c053813112de0bbc0888303007e215412481f7003a07d41338a0d0be2094c12389db045e4202123cf731e9a08046f041f58d5a18ec0328685092a068633e8c8311ce1a7c32d41318cce18dc09840a78ca618dc05381a110aa044435681f7007e16ac21a89788343029c086913f033e04741b540a792de0bbc18180a710aa1ab40fb8435003a07d413385ed0726068432c40a792de0bbc1818123003a029c5a1810d054a144421d913f1bd607ac667801d048e099c2f68659141a11f42ab858f0efe1e1c2598e24848f17dc12a8524814f029c42a8248814f25bc1778303003a0a6c1168b430ca618dc08682a50a2210ec83f913f0056029c1238bcb086a034c796801d0f26099c2f68659141a11f471285570f121a64627858f12b2173452847938cfa1a0c0ee877189f62f021c9c393172510f6068843c8ecf002c6e481fd1bcd19862e380bd0cc11ce66af8b111abe1ce23afcb65178a10a45f3475d83962c12122c2cf1a5a09142e3475b859e36523accccf06f51d1e2df8b6a8e8b16fc5fd4741970a16fc5cb444d8852113239cc2ad12e1159e2b38b768bf32e1453e85f917591136618844d11ad0e4e5c68b970bc60e4a129cad714562b0455c8ae111ae094c43d471f83ee32b449f4647856a15ba2f6c5ed14d2191c54245ed8c92192c5da41f5864607d22ebcf0f1d5e049c6dd456787462d72292c1dd053633c212cceaf025e36ea0d0c1a10e7223a20d0c1a1134a25944c8899712f6155c2f641a19a2e0ab438f822f04b21d4443d81a114d2159c2eb425981c215e412c8e250a491ce64928917123e241c49788fb126a3bbc21486470bad1c7e56b8a2b15922acc56e81ef0852024c7bc80ad1cb51c5604981ef1cb9198615e837a87270e4c5c945d78aae175a31ec1491d1914960498b6883eb07d41edc683061507d6032863d0cb61e9c3d2874d0cc21c3434183db03ea41cc5c8842916a90f6e31e81f507b641cc5ba43db893a0f6c292814911f2253449641f5974207d45be46db820a2d9a362c7c11f4d1b0e837887a8b571ab442a85aa8d73345c26046b59faa2c047e64685909210f476e80d1022e10ca1f9cce7073e25aa064c3f3019111f656b892f176a2f345428b690e3e269213ec27d16d50e4e5c68557072504c623e839513a50176098805c8cf308440d8465997f62dac5478bbf135e24e45eb871f15c117b62f187668b9f0e6c60445cd91f629cc5428a8b012610a43ad438b9e6a38a40938ee6857f0e2c15f45ab8ac622b22cfc105021a18dc016838b0d09166632082cc87b712f455b4245819e0914233434f869e0d44514425187b609422c9cacf14fa2bd45d6421f8e2e087a2c8c76b06d113be2778135025635d2277cd9d025e3a52264c82701a90da61a0846706d10c2e185875e895b131c0eb44538cde1534229842688f32f0c08d8a92887f2e2c21f8dff07fa3f8a21fc40307ea38020ebc6ad03ad10ee08683e8886f19fc3438aec87ff0ffc1aa8351152d0ffe50d834f146104de4078c3880bb0174792812b1d9d04c602e8131026e3a72099cd9b02663c721b0c3ff1182232210bc361042e0d544018a9a87ff2e644358b9484eb34ec13a43f387e60ffc5c2442f912e1a044b8809315dd102633f8b02870b0e143ac834f06a228721ffc39d07422d921f9c39f07422d5a09cc7e5045e20ba096c12d0272268202ecee500ba3f721f4c521149d0f563438681169d0f36547811b177d04b676a8e05025a3f1a09cc131027235d2099c3f71e3d026e04d83cd026604a46ba43cd9d2a04b46ce43bf81fa448c1a1439392322dfc55c8b570ece2dda19cc13502723c920d0c4c903410a565068c3a84fb0e8c5cb41a782aa035a0d0cbcd20e62e320bec05b1bf63c940938ece81af0d7c648405d82523cca00ecc41003a035c31382ef00ba30540be81d9049d035e00e837d01ae05f431b826d0cdd05f600e837d144a05f206bc01d06fa007406b417d803a0de208cc005055e361c587800c81af0bbc0ff82d103e5007602e80d7003a069c08c8cb706ea001433390490c3618942a690b309de03f40bc41198342)) (q (ReplayFast.packedGroup 6 0x285c18a425384a605e212ac03b04de19ba129c0f716f5004e00982530caa1f7c2aa831a815f285c80084c880271da433e80a7015e004c085827a815f170c05740138ed2007433e80130caa09ec08285c104aa236c0b486831a961f7c6068bd9143210ec214802b086a3c1213dc253019719543418b610195094e33e80a704a509d605f86cd06f5095600e810d06ae1e6421d802b1b3208fc403837504e5090628081368263140c69f401380ca004a057c5c917d9009e0e689448027029c32a80270c6a004c33e8655048219f40538655140a29fc4cf813109e20cb441a8254804f029c33e827b003a094c13a81cb004e1e9c3b98c23015e0e8c6994027804e3d9c32d850b0c7509ee053867d0caa094c120c949048109d64ad897d130e14042cc4267802a0f2212ccdb107ee3d7212aca05133e26dc0e48b431c95004e08581410026177c62142538d062fb2125c4fd19050406268810080bf011402f4247942e15ba102cb33000907fe32a8743026e320a053c01b063a029c3418d10814f02b40538909040a006c03286550bee07fc0984241865a3d7a102c01b0ed107fe278832a814f0c8c05341378c0a279c32d40a7814e006c032868303fe27045b0872b0cb61e9c381874d026d07fe0538bfd00361a0c64580650c822fa432f87af15bd07d62ed8ca88343413c5f4417581d609ea0a2c4eb0e0d04c63208d3f1a25029e05383b70a222cf2053c0a7015b176c59687fe814f029c00d831c814f1a0c00d80650c6619540a280ad066a05d42ac8b61065a0994053865f0f5e196c09886d70ca214a2053c0a70342072417241a191da27744ec809304a905d60a286550036333c19681fe828b242400d8655109d04de5f482df13aa296a098c50309f62ca2094c21707b20f4422b4107832a0352053c9450fce255a02fc275015202fc125401b8cfa006c02f881f004e006c02f881f0fee15640578e3b0bb61e8418180650c66196c3d3874d20e61ecc0a6405f8036242400e8d8f00be19f4013405f8736006c484801d184e0c0c4938e3b00ca196c3d3874d1b1e19f426180ae804f1404057401b8036009c3cc805f014e0fba080c6e506f5029e013801b02021e6408380a7003a069c1d586ab0ade124424480d984821fca013c0271d160514013801b02160194484801d07561e0418180d9088620f206cc39b0886195431d865b0f4e1d342618c82804f006c085814500be2d4c01384f11212007408081310a9e124409b405f8ab6157402f4027804e242417485b0804f009c1f6801b1212007432a8e3b02160194177810706060e4c32d87a70e321d3406c8175034204a432941a18036009c08583ed05de38ec03283030cb61e9c3a6871901b219ac2d44175820219ac484801d0caa16a4329850b02ea153c44d85471a7105d61bd850b163a0772094c50b0f3d009e0a28909003a0eec00d83ab071a04043bb810b0c6604a4098804916a2009a098c4f10caa1e7c1ed4027803a195401381b50a8e012469c412980360514484801d07561e041818e3b0736042c032865b0f4e1c643a684c301b31a0c06c40278ca60afa00dc67d0035007e49183750681006e00d80a7003a1a2432a801b003e029c00e82cf10aa34b445288191c760d5c18180650d06352c6418a91004e2a040d040af8d062e62053c3570caa0cba00fc01b06ae0b3c33481450caa4154082810d003a1ddc4c481890ca63e9c4d5859f1b2a090400f835f0add007e3308c908037051432a801312121a2400e40138646004c00f8909003a19f40538065015e006c4be8b590396142c2808f6680370194057867d0252297c00d85010c060b32094c641019719f4641850103e902be33e8a7f136e24a45c386411b12196c3d3868d0e9a05cc839813f104a2f1a053c013003e242400e86830cfa041436d8a0b16da2fb428389b112761ed444981cb01262d0c843871104b2394200fc9090d0619f454886830cfa2db4009801f004f009c00e885503ee2d0c341867d19062fdc4d8893b0a16140438a4027803a18dc328855919520f743358c7e803f062400e4013802618b416282d105a6009c053801f015e048c06583030dea04c41878a6911f625645288a5d02ea072c1d181291d55032e102824702461a9c1298267019625645288a5503962cfc54540cb854a247c5ae89910ace072c04980cb0ea21d2c29a80e10e1a15cc12e820905f9032e26086b90c12032c6b742a5854a1d2c43d42a58e1a268a133c91916ae261420b847d0396024c3878ea91c621a3c85f90f304ba3a841038d6a84a72e145d68593144621ea123c6a70cee0d542fc8a6914a2297452a8497074612342aa8a8a840b28ac5678ab91582259455981cb0746048c1b5811b185a3aaa057c01305a218b40578a4f003904c61878a7c815f007c053802700260b443168247085e1a040578b05149e0fca00fc0270026007c13340af86c616247268c2d1ec1029e013801305a209245a190250549009e0098027014e0c8c16981230cfa04c431d88e70b8602bc5a1830c815f196c3d3874d015d07d63418b99059a352a098c67d170e2ebc24b8130815f0b3443d8b5e814f004c484801d0c5a0b44527409983fe412c10240278026242400fc62b05a60b445f0801c8027007c0538253002602bc07a8027013207d2013c013015e03d40138249054a) (q (ReplayFast.packedGroup 6 0x2ba400e89d905a61c1c2bc822d08fa2d1a001c003095a2762001c00305ff0c2452340038006305421c8b4f148e0b1c08d8c6f0e1e268c17f834b06f22ba2001c0030937240421c400380062d045a78a470c8a12b44ec83030236126c4ba82c703de1aec689449b948e046c0018b41169e191425689d9058e0c0c24d81ef0601126e2ed800316822d3c5238645095a276416386310d422d1c2ab849b093a1ecc5984003948e12b44ec83030c9a000c74589010872315c0f58b4f0c8a0b1c08d830118de1c3a001c901095a000c2ed9089031f15643268d410fb2034c15183651265000e0e3864d20ce156425689d9186a2c1c1cd804f070e000c0c78d408007419c278885b156213545908003117e2ab2256c01d17a111fe0ec801a844b16cc15681ef044a344a229c3550f8d0cde1aa833688130ab4204418f8fb2034c0c74409839203c21e2c40917d9076e0ed81d300590da6197801d06590c46191879685d305e407b86fc84e325044e581c912d909266fc851d1b150916095812f1b4d087e39481b0837f152c1fa84031b4102ee1f0865112b9011e1388046801702ec00581bf03fa1d9c2668d6c837f36dc2668d6a8017002c10982071925027e067809e817714942668ea5017635c2094c4ef1109027e05e82c080df0074197809f0c9a01bc334862306c6001418888cd0b4211fc15189531a5503ce0798f631f76084c70340f3837e379410d8f5080df0074197809f05d20bb403786370c9a3104079812911c6339446641bf842a08846d941298c6e18a440d80c5189503ce00e8129103603cc0a141298c6e18bc5048d4081bb0a6c1b482a10b2d01be62082ed003a0cbc0378023018a2394601814280df0bb4174801d065e027c32683c500de0374082810d0d8903762568c41003a18dc42a86ad025214ac36f854d0cde134c0df844908a6117c1228249028642fc21f80dd0be506fe31b864d10aa1ab436f84d3003a416c2e085df037e09cc213821f0b8e1ff22a5cf2b07fa367a295c01d0c6e0f64337406f85da01bc74543d98576244c077852a878b00741978359013d0e5606991c0825300741ea8d8c813f007404f8c410cd20d8c0028423028e04a41ad41bf872a178207fc369052e165a04fc09f037e03fc31b82e902161bac1e1845b062503fe04f81bf05da0074197810b188203fc36a863705d240941e28679089219742da85f107b207e405f852b81a61f0a1ecc3990ab60d8c21f8457042e1a6c04683d1149623d21e2c0ff07323104085801d065e18dc17490250cf219742da83c505362c740fb871d087e0e1434d83a101190f16620854a81ff0ba4620801d0be20f141a4829b199e2c741a083d901fe3fba0ebc29b199e09ca07fcf65042a3ef204fc09f037e05ea04fc1bf01fe007419781d7095a2cbc04f804315b207b4536409f8576010c36a845b013d03fe0df817b01fd0e662e585b90b8a2f7a07fc1bf073214ac00e832f0cba18dc1748c410d5a21540fb854d0cde152c224905b0ac61784317903701fe156e0a186d912260a5c1a0454b803a0aec0a1452b803a0cbc289839985da0e6462086ad06e606c442a81f7188217c4216c3c506910e6600e8cdb065d0a7e30f836c837f0a7c08581bf003a0bb41cc842c853f06fc295806f8c6e01bc14f442d8576010c345842c8a57007419782ed0a56176c3d4452b837e0bb431b852b00de3d22295c01d0576010c1de854f08ee124c05f81f9028506fe1768c41003a0cbc31b852b0cba10741f785db0c520aec0df81428a570bb400e8d53065d14963b38f528a4339c46ae83f71cdd1406698837284b309647ad44fd8e6a3272236cf8308da3e2209cc139118913ee0cf811c89d722d40bc44d989d6136460444eb8bb615740e983ec89b318a43f0852089930c0c836832089730edc60444b38b0a2daa24acae71e2112363dc859a890317c45068fc0877719fc1dd447d8cea404a127c24f15b10c6618c8a10881b0c7c206442f863e0c644e6441785620aac4a240278396009a206c31913910fce1818c9e87d304fc0bc43db95ca19fc57043cd8ee61d8a1e3d03906550eae35483aa87772dbc1d18b9a810f021c61b43ab8ef61fe21b5c0cb12110d9e3819176826f0d9c0bc40cb8646019409b836b0756042c06543ab86d60e5e245801c8727116c22e8dd4871b0cb42d8436781ee2c52189c61b10ed09061968d0a83c700ac628416984e239a2057c4a5015d04de191890900ca04dc00e848b02d104de0b481370c6a19f40f185dd0cde2a7c3d98367019a195447789c713fe05241968c7a83c71da44b4867d0d062a4448189b0826f04dc3b489690cfa26f452f41378ed225a433e81e3058e19042aa8be9026e1c1c3808535097211aa0f1c24114bd05a62b28d4b12120194191836b003a0c54065804b02d2074460683e882d3032c1b5801d062a1444025867d0d0633d40f18875127617dc04983130eb628640b48e448627302c81282ed06250dae032867d0ed20d9e3418655152226f43ef405f80be31da195c3a309810c5618a8908863714141e343158646004a186c6a911a60faa17ec5ad14710b4e1838d7e859b132c31f4061894e01820a5c66720920014240819b0a961364334829706ce0dd40a58019002214ac08e42c58cce122c3ce800509121b9a15fc4ab08190a962b0855e84f7) (ReplayFast.packedGroup 6 0x1c242bc8761223e15ec80b85230eda05cc304849f094208c41198091011e1744238869486a70ab40e483531a910b4e1cf85c5039a334c16943cd839a0f321dac66f0aa20dea16ac4a507d6199c501900108b607b416a4079858e01e45f4439999ae12fa1c0cf311e5e0fdc6d3437fa07a348a1b7c3b70a2200260258008866f4244002432397622e742148b5a863f21ec261839d0871080e1018d568623394c72f82011ac50bae1af837a85d318cc4ca42899292267c0e48a048507016465a427780b23d7a0c9c66f0c320d02076c643092e2aa202dcc59034a337a018c3570d6203dc018405380b6240402940c7821a10ec01581d11ab1016e02d8053861e0c8c0298a9280ef19fc535405b86061e6c03b8665003a016c089407786060c44332879b20da193431c830f10fe0c7c51a8a33148628ec13b887b0ea214ec42c8a3c80b70c0c0c983110cca21fc18181930622199406380bf01da01dc48080cf024a41b4326805b061e0c7c13bc5b9147503b60c983111202031c0678125017e0c0c83686210c9a1994177842f00ea10342dc805a818f064c188830320da193406380ef01da0a0a063c0c70606064c1888665205e41b4189803501fa021432680d5083e0f5482d85d905d100d60bc883301d200d20c9c30306f20df414b8a17106a031c077841f0e4a134406a85b1032605e4448826b04de124c43483130826199413b862309f620ec2cd42778d9219ba063c27701a2034c063856f003a0c744e18277060603441bc90a306fa034c0638aa10ffe15bc14483d51202307c80d82e98732016a13bc28901a60304181831120da193416082768513034c06380d10ade030403a4283860609de0fc821c80a719fc029403d807a0ba2130cc4505d1090e11e835d068907060f7800682df1c4c07f404f986a32a4583804f0db9038e2ab85e901c5048e6758d968223072c4a140fb81f61a0c07d88af06620c84088802703c23d7a088c5bb01f70aec39c81e100b20c846c240e3845e0b2c19b40df81be038c71682131ed1038e11082151b79037e7e08ded04363d6204bca0d0be20d22041c37d0d960de2029c30f151d00e605f829911c100de23a866f006b117c3e187b08063044c088804b06ad001e0038f128013044c08780fb07d5001e212800700ae370a003c063026a22847c380f509ba002403181351f0e0ed47c488a101ea037c7c1846d006e3bd40418007006212dc26388631f021e8c01a838100a6043c69880451cae05bc04b80391f0a111421a4053806a065c7bf8ef500fa060c07a80df00a6324417780e30e422e7c1218e57049a0a240b78c6681c70e0403e818301be014c7ba828321ce43941e984cb024500c65078112800f065c067846d1f12060c06f8053000e0bbc0b68f7f1dea01f41bc817910223dd41b780e2800f065c0b680cf1f12060c07a80df03e6048c03187a31f023dfc77a846d1f06014c6658ccd0996135c26f80311cae001c4af85948107018c13b403780c603f445040098012395c03181351f0e0ed47c48183114203d406f8277224603f481284dd019e3bd42658f8308da05bc0358ef51efe00c47c0804d098e045417582cf1e7600dc6038f6a80633dfc018807b00a61094376872f21ca1a9487380950506093415e8f74801318ac3108063026a3e1c1da8f890306228407a80df00a6332c666804504ee065c0c88ef5204a13740048c7f098e141c57987a3108900262368f83099601f47bf8045010610940b68007038200b41bf800907a64394873828305223dd47c6826106f21c2a004c3f10f46117482d40079f0601f47b582890da21bfc8be8009000e439437885d507a6093402487a2884b03b405e8276876b228426d819884ef42bc4504051864a01420d1c64d0ca2146208cccbb00e7188c3f185db117a10941da845d023201c403980bf034609da08cc451023111062ed8633014a40643118b5108490fb63348acb20f905161568d13039205121f1c32d19690e262b8857f1b490a2e00e850b0a9e20d423b828a87070b2c35183550e361a4c4d142a3833e3f82145c01d034e1244080428197ea19fc5fc423583da0c2416a41dd8c660fb4335862e82d332cc0258169092a07920b4c16903c103fe16780fe8017002c0ee40978706111c2348663012d07ce2638b14830f0054391415383c2016466041478096077a02cc059050207344a3405985022672006c05907c6005c3ca80290056051c430800d08b20e241ad4147802e1e5402c823b227a08d202cc0170f2a199c014802b204e07cc85f88e5047208ec1458147000a033c06982a32232108c22c907d07ae0bec1ad828502a2111402c846f08aa061c65f815287c7005c3ca802b0006188c30d811d07c6120c17d859d126d0f8e0f988e504760a8c2fe82fa87ab21fc00e885285ff1b848bb4003908a0f54574801d13b2291c163800305fe4084380870d1346126a184c54f03da11dc82d918706f613440ae80e902f10b561bd90950925000e5a3800316762d3c523835115d200744ec82d512ea073c163864506122c842898555039e0b8c48884410e010c262aa82e30e0211ac24b849a85fb07b41bd42d586122d3c5238355155a0d44574834b06820b540018b3b003a276416987070a7619d417e8b4106f60f2415a862b0c4224041f1430980062cec5a78a4706a2))))) (q (q (q (ReplayFast.packedGroup 6 0x25e48580878046141c0048f768047224c1dc8507004602e43cc9033182624040618021023e0cbc2de4023804607442518a4e8047021c44983a9004622ca043c0b9018a021c0a082c08047042c44983b90dde008c3a98cdd01521b6c05f81f9189a1bbc18a8893076e141c555819f026d008e011810d0db60414085889307720ea41db85070dde128c04b83b30f96201c11f815f04e60dd40ba4097988e0c541cd8d3702f6104455581d7012d05ee0eb831509ca187432781c5050208b40cf85f1141a1f7c19f85a30ebd0436283810d180a0bba016c02d0dd225da0baca451302063209ec7ed06f904de506813d090102ee28385a51556186c251907f01762ad420884fa825f010408e40778d8204ea034cc4502ea01c2013c0271335005e520824500ed002e35382cd17850026097902f00d2005c6208009099640940cc8325053a0d940de800b0ffe0a7a005c017053a066424980bf205e00242659025188204bc192836503da0d640fc800b081e40ea097c01703320a74097818b02f104be00b819900d2153c0ca8a170012132c11882d5230d01a60bd829d205e00242658123002e31040cc83250c62231c632866f03da1b7c01a80f711e20454133800a808f13441a14017896a066400484cb205e0c9409b9145002e078c2a78009099604dc8178325002e078416286d504da0dec0cd9187096a32b43188199008e451423187b6802f451409b801700d20024265854f058a40bc09184b50c621b1c0d883b9025e002c10183750769080e143800103f70c440fd8d55041e39220fdc21b040506c60cc83ca826f124409b90870d6e354a09bc19909220024265854f058a1ffc00b84b50d8e25845f9902f064a04dc08940df8692333c06f4017a05e0c9400b83a918c9005e00b849120661084034c009099640bc19280691d1200a400b839118a901a625a80090996122403441998332208c8334199891640bc0cc8325022631040d88cdb0012132c09181bd0c62331a0d8c00909960d6410841998012132c09181990916153c620863107260d6400484cb025e227400581b10bea10b20ccd02f064a06640f041bd856605ac26682a683331764410417191e2103c65980732031048e0cc854e80ef360409a8e9c80c72bd41b3870e80130d648178009064a018c03b86b280c740bc0b88063064a27c40048ba7039a40948a2885680c700240b8902f060606f403188b714c1018e0de902f060619240f7806312aa0dec1a5842480c707bc817832500ee061c0fb8171204a048c0318dcd025635b20dec17108f9018e64a8062801340bc192807700122fcc089417ba05e0c94089417180da0022072c0fd074e13b2021c1fb037a23ca004caab1882010c817843900d6039419289b903de05c42dc80770606409469883730012250c4fa82ad04521b8c29788d70d5d00268178325022634c400488c704ae348c0d840098ffe00240c74043988201dc8178325022610e403580e50b7240bc181817b0086089c4a8404380ee40bc192830314ca0b4c17287070a6a2b5402142d380ee40bc19281cd0087298402187fe82f740bc21c806b01ca16e418181ef204205c438381e90cf608a2072cc41087240bc192807702f6044c280902f064a27c403b8a6316b60b4c5d3806b1a6206c4026810f05fa176c3ff80e5064610d415742fd96b627c448e8b43131a103c0e480931aa905ee817832500ee10e40898501188206c419289f106060e6c1de8ba702f617140e68cd503e2095c4c642e1839a0e8c17087070e1214d41c4423595d60baa03bcaab00ee419c3268468822308d408889ee846b073422d407780ee2aac17e863120ce186c80c8a17053a08d217eccd900ee2aac21c902f093601ac2dc8583060631041138951058e07bc0b88cab039a262c17e8cbb111a127c27f897e844f0724172870703d2089c11581ef055a299a097cb1d0eb101de097849b205e0c0c833806d0c4218e41d58077131e19fc4c9407788e2089403b447194ce2f040f7842506960d5455f817706850eae8a2902f064a285c833861d0c42187c036812f0b0611c42508ccf15d6371c077853d038a0eac09b44a1955e050a09bcc65026e1b1a238c1e1081e1e0c41b412fa28a126c2c1806d1042176c81285f1025e2f045358baf177a154c3fd882911ad04be23885b30bce3ba4716812f201511c65338bab177216b40e6847083c7078c27a86c6893f3104159449b955611f224accb3106d11f6817832513ea40bc192867f13f111c658c882915a911be6268b7288d311a45db446d855a003a234c67f17650d96698836488bb1a0c37b445b8392262a22cc6830cfa1dc2228ccf70465070618781c08247048c74844479b5233f474f43f399ee143403742f187e60bc2217ccc50ea110961638cec80130ef40048c68881b1c7c00343e798d2029a1c0c07307cd0c360e68f088087144c31283eb0d52010c82388c6853f0a7c18643098612307a0dfc1bf07010fb6510879c844b0c1c11243d58cce0fb20ebccad03ad0f4e1db84d883770fc435a406380c606ea06cc0c501b10ebe0858656873f0c94332801c861312d4119c90100dd08c62898308831f199c0068e76809f063c1d790890bb63bb40274171963a365c6e6812b224635b2048c3f10b7201ac54a8dce811f10a40a481710df245dc0c087070e02) (ReplayFast.packedGroup 6 0xb84305860d0ae22b3419540dd954a2c4a039c5db00e60812065c0cb1155033e3408a90819b072423640c58cfe013a061c681012102ee27f8a6e8173014c61f40af80d61714205830d0e6d02ae1bd825f0e3a051a054c5170011025e2898008809f05345ed804f001202a2027c09113fe29d40a68bdb009e2cd4287851520862e92048ca75061e025c054404f809e05345ed404f80a602e403583f1015e00744ff8a75058e013c2ed8bd91332172c1a9404f87e202bc00e89ff0172024453a82c7001230d4654839b009e14240558b80815f2bf404880b9061227fc05780bb170224045d28497018607d42ed81c7186a0e6c1cc40c3974a2e044ff899903920c5a05dc2f5012102e65e385c507e2419457e801d13fe29d44de8bd4812301ac0488bc7179e29d405c83f1003a02a205cc9ff060e07bc2dc83cd039a14b205ac053045502465ec8a75179e0fc404885db13321a1c1128afd003a27fa048c1ef11160242057c50309f22f6c4808ba4815712ec53740a9a0ca2bf204bc14d17b636ac04b81ef179d025e1928dab0819022641b82ed03cd015e1be82b700ad01c623b8106808b033c1af815505d605e405a892b068900d60228ae100c61bdc0548ef10bfe01c40688155006901c60228ae100c61bdc054876f17ae153c2828bbf00a613c4600808906f603bc038408986962a3c16388a30b02268a038c04515c2018c37b80a90a9e285c2ff8ef106f60de4372848708ea11cc08484c7075a1fc2031ca17003a069c248848902021fa2022c54f00c602a437b801d1802142c24580450111018e031854f0a0a0ccc0388096808b03a42a78a170a3212240228ae109a20dec1bc86e502aa02ba022c54f0a3212240748a17008a05dc03180ab101602be812819c81132efc199806306f60de40778303015e02243a5870d13062a3a057c54f1de2131401d9001092501c6600854f091e122c00e85190dee014c0848071015e05e409f86f906aa2a3a057c45508be1dd4501840105ed02a65cb82db0a9e13c40548379060602bc5709177183a2a3c3808bd7223e02e41468c00815f2e5c05482db0a9e13c40578bd7151e0de41818a78815f057405c40a981522efc50b806315c20d7c1ae87570ade2dac0018edb0eaa197c0574063869602a45df80630dee042c02980890e961c3457a8a8e80c70d2c0548bbf151e014c03140b982b63c42054c54f09e21ed42858b97003a014c37b80a9069602e45708c1d0df2338c5eb40b98a9e142c00e86f7151e1ed45cb805309e221c453c8bd6815f014c5f48a8e81530de42a7850b06d1025e1bd80ef1de218d4398905b09260ad423980af000a0952044cbbf10f62e5a043cd8f0216021c5268799034a1f943eb889910de04e40444087876e041425c84a7098a15f459e403ba0b600ea042c1c91cf10206223812b026a360a03fc07f05da061c02581df0bb62cdc3ff407f85da044c31a8d3106de01041de82370cce01fc21a833680ff186c311811d090601942ce8a0d05f501f6230817901ee07ca02ec05d0cfa1a0c46a407b822618d4294405d80f601743c588d480f71a0402e883f00ba1e2a034c54f0a2e1152030c79d0bc212c4219405d80ba002428b8513003a0184130808100fe021c334866702ce08e41578c7507a9018602e8069017201840048517003a1434278807b04ae02a404b407b80fa01ec3e280850fb502e60668166815318c422587b300fa01ec3be831f0fa21d542f78172812f01f403d87cd10ca0216361817280d3017400485130a2e007403e807b010a1faa030c0090a2e0074289807d00f601843f58069010b1f3c694880480d3002428b801d0a26093404240618012145c00e87f5001213c42868517003a0184126851300f601fc029825b00d21d5432f90210f9202161308085010f112c36a4069801213c43be85170a1a18c418f887b00d1021603f816722c208e2034c881110e21942ec87b280c31e1436787050e9e018425e860d00a60b7a030c87b0fdd017646e867f119d00b616780dc804b1414011805d00d2040c31a8691004a018482d87d3023e174a012c505004a285c25183eb00d2042c08180230c6a00b40dc82f30ffe0dfa016c06900461ffc41188f6804b128c28283eb0206017408480850d22009450b802c804b128c1f58103004a0e1c2728621077e011c2a284ec810b26fc016838709ca18841a18d770ff901a602e80230946141429886670c3625741b88005212e448c03a84e902d605440a5858b030a32e411d405d82ee01746a18b51010d01760858177020604240428023094618d404b805d0ca21f0402980692056099418280a905b236440db895f05e609e42ed88f680d3025c02980850212040c02e87c106fa242403480b90cd2162468340b9810a042408187c10ca2042c0bb84a30c6a0c1405482d9036e317a054c08502121944374850507c901a68a68363067a0c1202ec893012e03f401184c700ba131c04b8103021203f404280230bb60ec40ed80690b790176105805c812f008c1b4408795b2008c3ff85ae80472bc40118893010e025c05480cb076e28342f8832d00a60a8a054c6ef11260edc04b808700460ee41d480bb0a0e18d415f854f197a1514054810f1106008435f87ed09c202e445582808173061c69b85f106f62a6419f88ab0ebd02a604b8087075d)) (q (ReplayFast.packedGroup 6 0xbc201bc10304de005428584eb0a2213c415a8179005e008409f884304c609b403580a906060cb41ba80131ab6165c4078035008206d401b40418e821d1468a8746806f0eec046402f942e055c2b7401580d631040298015005e00dc13781350da900de00e802f012e054c62080370476047410a81f0806f0dec017800900d6025c1e1854d002a028404e8a170daa00dc0a8826900d21f743ea8177068d00be620801d00a60054196837d04ca09bc0814015988201ac421905b002a0094090809702fe0da40be4015803a210c08a8015079201ac620801d18ca0324004850d0dbe285c82d88430242015400183c30bc215340a9814d00a60934017837d04b2148409e827b02660104614800704c6036c232818304020a3c0d48a9d0bf637d2017c06b1882007463280c90012143436f8a1720b6210c090805500060f0c08a802f02a609340b681bf089e07ec09c879106ea036c2328349087e0254148818101210326035801d00a6054c00983c302f231040bf80c901fa023206cc1c70026356c0e689de815f00ac05f80d88147209429f82bf01fa0942035c3970145015e28b850d09e2014c03580af00ae2f0424b8c6307322b8c0e486690ffe26c202bc4f10a2e000c035805717d902be001839d16d901ae28b80030a1a01ac1ce80af16bd02ee15681c918e502be81f8a5280d713c4035860d097e1d4429c817a80d702ec02985170006144c27889eb0b9601ac1a9840b015e261c39b8b870e06176c16e81c703ea1b5439f8361166630ec00240bb80a6145c001850d09e202ec0ba417b8a2e000c27885cb00d6102a0bac00313c227e42e5806b085e3b6a0b9c1cf05c905c6343815b82b62bda0b4c5c50005059e25a846882b719fc57c4011802205c201bc011006d054e008816882a300443e9414f802240620a6c011107104c6325894a821330045138bfe820f00446214103802219ba075c00311261b7c08140cb8006031406580eb00ca071c32a867d0d061d0c5b08a9102623122075c0a5014e019406580c50caa03ac1f38ac709e238ec32d87a70e0619f4341874317d22a42075c0650196031400180d58caa092c0ff40cb863a031633e801d12090296065890880fb004403e866e814700442ee804f2032029444887b301462b9c0f28c768043008457d40c3823607246b540c180d6000a05cc5e50d5d02463528106808b153c022918680b30e84001404f80222a7a020cfcb1bf20fdc7e94021818a008201cc5db140614c41e98041063a2c9a010c03900422f5a01cc039001213c405480030a26143402789bb13c627b443d811b00a6258a027c0c5001214345d0804f018a40fc5384057839a02e2027c0090a2602a400184f114ae014c08d90210e121b042034039804202444d6804f057200e2027c01d00730244061878e804319f40274011829a014c01086330c2a18443188039082a342c0bd80211a1600446799029042a32d201cc6310c6605fc68540338392266a010c039004200cc1108038804300840198011043632c201cc0330022305c0108215181d00ce0198c2b194e049c8918c6a8067004430886370066342c1bb84c88067004431886372241008601086330c6a18dc24a402180a6306c6858011044233ca008c021002218cc318833502fe30aa010c02100663a2401c40218022000c01986310c6a008469a83fb095d008631a8011000600cc318840507fa008201cc011000600cc31886350386146469284031a89008628c8d2e802300e4010801110e500e601c8053029a019468540398072027c060805302a6053402b8379032e056a01cc631018218cc31b80eb00b200e406a8109033e059a075c0eb029e00e630a861101a60ad401c8172829f030431986350c6e03540a78cb311e1053e31986311982067c084c3df0f22340a075c153018318c431b8053006618cc05e80c101d6061415b814f0212054402c8c8d181e04940ba41098c6e18cc08486310c6e014c1f1418581d602f402980330c6218dc198812502b505ee2d0819e82a718cc30a86110c622bac6e382bd02a600e40cf403380a600ca0a7c6330c6e053c3f681e082eb18cc31a8637024e1254629415b82b631720a8c6330c6218dc0f08282806705ec0a88615030a05d40198e7e82eb06140ba82b7056a31c40c380d11019061e0ba82b7056a31c43188637065a306c1bc8c970e4a049c62e41858c6618c431b817f048105ee0ba86330c6218dc0f0817b00b20f8a0bdc633019505d60c2817b0cda18dc318832102a2185414b884d0f7e39fc0ba4185872a054431b863106420ca468286150c2619b4484858903260a6c37989c482f7027c31b863106520c8431981e1196a09c413f898105120d4468241758c6218cc31b817f183105ce30c8631052e0a4c14c83410b12283468e41518c6618c40cf815102cd054e31986310c6e054a0b3c6310be228346a6415b8446306a0a8c0650be23534487863302a217a42f1836b17d9054631887de829b18dc318832c8297042402c4003800610dc001867f108a002400e850d0a2610e45929069095105060f082768273285c3f6413783962fba09ac2652192063a08fc67f161504361ac8c1f0c9a0fcc2c641098cfa0a22047c6811731017602e808e820f017484641059af20ab4158897282073f345178fd482030e8c0e680e980a6) (ReplayFast.packedGroup 6 0x1842ed80b7023e368c1e9814100c2046400985db10aa017a081c183020505066648060823f02dc030801303b2060408940df82a2039a05bc14d035201842ed81150be2353c0814061800e067c029814d016e04542f880611fc102de02988b70e850186176914501bd008e029832d0281007e11a8023003e13f40ae803f803205e2011c01f00c613f200fc18300a6007c65d803f065a122c011403f872e007e063801e8063061c0c2850b00aa0b0c010401f80c21d0c0b68b43020e01e416788551a5a2294018801f0bbe00fc00e83dd022a17c40218e6d1aca081c7304079803a021c2ef406180a60b6c19680b717d20b1c380870d00c2061c1bc834b00f1018605b80c71a36018205bc0b701210186030819281f7320c384857f20e501e6029807913460252073c0ab011a21f4065407980a619fc3a180790195031e16b8093027903160ce8015098502de33f8072816719fc06a40b18a6601ee55e87de80eb0cd413a807480330cb41bc90a30031008e0a581e102fe3d7a00cc37d0206039c13780828007086403d400180020bd408f400180020ee41e0817e800300041db8019003a0cbc001401980020edc19680028003001c2df8007003205fc20d80b10046032c0598b2f016e054c10d80c7065e4094039811b1aa200046b440b7800e106c20c80b10046014c00c839b016e20ac0e8902510ad02de37b8d1f0fbd02ce0518013018902c624580af0836001c1cd8049014e072c05880ab021605f407d40b1816e024c3a4860f001e0aa411080b301623552062c6810189000e2638002810302041c5411f83360edc0cf8097023e0f1404b85b30d0e2bfa08fc1b50d0e169c04b811e836b025c0da85ad161106d634085ad17ed06c60d88a830b7e29da0d8c5b30b5a29ea0cdc19b012e06a40ca8bf70d022c220cdc1a90299000e02990870366066c6fb80031fa23a242de84e30f69066e02990870366066c0d88df31d12128c2de84e30ad201546fa80fd049106ce02990871bf6131c19c8fdc834714640d1906c80070ff400141b187f2000a0d4c5b90005069e1fa8002834b100c001419d89fe000a0cdc405000506661e88002832b172c0014021886600820c9c4310041063e215802082bf057c010418d8a8200820c5c5430041061e29f802082c30584010415d82ba00820c2c4ab0041060e33380208303021c1b7417d812e0eba0bdc053117105de029856c82af1e640ab417580a610220b2c05308a5021e5f9808682b3014c1a94157a03e0a2a03fc0530916000c1de85d9083a01fc0dd41279d5636d40938f0a82a715940e68894800f001c6ad4109800e042209bc007026d05060038140806b001c01a4087800e021a0a8c0070631002e003800a829b001c140413d800e12ca09cc00707b504d60038b448267001c13e4121800e11e208ac0071419036e003858881b3001c4ed40d5800e2342069c00711bd033600388d88197001c5df40c9800e27da062c007162102e60038a50815f001c5b540ad800e245a055c0071271029e00389ae814b001c4d940a3800e3002050c00716dd02760038ae4812b001c5e14091800e2a4a046c00715c101ce0038a8e80e3001c49e406b800e2642034c00702b234f46ad4065800e326a025c007142a02e437b4045a33a1e4201cc4a5004100a61558a3e80370e3c0d98812800f001c014801b000e02942ec86551212041c1c640298916031200dc00702320292003c0070052352a003c007018a028c052867d000e199c3ff801b0c76014c03284590cb61e9c3a68683178221ec5cc4029800e029433387ff014e071c33e806500a642243b48029057e116431d865b0f4e1a3c3818cff11fa256c0668a908053001c052866712121ffc053865500d20e32003c0a5014e071c32a8021000e11fc0e9803900521174052847f0cfa029403280530caa1a0c3ef8c8301aa2a4424c800305f20e3c2ab890e8053029c32a847f0072014c032845908fe07fa003c0a5014e19544848007146e27a2003c007014a029c484804b00ca047408185750aee00a406585110f62210c0354029809620d42a7829d0f62210c0bc880f032a0bb4642910f0156011484480af090a091c4e2821f0005001e33e8021014a029c67a80530caa17dc3418d4b0fbe24ec5488429012601c44878cad03de001c72d83d7086a034c068802921121dac0b282e71c7a0d1c50c4071814a029c2fb8cf5004219f405280650caa1a0c6a587df127610a404980cb07da39f200dc0a500360754062806500a606242888459221e3f72035c491106e020a034c15d00961b4a033c47b0041015621380208083218c010403b87fe0d3201bc1ef171d00be50b837906fa212c14b8756802b0e7400140138026176c3ff84410e7e041c017803b188a00540568012805f004c39f84410ffe176c054802f1952029c14a8072805f004c50b83d30ffe07647348067002b09ac65b4013a28a00bc1bd801303360054054837d142e15bc1508a370285004e00a80a9005e0df41bd832d036a3bc4891830300d60bb40098d5b006a0eec2df808c805f005405482b5005e186c31184fb006e104c2464037942e153c3238547058900be15a82b7142e040c1378179005e01c42a7402f802a0ad4081826f02f200bc13680a900d6142c28884eb006e210c1bc825306ae014c0f989fb01b2))) (q (q (ReplayFast.packedGroup 6 0x29405f80931c620bb471b4005921600140118021003a00d40528c81055a014c00c85b30b7e05340038a2101420244221800b012a048443d84f70ea21d2c3aa80e10e1a17ac09d821b041e003c1808071059600fc04e4019806a320400c80950096001401180a510f61d4434e86008033008401a8091121600740028019029a0e5c05087df089a00c200cc90b000a00840118035014a006404e82ad003a110c01e80068097018c4858021003a012c08a8443006a014c09082ed1931018e0108035121600740258115088602546408e8b204a048427b84191dc9012e01a8023017e001c640804b003202540848c610ef1012e01a8023000e001405282ad013a00f60d787de8043008439d80048047001433f803d00463204050890b00421d0c4938007000a16fc00e804b10621f7a025c499092e019c04a403d80be242a01ac67f0009008e4858021072e1d0a010c02105b6044a010c90b0026001433f82d700a6072415682e50e0e0384042825d011605e406c813f02da05743ef81930279006e56d8bc8802b2c6c0c04005802a320c485801b0dee008c08c85d9014e041c0468021197600d482c86170fbe0c4c3138183045e0544631889f05fe032c1cd834b0a8a077400290890a35008600d86f7190602ac02985d9020e023408c80a722ee1c0488f8c63019600f40c281870fbe30bc010403da23e05240314023802a006c37b890b1906001c011803d011a013c05380530616007c07d8172807b032c37b815118c5008e003801b0dee242c641803d011a008c01a8053030e227c24580588047006c37b890b190600f404682c900c2001c011818300ce061c0a78059009604d427886bc804702ac4858c83007a023400d86f7093205240118053014619dc37c402381561bdc0a8885e80370e5c48540159906008c00a887b0195005648580b7002a02c400c808d0036053405380a300e6038c3ef40238036053448580b7002a02c4051874b0e1a008c00c808d02ca01ca011c74b0ec21d442bc801b029a242c05b8015014602bc06580bd0162029c00f808d158a1f7a00dc90b016e00540588053003a028c00d874b00461c3403380cb003e02344c180728037320c485801d0106130425e839b1d16006c18540239216005405b8c8301620b6c05780a30e961d543b085ef004601ea058c92700bd005605b890b19061bdc00a805f0bb605440818499195230d40e3839b114d005637b890b190602bc05380150c16014c67d82df01961c0438480190ec215ec2bf808d018a035c0d584fd016200d200ac0a70dee072437b80d1015e320c06a80150dee028c17187010ec20394065801901ae023424c8fa90ce201ea072c4970c8611aa06bc50b030e153a06ac6f71216028c64180d105c603b438480cb0afe3a9c0c38035022503461638072816f320c0578007026602dc06886f7026a03a2068c007016e029c0e580af1906242c030801d01060f1c3ef4023814e14cc29b8035019602ac01181ab011902de4858061000e028c0578c8302021bdc00e808306561d443a585790ec202dc3ef8555085219cc55e40bd8a3e1f7a05bc00700c20074041832b0e96028c06a80670196190c3ef855508d6011403982cb0119020e24b849900ce032a02ac7df02ea1d0a025c1850042015429384e6808f16fc0bb4045921601140af80bd01a2011c316818b004101164858045056a0d7411e85971a8d0116485804b109e242c33487ff00c21fb40c6804508ea11cc10680548097242c2b7801c807b00640a086690ffe0184328803d0f32007428583e101ca035c121856e807b00640a080030225006600180b7031e041c2ec890b02ae0064025803d00a600fc196808301821cf46fe4019816e063c083890b0006055c07b85d902aa1f7c0a9813d00320fa40c940f7830a061c0ae802081eb0aa442740b7921602dc03980a30c8a000c641801f0932008c16382db0cd21f7c0a88be903421c041cd846b0aae15540a68007197604f400a801b1d1502de01186690cfe0294029867f012213f43ef8be90e0e14d40a286fb018e32ec00340238e86000c485801f059e21546968d67016d000e5588003000e06240b48022804b00740f0402381ea000c0c48ab10046009407b9145049d008e07a8ab10006008a07acab1031203d207bc00303120c6a07ac01d1215000e4498003031215dc000812f1405000e558890b031200740018ab10946014c44986d7021e31041b480f904ca0ba407a814c81b703dc0b1843d022d000e0c48ab10a0a000c1b4883480072ac40c480030a0a03f41b1832f01b6310409640fd942e2ac44498189186605341b480f5835206ca001c893077a0f04001819105de03d407e90af021e02f40cd419183122ac41b4400391260ef41e0872701ea0ec43bb90af0c42189c25180bd01a2065c0c880030337009461c4189956206245788060826f014c17240bf826e0292031c33b0fbd00fe01f8063007e0b3c0a082bb12de00b42c880bf065e1adc10e403f828205b40c78155007e062425c8511030200e201fc90b028205b40aa803f0fbe05b40a9813f02ba04f43a1819380a607241728c83136a1c020aac0bd02aa30e20c7c10702da05042ef41818a9e0a743964041807201040c783eb031a35820b6c14100d1054e16b81418026242a08fc467068e02de07b81ac80bf) (ReplayFast.packedGroup 6 0xaa026c4170091011e34085e90bce011a021c01500a1002e02a800a807b0224005402b80e6002a00fc05319f5006e176800a803319fc0384011807a002e01590250016107c00580210056016400881070346010c036821c8023002c00c8053004200ac02c854d0022006c03280c1101235cc63284cf0dbe37ca00dc04b0016016400f8dee8023002c01080191e460164465804d0022006c0fb8098804f279401340098012018c529405580aa01bc01e403b8cfe0102004c00900750016184800480ef0024086800480eb002406e407388a20012038c009020901b600483d880d700241ca40698012027a033c00901fd0196004821680c700241ff40619aa6001202fc0090d350176004845680b700241c240598a2e001202bc50d00090156327800480a300240ad404f801221b2025c00906c5012600489d0808f0024586404580122c22020c009147d00fe00482ba807b002419340398012290a01ac009162500ce0048b0a806312d4002402f80da0012016c0051202059a014caab00090096004802c804700240b840218a26001200ec06f0031004e004878c801b00142ed801900de076428b87a8801300740118113000a02a4060802118822404812801300520034012801d005e32ec0f0800900b229ec4cd80c317550026002801d00260024006802f1976078403e80a901823104480902500520094709812702d200ca017c00501520024009801d0062051c0174021800a02a40048021120200a4181802509e2008c52d8b7501822fa408d80770e1100a600e80230052004c0894029800a02a40148021060600940118195018200d405d894e806b001405480c1032a0024010890100520c0c01284f100460b1c5f481590e1225fc3608f4680530014004800d004a007433f80a900ae053c01a828903c206540144035800a0024006801d0cfe009465d8056805300140548901204a31042eb40218052004c01e84f3000a02a40104025800a02a400e80230226009400984f3000a002400980250062443c017c3c90e62113a012c039003a00a4009803d006a31040069025197600940ca85d7022209fc060811b1b0100860028021005e1b5201ac00d007a007401480131976280401a8944807b02a40024029803a00a201cc0050a1a002201ac01d018205a44f281e1188236ea018c01d00463c8a015cc150009003600280090a2e001433580510cd201d408e80290026003415381a7050a01245a840298046044a006c0050c3641b41e7800d18820d6c23a8423154e43246084023812e0012010c0531882099200fcfc3034a3f2200dcc1f000900660028665003600740078c4100a6030400c869b02d237ea00cc0050036007400780c100a6310400c81d9021a0aec2f98cad08ae378c0e082ad0051006e00d801d873e001200dc00500360d8c332800e8037001460a90250036145c620809a8037451409640198e66001200ac9010009003e6208005002a193c037800f003a00b410e80ef02dd0056007800505da41b2007c00504660d5a005d02f0009001e1b680059216001c002800f0306002c00a801315b21ffc029801902fe006c698832d188203aa00dc7bd008900660078183000a001c00a8ad9002600e400585110d5201040b0810e802b001c007801e800f014c3ef8015000e001400180a70146032c046838300e50056005800705ae015409c4007800a003c01c818300161d0c3ff87df000e014c2aa817b000e00140468177039a05fc2e78d1e801f002c00280030042003c3a18013002a006429b867f01bd006600a800f002600143ef800b0e8603340518071013a014c023805d000e0e040504015801e1f7c0058743004219a402787ff000e155400a817b0145005633f80af00321d9405e400f85ae005400780690055003e002800f0016008c3ef87430036071c563814a8037014c1728701223e04e4164801b01e1008e011813c802b014c00a800b0e85005601880050916008400181c9026e1c1c0f48015014601cc29b80e70cd232ec3ef800702fe26f200ac1c909160ab40ca80148063008c0058d01015a02bc05c80c70289008e222802300570014005817d065a13ca011c00b0e8613f4049800b039204dc38380e101ea0972010c0050006019200cc0050006028c0658073093a1522007c05f00c200140018b7100c205340058005000606a400785f1022a3da400c8b8913fa0fba00cc14d035200140019005033203240e4806a801f05340d4800b000a000c844837300320664064800f0195006662080c11c39003e0028003001642241b98061029a06a400781c7003205340028003014a01ac2f3819908de401200cc053055a0b9438381e9002b030405a400f800a016c03f400b8016001400e808700c1002e002801d0916042c288800b001e02cc21d802b002a00e406d8040802b001400e8511001645140018123030200548ce81290cea0202007c00502160074245810700f200143cc843b059e0082005c0050006007428881230216002c04380070916034c090809108760a94168800f03a2028c8a285c10b7e05ac4d388570032008611f811f008900663ef800500060254029809d05960064010870f026207ac10081c504c635c2010c5550ee60e9467c860680330aa40fe821304e61c5c6b6400f800a042c038801d0916028402980871686)) (q (ReplayFast.packedGroup 4 0x5402c81250251001e0018019000e01340148017000e1a04038400780020064003803f003a00f47ab80270052003c02c8015006500a600c804b003e00d200ec015003200fc0038011003a001402c81b10072005401480508033001c017803f002a01640188019006606c40168039823600e427b90251d8100e6000804e805b16cc01640339f7e4094761812b1e3100be0058010800f00440058001007e001c0178039009e014427b803b00e201dc02c80330b663efa01dc67f000d00e63438006806b00fc010d145003603ca00fc01f00a5001e0018007002e033c0018007002a008400e80128043000400b801500b2004401f80250b0e00a408d802109ee023a014c0151a4d00867728ec104123ae200bc001002a013c0248051003a0014012858709ee010402c90790089001e0008015000e0164018804b002e013c01a804100a20114023807503de13dc7f690231f25005e00b801f869e1a5a00bc007007e0044025801b00b2018484380f2800f000c00a801d14261a040244003800e005c001803a802f1a04003c0030072000c3438a9080070b1c0018001009e007c02140038002013c41687090afe21ec001882d0e1215fc43d802900ae000e3438d268003008400383eb210e000c8128001002d001e30f800680a701d4020400b8016) (q (ReplayFast.packedGroup 3 0x1ffc5024009800201dc00380050026003c1678025077e005402c800d175e2f8c53f85b300110006008801300ee00140038015059e0efc012800f0cd201642248023000216fc0048a8714be294c27b856a8013000408d8ee51d7613dc01b40058022002c0088013000e0054002800d0012005400b801909ee008a00cc0010096016c2f883611fdd005e00085bf0b6600b427b8b8280130044003802b0c36112400a800d00b20014025801300123fac81281b1116200b2004c00100b6017402f856b0011004e0018013002e00948a2801900d601a403380ef0a79006600d8142802f012c00f802112aa01a4005801f0096) (ReplayFast.packedGroup 0 0x4c33f8007000a19a400180010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31172 : (runProg 6 (evenMask 217) (s31172,get4 s31172 0) p31172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4322 u91 91),(R Z7828 u116 116),(R u1 Z3 1)⟩,⟨(R u20 Z973 20),(R Z5405 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,(R (R Z5872 u120 120) u127 127),Z1833,Z1833⟩,⟨(R (R Z2901 u40 40) u54 54),Z6849,(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4591,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z6268,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7032 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u74 Z472 74),Z4971,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1365,(R Z5639 u117 117),Z1365,Z1365⟩,⟨(R u12 Z2258 12),(R Z6528 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3563,(R Z7360 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),(R Z5273 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5767 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R Z6762 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3787,Z7589,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R Z5423 u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1868 u116 116),Z6000,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),Z6870,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z290,Z4676,Z290,Z290⟩,⟨(R u71 Z1172 71),Z5516,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z6328 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,Z7202,Z3339,Z3339⟩⟩,⟨⟨(R Z541 u76 76),(R Z5028 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 Z1412 20),(R Z5669 u120 120),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6604,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3596,(R Z7449 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z770 12),(R Z5303 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1726,(R Z5793 u120 120),Z1726,Z1726⟩,⟨(R Z2663 u116 116),(R Z6786 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3841,(R Z7632 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4460 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1060,(R Z5441 u91 91),Z1060,Z1060⟩,⟨(R Z1922 u117 117),Z6072,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3022 57),Z6925,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4711 u117 117) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5557,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6394 u116 116),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3437,Z7244,Z3437,Z3437⟩⟩,⟨⟨Z602,Z5195,Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5699 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2429 112),(R Z6668 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3670,Z7497,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5324 u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R (R Z5815 u120 120) u127 127),Z1758,Z1758⟩,⟨Z2680,Z6807,Z2680,Z2680⟩,⟨Z3967,(R Z7732 u116 116),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4514,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5475 u91 91),Z1105,Z1105⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨(R (R Z3119 u116 116) u128 128),Z6970,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4923,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5584 u120 120),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2232,Z6456,Z2232,Z2232⟩,⟨Z3505,(R Z7276 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z644,Z5227,Z644,Z644⟩,⟨(R Z1600 u91 91),Z5730,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z7531,Z3733,Z3733⟩⟩,⟨⟨(R Z912 u84 84),(R Z5372 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨Z2825,Z6828,Z2825,Z2825⟩,⟨(R Z4239 u117 117),(R Z7768 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4340 u91 91),(R Z7842 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),(R Z5409 u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1843 u40 40),Z5968,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2945 57),Z6855,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4604,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5503 u91 91) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6288 u116 116),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3318,Z7184,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z484 74),(R Z4978 u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u12 Z1397 12),(R Z5644 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2271,Z6560,Z2271,Z2271⟩,⟨Z3569,(R Z7401 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z5277,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5779 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6768,Z2623,Z2623⟩,⟨Z3805,Z7594,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4406 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z995 20),(R (R Z5428 u91 91) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,⟨(R u121 Z2961 121),Z6880,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,Z4688,Z295,Z295⟩,⟨Z1182,(R Z5520 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,Z7206,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z552 12),(R Z5046 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1442 u84 84) u91 91),(R Z5677 u120 120),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨Z2336,Z6620,Z2336,Z2336⟩,⟨Z3632,(R Z7457 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5307 u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,(R Z5803 u117 117),Z1740,Z1740⟩,⟨Z2668,(R Z6792 u80 80),Z2668,Z2668⟩,⟨Z3861,Z7645,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R (R Z5453 u91 91) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6096 u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z6946,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4719 u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z5564,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u110 110),Z6408,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3445,Z7250,Z3445,Z3445⟩⟩,⟨⟨Z609,(R Z5207 u127 127),Z609,Z609⟩,⟨Z1499,(R Z5703 u117 117),Z1499,Z1499⟩,⟨Z2438,Z6700,Z2438,Z2438⟩,⟨Z3679,Z7508,Z3679,Z3679⟩⟩,⟨⟨(R u20 Z875 20),Z5340,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1762,(R Z5828 u117 117),Z1762,Z1762⟩,⟨(R u20 Z2684 20),Z6811,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨(R Z4063 u91 91),(R Z7739 u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4531,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1112,(R Z5479 u91 91),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z6224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6988,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4935,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u74 Z1317 74),(R Z5595 u120 120),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2238,Z6472,Z2238,Z2238⟩,⟨Z3517,(R Z7292 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z650,Z5235,Z650,Z650⟩,⟨(R (R Z1604 u91 91) u127 127),Z5745,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2576,(R Z6749 u80 80),Z2576,Z2576⟩,⟨Z3739,(R Z7566 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z916 u84 84),Z5380,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1814,(R (R Z5859 u117 117) u127 127),Z1814,Z1814⟩,⟨Z2836,Z6835,Z2836,Z2836⟩,⟨(R Z4254 u91 91),(R Z7785 u116 116),(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4354 u91 91) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z981 20),(R Z5415 u120 120),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1848,Z5976,Z1848,Z1848⟩,⟨(R u121 Z2949 121),Z6860,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z265,(R Z4618 u127 127),Z265,Z265⟩,⟨(R u7 Z1149 7),(R (R (R Z5507 u91 91) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6300 u80 80),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z3322,(R Z7189 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4989,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u20 Z1403 20),(R Z5650 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u112 Z2279 112),Z6572,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3575,(R Z7412 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),Z5283,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5783 u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6775,Z2652,Z2652⟩,⟨Z3823,Z7599,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4418 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5432 u91 91),Z1038,Z1038⟩,⟨Z1894,Z6036,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6903,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4696 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1200 20),(R Z5538 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z7216,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z556 12),(R Z5050 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5684 u120 120),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2346 u110 110),Z6640,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3645,(R (R Z7472 u80 80) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5311 u120 120) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,(R Z5807 u117 117),Z1746,Z1746⟩,⟨Z2672,Z6796,Z2672,Z2672⟩,⟨Z3866,(R Z7671 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨Z1079,(R Z5462 u91 91),Z1079,Z1079⟩,⟨(R u104 Z1951 104),(R Z6176 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3058 121),Z6955,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4724 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z5576 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z3455,Z7256,Z3455,Z3455⟩⟩,⟨⟨Z623,(R Z5213 u91 91),Z623,Z623⟩,⟨Z1560,(R Z5707 u127 127),Z1560,Z1560⟩,⟨Z2507,Z6714,Z2507,Z2507⟩,⟨Z3712,Z7513,Z3712,Z3712⟩⟩,⟨⟨Z895,(R Z5349 u120 120),Z895,Z895⟩,⟨Z1773,(R (R Z5832 u117 117) u120 120),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z6817,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4091,Z7750,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4551 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R (R Z5485 u91 91) u120 120),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z6236 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3217 64),Z6994,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z387,(R Z4952 u91 91),Z387,Z387⟩,⟨Z1346,(R Z5607 u127 127),Z1346,Z1346⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨Z3524,Z7311,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5245,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u64 Z1615 64),Z5756,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6753,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z7575,Z3775,Z3775⟩⟩,⟨⟨Z943,Z5385,Z943,Z943⟩,⟨Z1818,(R (R Z5863 u117 117) u120 120),Z1818,Z1818⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6840,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4294,Z7799,Z4294,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4364 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z985 20),(R Z5419 u91 91),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1855 104),Z5988,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,Z4644,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5511,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z6312 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7198 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5660 u120 120),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2292 u76 76),Z6592,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3591,(R (R Z7442 u80 80) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R Z5291 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R (R Z5787 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2659,(R Z6782 u80 80),Z2659,Z2659⟩,⟨Z3833,Z7612,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4454 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5437 u91 91),Z1047,Z1047⟩,⟨Z1902,Z6052,Z1902,Z1902⟩,⟨Z3018,(R Z6915 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5549,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2138,Z6372,Z2138,Z2138⟩,⟨Z3390,Z7223,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z566 12),(R Z5054 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5694 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2425 u48 48),Z6652,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3656,Z7490,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z5318 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,(R (R Z5811 u117 117) u120 120),Z1753,Z1753⟩,⟨(R u20 Z2676 20),Z6802,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3886,(R Z7695 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4503 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5469 u91 91) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,⟨(R u64 Z3089 64),Z6962,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4729 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u91 91),(R Z5580 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,Z6440,Z2220,Z2220⟩,⟨Z3470,(R Z7263 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z5220 u91 91),Z631,Z631⟩,⟨Z1577,(R Z5716 u127 127),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z7521,Z3718,Z3718⟩⟩,⟨⟨Z908,(R Z5360 u120 120),Z908,Z908⟩,⟨Z1791,(R (R Z5836 u120 120) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6821,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4211,Z7755,Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z194,Z4582,Z194,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5495 u91 91) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6252,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3231,Z7016,Z3231,Z3231⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4963 u91 91) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1358,(R Z5624 u127 127),Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z6508,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3531,Z7325,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5257 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5760 u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2607 u116 116),Z6757,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3782,Z7582,Z3782,Z3782⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5389 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1826,(R Z5868 u127 127),Z1826,Z1826⟩,⟨(R (R Z2876 u120 120) u127 127),Z6845,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4310 u127 127),(R Z7815 u116 116),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4330 u91 91),(R Z7830 u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z974 20),Z5406,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R u57 Z2939 57),Z6850,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4592,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5500 u91 91) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7174,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4975 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1394,(R Z5640 u120 120),Z1394,Z1394⟩,⟨(R u12 Z2262 12),Z6532,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3564,Z7367,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R Z5274 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6763,Z2613,Z2613⟩,⟨Z3789,Z7590,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z990 20),(R Z5425 u91 91),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6872 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4679 u117 117),Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5517 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z6336 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5032 u117 117),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5670,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6608,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,(R Z7450 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z775 12),(R Z5304 u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1729,Z5794,Z1729,Z1729⟩,⟨(R Z2664 u116 116),(R Z6789 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3854,Z7639,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5442 u91 91) u127 127),Z1070,Z1070⟩,⟨(R Z1923 u117 117),Z6076,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3030 57),Z6926,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4715 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5558 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z6396 u116 116),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3439,(R Z7246 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z603,Z5199,Z603,Z603⟩,⟨(R Z1496 u94 94),Z5700,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2431 112),Z6672,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3671,(R Z7499 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),(R Z5325 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,(R Z5816 u127 127),Z1759,Z1759⟩,⟨(R u20 Z2681 20),Z6808,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4054,Z7733,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z141,Z4518,Z141,Z141⟩,⟨Z1106,(R Z5476 u91 91),Z1106,Z1106⟩,⟨(R Z1975 u110 110),Z6208,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u128 128),Z6976,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4925,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z5585 u120 120) u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨Z2233,Z6460,Z2233,Z2233⟩,⟨Z3508,Z7277,Z3508,Z3508⟩⟩,⟨⟨Z646,(R Z5231 u117 117),Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5739 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6729 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,(R Z7537 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z913 u84 84),Z5374,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1803,(R Z5856 u127 127),Z1803,Z1803⟩,⟨Z2826,Z6829,Z2826,Z2826⟩,⟨(R Z4243 u120 120),Z7769,(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4346 u91 91),(R Z7851 u116 116),(R u1 Z17 1)⟩,⟨(R u20 Z978 20),(R (R Z5412 u117 117) u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1844 u40 40),(R Z5970 u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2946 57),Z6856,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4610 u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6292,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z3319,Z7185,Z3319,Z3319⟩⟩,⟨⟨(R u74 Z485 74),Z4979,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1398,(R Z5646 u127 127),Z1398,Z1398⟩,⟨(R u112 Z2273 112),(R Z6562 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3570,(R Z7403 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),Z5279,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5780 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6769,Z2632,Z2632⟩,⟨Z3806,(R Z7595 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4408 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z996 20),(R Z5429 u91 91),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1885,(R Z6022 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z6881 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R Z4690 u127 127),Z296,Z296⟩,⟨(R u20 Z1193 20),Z5524,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2121 121),(R Z6348 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,Z7207,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z553 12),(R Z5047 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5678,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2342 u110 110),Z6628,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3641,(R Z7461 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R Z5308 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R Z5804 u120 120),Z1741,Z1741⟩,⟨Z2669,Z6793,Z2669,Z2669⟩,⟨Z3862,(R Z7650 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4474,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1075 u117 117),(R Z5454 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6100,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z6949,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4720 u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5565 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3446,Z7253,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z5208 u91 91),Z615,Z615⟩,⟨Z1553,(R (R Z5704 u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2453 u127 127),Z6708,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3707,(R Z7510 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z877 20),Z5346,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1763,(R Z5829 u120 120),Z1763,Z1763⟩,⟨(R u20 Z2685 20),Z6812,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4069,Z7745,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4539 u117 117),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1114,(R (R Z5480 u91 91) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6226 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R Z6990 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4936 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u74 Z1322 74),Z5596,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2239,Z6480,Z2239,Z2239⟩,⟨Z3519,(R Z7296 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z651,Z5239,Z651,Z651⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5750 u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6750,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3754,Z7568,Z3754,Z3754⟩⟩,⟨⟨Z917,(R Z5381 u127 127),Z917,Z917⟩,⟨Z1815,(R Z5860 u120 120),Z1815,Z1815⟩,⟨Z2839,(R Z6837 u116 116),Z2839,Z2839⟩,⟨Z4275,(R Z7792 u116 116),Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4356 u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),(R (R Z5416 u120 120) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1849 104),Z5980,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2950 121),(R Z6861 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z267,(R Z4633 u117 117),Z267,Z267⟩,⟨(R u71 Z1158 71),(R (R Z5508 u91 91) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z6304 u80 80),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3323,(R Z7192 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4990 u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u12 Z1404 12),(R (R Z5651 u120 120) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u112 Z2280 112),Z6576,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3578,(R Z7413 u80 80),Z3578,Z3578⟩⟩,⟨⟨(R u71 Z745 71),(R Z5284 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,(R Z6777 u116 116),Z2656,Z2656⟩,⟨Z3824,Z7601,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4420 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1041,(R Z5433 u91 91),Z1041,Z1041⟩,⟨Z1895,Z6040,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4698 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,Z5540,Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7217,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5051 u117 117) u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2401,Z6644,Z2401,Z2401⟩,⟨Z3649,(R (R Z7484 u80 80) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z5312 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,(R Z5808 u120 120),Z1749,Z1749⟩,⟨(R u20 Z2673 20),Z6797,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3868,(R Z7676 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5463 u91 91) u127 127),Z1082,Z1082⟩,⟨(R u104 Z1953 104),Z6178,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6957 u116 116),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4726 u120 120) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z5577 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z5216 u91 91),Z625,Z625⟩,⟨Z1564,Z5708,Z1564,Z1564⟩,⟨(R u57 Z2509 57),(R Z6716 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,Z7515,Z3713,Z3713⟩⟩,⟨⟨Z897,Z5350,Z897,Z897⟩,⟨Z1787,(R Z5833 u117 117),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z6818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4104,Z7751,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4554,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5486 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6240,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u64 Z3219 64),Z6997,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4958 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,(R Z5614 u120 120),Z1347,Z1347⟩,⟨Z2244,Z6494,Z2244,Z2244⟩,⟨Z3527,Z7320,Z3527,Z3527⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5246 u127 127),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5757 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6754,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3776,Z7577,Z3776,Z3776⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5386 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1820,(R Z5864 u117 117),Z1820,Z1820⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6841,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4302 u120 120),(R Z7801 u116 116),(R Z4302 u120 120),(R Z4302 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4366 u91 91) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z5420 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1857 104),Z5990,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2954 121),Z6866,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,(R Z4646 u127 127),Z271,Z271⟩,⟨(R u71 Z1167 71),Z5512,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z6316 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z7199 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z503 12),(R Z5020 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u20 Z1409 20),Z5661,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2295,(R Z6596 u116 116),Z2295,Z2295⟩,⟨Z3593,(R Z7444 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z751 71),(R Z5300 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5788 u127 127),Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R Z6783 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3835,(R Z7621 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4456 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R Z5438 u91 91),Z1049,Z1049⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R u57 Z3019 57),Z6918,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4706 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5550 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6376,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,(R Z7225 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R (R Z5055 u120 120) u127 127),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5695 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u48 48),Z6658,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3661,Z7491,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z5319 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,(R Z5812 u117 117),Z1754,Z1754⟩,⟨Z2677,(R Z6804 u116 116),Z2677,Z2677⟩,⟨Z3927,(R Z7703 u116 116),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4504 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5470 u91 91) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6192,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3095 u58 58),Z6965,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4730 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R (R Z5581 u117 117) u120 120),Z1288,Z1288⟩,⟨Z2222,(R Z6444 u116 116),Z2222,Z2222⟩,⟨Z3471,Z7265,Z3471,Z3471⟩⟩,⟨⟨Z632,(R (R Z5221 u91 91) u127 127),Z632,Z632⟩,⟨Z1579,Z5720,Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,Z7523,Z3719,Z3719⟩⟩,⟨⟨Z909,(R Z5362 u127 127),Z909,Z909⟩,⟨Z1793,(R Z5837 u127 127),Z1793,Z1793⟩,⟨(R u126 Z2816 126),Z6822,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4219,(R Z7757 u116 116),Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5496 u91 91) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z6256,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3237 u61 61),Z7024,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4964 u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1359,(R Z5629 u120 120),Z1359,Z1359⟩,⟨(R u12 Z2252 12),Z6512,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3533,Z7326,Z3533,Z3533⟩⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5764 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z6758,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3783,Z7584,Z3783,Z3783⟩⟩,⟨⟨(R Z969 u91 91),(R Z5393 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1827,(R (R Z5869 u117 117) u120 120),Z1827,Z1827⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6846 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4311 u127 127),(R Z7817 u116 116),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4331 u91 91),(R Z7832 u116 116),(R u1 Z11 1)⟩,⟨(R u20 Z975 20),(R Z5407 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1838,Z5962,Z1838,Z1838⟩,⟨(R u57 Z2940 57),Z6852,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4598,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5501 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6280,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7175,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4976 u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1395,Z5641,Z1395,Z1395⟩,⟨(R u112 Z2269 112),Z6534,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3566,(R Z7386 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5777,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6765,Z2619,Z2619⟩,⟨Z3801,Z7591,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z992 20),(R Z5426 u91 91),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1873,Z6008,Z1873,Z1873⟩,⟨(R u121 Z2959 121),Z6878,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,(R Z4682 u120 120),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5518 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z6340 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5034,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1433,(R Z5671 u127 127),Z1433,Z1433⟩,⟨(R (R Z2320 u46 46) u61 61),Z6614,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,(R (R Z7451 u80 80) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z782 u48 48),Z5305,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1734,(R Z5795 u127 127),Z1734,Z1734⟩,⟨Z2665,(R Z6790 u80 80),Z2665,Z2665⟩,⟨Z3858,(R Z7641 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4466 u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1072 u117 117),(R (R Z5450 u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u57 Z3031 57),(R Z6930 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4716 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z5561,Z1235,Z1235⟩,⟨(R u74 Z2166 74),Z6400,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3441,Z7248,Z3441,Z3441⟩⟩,⟨⟨Z605,(R Z5205 u120 120),Z605,Z605⟩,⟨(R Z1497 u94 94),(R Z5701 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 Z2432 112),(R Z6694 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3674,Z7500,Z3674,Z3674⟩⟩,⟨⟨Z859,(R (R Z5326 u91 91) u127 127),Z859,Z859⟩,⟨Z1760,Z5826,Z1760,Z1760⟩,⟨(R u20 Z2682 20),Z6809,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4055,Z7734,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4519,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1108,(R (R Z5477 u91 91) u117 117),Z1108,Z1108⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u128 128),Z6978,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4928,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5586 u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨Z2236,Z6464,Z2236,Z2236⟩,⟨Z3509,(R Z7288 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z647,Z5233,Z647,Z647⟩,⟨(R (R Z1602 u91 91) u127 127),Z5741,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,Z6730,Z2560,Z2560⟩,⟨Z3737,Z7538,Z3737,Z3737⟩⟩,⟨⟨(R Z914 u84 84),(R Z5378 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1805,(R (R Z5857 u117 117) u120 120),Z1805,Z1805⟩,⟨Z2827,Z6830,Z2827,Z2827⟩,⟨Z4248,(R Z7774 u116 116),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u91 91),(R Z7852 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z979 20),(R Z5413 u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z1845 104),(R Z5972 u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z259,Z4614,Z259,Z259⟩,⟨(R u7 Z1146 7),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),(R Z6294 u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3320,(R Z7186 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z486 74),Z4983,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u12 Z1400 12),(R (R Z5647 u117 117) u120 120),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u112 Z2274 112),(R Z6564 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3572,(R Z7407 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z5280,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6770,Z2634,Z2634⟩,⟨Z3808,Z7596,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4411 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5430 u91 91) u127 127),Z1023,Z1023⟩,⟨Z1888,(R Z6024 u116 116),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R Z6883 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z297,(R Z4691 u127 127),Z297,Z297⟩,⟨(R u20 Z1195 20),(R Z5529 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2123 121),Z6352,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,Z7211,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z554 12),(R Z5048 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5679 u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2344 u110 110),Z6632,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3642,(R Z7465 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5309 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5805,Z1743,Z1743⟩,⟨(R u20 Z2670 20),Z6794,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3863,(R Z7658 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4478,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1076,(R Z5459 u91 91),Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6172,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6950,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4722 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),Z5572,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2198,Z6412,Z2198,Z2198⟩,⟨Z3452,Z7254,Z3452,Z3452⟩⟩,⟨⟨Z620,(R Z5209 u91 91),Z620,Z620⟩,⟨Z1554,(R Z5705 u120 120),Z1554,Z1554⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6710 u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3708,Z7511,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z879 20),Z5347,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1764,Z5830,Z1764,Z1764⟩,⟨(R u20 Z2686 20),Z6814,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z4079,(R Z7746 u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4543 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z5483 u91 91),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z6228 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z6991,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4949 u120 120),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u74 Z1328 74),(R Z5597 u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2240,Z6484,Z2240,Z2240⟩,⟨Z3521,(R Z7298 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z652,Z5241,Z652,Z652⟩,⟨Z1606,(R (R Z5751 u120 120) u127 127),Z1606,Z1606⟩,⟨(R (R Z2582 u54 54) u58 58),Z6751,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3756,Z7569,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z922 20),Z5382,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1816,(R (R Z5861 u120 120) u127 127),Z1816,Z1816⟩,⟨Z2848,Z6838,Z2848,Z2848⟩,⟨Z4278,Z7793,Z4278,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4358 u91 91) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z983 20),(R Z5417 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1851 104),Z5984,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2951 121),Z6862,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,(R Z4636 u117 117),Z268,Z268⟩,⟨(R u71 Z1161 71),Z5509,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6308 u80 80),Z2083,Z2083⟩,⟨Z3324,(R Z7193 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4994,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u20 Z1405 20),(R Z5652 u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2282,Z6580,Z2282,Z2282⟩,⟨Z3579,(R Z7419 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),(R Z5288 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,(R Z6779 u80 80),Z2657,Z2657⟩,⟨Z3829,Z7602,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5434 u91 91),Z1044,Z1044⟩,⟨Z1897,(R Z6044 u80 80),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6906,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4699 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5541 u127 127),Z1210,Z1210⟩,⟨Z2131,Z6362,Z2131,Z2131⟩,⟨Z3386,Z7218,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R Z5052 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1461,(R Z5686 u127 127),Z1461,Z1461⟩,⟨Z2412,(R Z6646 u116 116),Z2412,Z2412⟩,⟨Z3651,(R Z7485 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z5314 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5809,Z1750,Z1750⟩,⟨Z2674,Z6798,Z2674,Z2674⟩,⟨Z3875,(R Z7685 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4496,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5464 u91 91),Z1088,Z1088⟩,⟨(R u104 Z1954 104),Z6180,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3071,Z6960,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4727 u120 120) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R Z5578 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨Z3458,Z7261,Z3458,Z3458⟩⟩,⟨⟨Z628,(R (R Z5218 u91 91) u117 117),Z628,Z628⟩,⟨Z1566,(R Z5714 u120 120),Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,Z7518,Z3715,Z3715⟩⟩,⟨⟨Z899,(R Z5351 u127 127),Z899,Z899⟩,⟨Z1788,(R (R Z5834 u117 117) u127 127),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z6819,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4111 u120 120),(R Z7752 u116 116),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4566,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5487 u91 91) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6244,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u64 Z3220 64),(R Z6999 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4961 u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1349,(R Z5616 u127 127),Z1349,Z1349⟩,⟨Z2245,Z6500,Z2245,Z2245⟩,⟨Z3528,Z7322,Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5255 u120 120),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1637,(R Z5758 u120 120),Z1637,Z1637⟩,⟨Z2593,Z6755,Z2593,Z2593⟩,⟨Z3778,Z7578,Z3778,Z3778⟩⟩,⟨⟨(R Z966 u84 84),(R Z5387 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,(R Z5866 u120 120),Z1821,Z1821⟩,⟨(R (R Z2874 u117 117) u120 120),Z6842,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4303 u120 120),(R Z7806 u116 116),(R Z4303 u120 120),(R Z4303 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4369,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z987 20),(R Z5421 u91 91),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨(R u121 Z2955 121),(R Z6867 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4648 u127 127),Z287,Z287⟩,⟨(R u71 Z1169 71),Z5513,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6320 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7200 u80 80) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z519,Z5024,Z519,Z519⟩,⟨(R u12 Z1410 12),Z5663,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2310,Z6598,Z2310,Z2310⟩,⟨Z3594,(R Z7445 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z754 u80 80),Z5301,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1723,Z5791,Z1723,Z1723⟩,⟨(R Z2661 u116 116),(R Z6784 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3837,Z7622,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4458 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R (R Z5439 u91 91) u117 117),Z1051,Z1051⟩,⟨(R Z1920 u117 117),Z6060,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4707 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5555 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z6380,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R Z5056 u127 127),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1485,Z5696,Z1485,Z1485⟩,⟨Z2427,Z6660,Z2427,Z2427⟩,⟨Z3663,Z7494,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R Z5321 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R (R Z5813 u117 117) u127 127),Z1755,Z1755⟩,⟨Z2678,Z6805,Z2678,Z2678⟩,⟨(R Z3963 u120 120),Z7704,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5471 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1963 104),Z6194,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3107,Z6967,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R Z4731 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5582 u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2224,Z6448,Z2224,Z2224⟩,⟨Z3472,Z7269,Z3472,Z3472⟩⟩,⟨⟨Z635,Z5222,Z635,Z635⟩,⟨Z1581,Z5723,Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6721,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3721,Z7524,Z3721,Z3721⟩⟩,⟨⟨Z910,(R Z5370 u120 120),Z910,Z910⟩,⟨Z1794,(R Z5853 u117 117),Z1794,Z1794⟩,⟨(R u126 Z2818 126),Z6825,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4224,(R Z7764 u116 116),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4586 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5497 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7025 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4965 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R Z5631 u127 127),Z1363,Z1363⟩,⟨Z2256,Z6520,Z2256,Z2256⟩,⟨Z3534,Z7329,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z5267 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5765 u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2610 u116 116),Z6760,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3784,(R Z7586 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u20 Z971 20),(R Z5394 u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1828,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1828,Z1828⟩,⟨Z2885,Z6847,Z2885,Z2885⟩,⟨(R Z4313 u91 91),(R Z7821 u116 116),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4334 u91 91),(R Z7840 u116 116),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R Z5408 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1839 u40 40),Z5964,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2941 57),(R Z6854 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4599,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5502 u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6284,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7179,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u74 Z483 74),Z4977,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u20 Z1396 20),(R Z5642 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2270,Z6536,Z2270,Z2270⟩,⟨Z3568,(R Z7398 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),(R Z5276 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z5778 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6767,Z2620,Z2620⟩,⟨Z3803,Z7593,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z994 20),(R (R Z5427 u91 91) u117 117),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1876,Z6016,Z1876,Z1876⟩,⟨(R u121 Z2960 121),(R Z6879 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4683 u120 120),Z294,Z294⟩,⟨Z1177,Z5519,Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z551 12),(R Z5035 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5676 u117 117),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2334,Z6616,Z2334,Z2334⟩,⟨Z3620,(R Z7452 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z811,(R Z5306 u127 127),Z811,Z811⟩,⟨Z1735,Z5802,Z1735,Z1735⟩,⟨Z2667,(R (R Z6791 u80 80) u116 116),Z2667,Z2667⟩,⟨Z3859,Z7644,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4467 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R (R Z5451 u91 91) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z6931,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4718 u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5562 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u74 Z2177 74),Z6404,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3443,Z7249,Z3443,Z3443⟩⟩,⟨⟨Z606,Z5206,Z606,Z606⟩,⟨(R Z1498 u94 94),(R (R Z5702 u117 117) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2434 112),(R Z6696 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3677,Z7506,Z3677,Z3677⟩⟩,⟨⟨Z864,(R Z5339 u127 127),Z864,Z864⟩,⟨Z1761,(R Z5827 u127 127),Z1761,Z1761⟩,⟨Z2683,Z6810,Z2683,Z2683⟩,⟨Z4056,Z7737,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4530,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1109,(R (R Z5478 u91 91) u120 120),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z6220,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4929,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1316,Z5590,Z1316,Z1316⟩,⟨Z2237,Z6468,Z2237,Z2237⟩,⟨Z3512,Z7289,Z3512,Z3512⟩⟩,⟨⟨Z649,(R Z5234 u127 127),Z649,Z649⟩,⟨(R Z1603 u127 127),(R Z5742 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2563,Z6748,Z2563,Z2563⟩,⟨Z3738,(R Z7562 u116 116),Z3738,Z3738⟩⟩,⟨⟨Z915,(R Z5379 u120 120),Z915,Z915⟩,⟨Z1813,(R Z5858 u117 117),Z1813,Z1813⟩,⟨Z2830,Z6832,Z2830,Z2830⟩,⟨(R Z4251 u127 127),(R Z7780 u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4352 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R (R Z5414 u117 117) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1846,Z5974,Z1846,Z1846⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6859,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z262,Z4616,Z262,Z262⟩,⟨(R u7 Z1148 7),(R (R Z5506 u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6296 u80 80),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3321,(R Z7188 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z4987 u117 117),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5649 u117 117) u127 127),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2276,Z6568,Z2276,Z2276⟩,⟨Z3574,(R (R Z7409 u80 80) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),(R Z5282 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5782 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6772,Z2635,Z2635⟩,⟨Z3809,Z7598,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,Z4416,Z35,Z35⟩,⟨Z1032,(R Z5431 u91 91),Z1032,Z1032⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R u121 Z2964 121),Z6901,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z298,(R Z4694 u117 117),Z298,Z298⟩,⟨Z1197,(R Z5531 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z6356,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7213 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z555 12),Z5049,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5683 u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2345 u110 110),Z6638,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3644,(R (R Z7466 u80 80) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R Z5310 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R Z5806 u127 127),Z1744,Z1744⟩,⟨Z2671,Z6795,Z2671,Z2671⟩,⟨Z3864,(R Z7665 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4484,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5461 u91 91) u120 120),Z1077,Z1077⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6174 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z6953,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4723 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),Z5575,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3454,(R Z7255 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z5212 u91 91),Z621,Z621⟩,⟨Z1557,(R (R Z5706 u120 120) u127 127),Z1557,Z1557⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z6712 u116 116),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3710,Z7512,Z3710,Z3710⟩⟩,⟨⟨Z882,(R Z5348 u117 117),Z882,Z882⟩,⟨Z1765,(R Z5831 u127 127),Z1765,Z1765⟩,⟨Z2735,(R Z6816 u116 116),Z2735,Z2735⟩,⟨Z4083,Z7747,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4548,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,(R (R Z5484 u91 91) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z6232,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6993,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4951 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1336 u94 94),Z5606,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,(R Z6488 u116 116),Z2241,Z2241⟩,⟨Z3522,Z7308,Z3522,Z3522⟩⟩,⟨⟨Z654,(R Z5244 u120 120),Z654,Z654⟩,⟨Z1614,(R Z5752 u127 127),Z1614,Z1614⟩,⟨(R Z2584 u58 58),Z6752,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,Z7572,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z926 20),Z5384,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1817,(R Z5862 u127 127),Z1817,Z1817⟩,⟨Z2850,Z6839,Z2850,Z2850⟩,⟨Z4279,(R Z7796 u116 116),Z4279,Z4279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4362 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z984 20),(R Z5418 u91 91),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1853,Z5986,Z1853,Z1853⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,(R Z4639 u120 120),Z269,Z269⟩,⟨(R u71 Z1163 71),Z5510,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z6310 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7194 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5010,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u12 Z1406 12),(R Z5659 u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u112 Z2285 112),Z6588,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3589,(R (R Z7421 u80 80) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),Z5290,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5786 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z6780 u80 80),Z2658,Z2658⟩,⟨Z3830,(R Z7603 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5435 u91 91),Z1046,Z1046⟩,⟨Z1899,Z6048,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6907,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4700 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5548 u120 120),Z1222,Z1222⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5053 u117 117) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5693,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R Z6648 u116 116),Z2413,Z2413⟩,⟨Z3653,Z7489,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z845 65),(R Z5315 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,(R Z5810 u127 127),Z1752,Z1752⟩,⟨(R u20 Z2675 20),Z6799,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3881,Z7688,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4502 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5465 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1956,Z6184,Z1956,Z1956⟩,⟨(R u64 Z3088 64),Z6961,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z334,(R (R Z4728 u120 120) u127 127),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6436,Z2219,Z2219⟩,⟨Z3469,Z7262,Z3469,Z3469⟩⟩,⟨⟨Z629,(R (R Z5219 u91 91) u120 120),Z629,Z629⟩,⟨Z1574,Z5715,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,(R Z7520 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z907,Z5355,Z907,Z907⟩,⟨Z1790,(R Z5835 u120 120),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6820,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4116,Z7753,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4579 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5494 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6248,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u64 Z3221 64),Z7003,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4962 u91 91) u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1352,(R Z5622 u120 120),Z1352,Z1352⟩,⟨(R u12 Z2246 12),Z6504,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3530,Z7323,Z3530,Z3530⟩⟩,⟨⟨(R u74 Z683 74),Z5256,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5759,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2605,Z6756,Z2605,Z2605⟩,⟨Z3780,Z7581,Z3780,Z3780⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5388,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1822,(R (R Z5867 u120 120) u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6844,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4308,(R Z7813 u116 116),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z988 20),(R Z5422 u91 91),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u104 Z1862 104),Z5996,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2956 121),Z6868,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,Z4674,Z288,Z288⟩,⟨(R u71 Z1171 71),Z5515,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z6324 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,(R Z7201 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5027,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5668 u117 117),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6600,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3595,(R Z7446 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z759 12),(R Z5302 u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1724,(R Z5792 u117 117),Z1724,Z1724⟩,⟨(R Z2662 u116 116),(R Z6785 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3840,(R Z7628 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4459 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1054,(R (R Z5440 u91 91) u120 120),Z1054,Z1054⟩,⟨(R Z1921 u117 117),Z6068,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4708 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R Z5556 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2160 u10 10) u58 58),Z6392,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨Z3428,Z7234,Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z5193 u91 91),Z599,Z599⟩,⟨Z1487,(R Z5698 u117 117),Z1487,Z1487⟩,⟨(R u112 Z2428 112),Z6664,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3666,Z7495,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5323 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5814 u120 120),Z1757,Z1757⟩,⟨(R u20 Z2679 20),Z6806,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3966,(R Z7728 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5472 u91 91) u127 127),Z1103,Z1103⟩,⟨(R u104 Z1966 104),Z6196,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6969 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4732 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R Z5583 u117 117) u127 127),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2225,Z6452,Z2225,Z2225⟩,⟨Z3501,(R Z7270 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z641,Z5223,Z641,Z641⟩,⟨Z1582,(R Z5724 u127 127),Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z6722,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3722,(R Z7529 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R Z911 u84 84),Z5371,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1797,(R Z5854 u120 120),Z1797,Z1797⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6827 u116 116),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4231,Z7765,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4590,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5498 u91 91) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7026,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4967,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z5638,Z1364,Z1364⟩,⟨(R u12 Z2257 12),Z6524,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3550,(R Z7330 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),Z5268,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨Z2611,Z6761,Z2611,Z2611⟩,⟨Z3786,Z7588,Z3786,Z3786⟩⟩,⟨⟨(R u20 Z972 20),(R Z5396 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1832,(R (R Z5871 u117 117) u127 127),Z1832,Z1832⟩,⟨(R u64 Z2887 64),Z6848,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R Z4316 u91 91),Z7822,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31172 ok31172)
