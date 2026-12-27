import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s33121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1117018059967332363) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 9150611991234194735176) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 909815095591780384) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 900814488306352172) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769924) (lf 1103475376589717516) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648378493358686254) (lf 765696606027989018) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403094675) (lf 100064886702132) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 918836583665713204) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531287651155091538) (lf 7674521149379438624776) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17114783975) (lf 891820490707484740) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073901723) (lf 1116994971498381370) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308705) (lf 9371900852629469298742) (lf 12819308705) (lf 12819308705)) (node (lf 6241869909) (lf 855765302456598540) (lf 6241869909) (lf 6241869909)) (lf 3227927))) (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8412490000317058220056) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 9150611993433217990732) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 91269398069286) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918813498284261508) (lf 774702701744422923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468967) (lf 9371765739143089799212) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 134702523777060) (lf 14027448523) (lf 14027448523)) (node (lf 16040730801) (lf 891800694129475616) (lf 16040730801) (lf 16040730801))) (node (node (lf 116558434312324) (lf 123154631229492) (lf 116558434312324) (lf 116558434312324)) (node (lf 136351858475160) (lf 1008918473160097844) (lf 136351858475160) (lf 136351858475160)) (node (lf 1630359) (lf 7010501413119470108680) (lf 1630359) (lf 1630359)) (node (lf 1007725) (lf 1071964470836527172) (lf 1007725) (lf 1007725))) (node (node (lf 6375612447) (lf 1117002668079775816) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8412616119798322495546) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 7010456379322219577356) (lf 1826911) (lf 1826911)) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667527847972) (lf 9150404799263056248856) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410416455883) (lf 9371981933915436531796) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 999907978860281926) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 981868290710913048) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 8043699245025388494892) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 1103490772168654896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 882806693040783396) (lf 679987) (lf 679987))) (node (node (lf 6715326495144419672198) (lf 954863182198259723) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295844155546) (lf 1035951066443415604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1646745) (lf 7674638242969750470664) (lf 1646745) (lf 1646745)) (lf 140203773386943)) (node (node (lf 14966841503) (lf 1026937269984591883) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 9371927876426256826426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 101164465848332) (lf 14967070927) (lf 14967070927)) (lf 3506477))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 9371981942711529554020) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121032777) (lf 882787997316579350) (lf 8121032777) (lf 8121032777))) (node (node (lf 5436088337) (lf 837764098019508268) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 8486529189186280128556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 666609719791681544) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 882806693175001126) (lf 958549) (lf 958549))) (node (node (lf 101715094446217) (lf 900822189384204346) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 8265042165009354391606) (lf 12819292335) (lf 12819292335)) (node (lf 104576584816600607743361050) (lf 7453376393276635529224) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761)) (node (node (lf 11208532131) (lf 1117012563415990362) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 8043735289215570313288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321437) (lf 82473305047062) (lf 15101321437) (lf 15101321437)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 1117019159478976519) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 9372062992111659581512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 792723704303190052) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 1008900880973856812) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989720716) (lf 90169886597156) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089199) (lf 891797395594592282) (lf 2089199) (lf 2089199))) (node (node (lf 12013723795) (lf 109960223064116) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1116994970222805044) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916693) (lf 6272586614173472079880) (lf 14295916693) (lf 14295916693)) (node (lf 16577781943) (lf 108864000032838) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983952621706) (lf 918844284475113544) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685025441) (lf 9371927874227233570870) (lf 12685025441) (lf 12685025441)) (node (lf 6510321741) (lf 936830095749414924) (lf 6510321741) (lf 6510321741)) (lf 3408153))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 900803493190074392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 9372062994310682837068) (lf 13490512009) (lf 13490512009)) (node (lf 61029942616103) (lf 104465953882174) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 819738698689216523) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 8264979109117012951084) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1103490771363348516) (lf 13893198023) (lf 13893198023)) (node (lf 15973613744) (lf 828753601907441700) (lf 15973613744) (lf 15973613744))) (node (node (lf 84022336846697872777953286) (lf 126450682724363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 1144026463994478644) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14966907031) (lf 6272640657369000624136) (lf 14966907031) (lf 14966907031)) (lf 1711434936395595868)) (node (node (lf 4228112407) (lf 954875280517398604) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 828752500785184780) (lf 69825364451407) (lf 69825364451407)) (lf 3359011))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 8043618169236979400728) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698520779) (lf 9150593986731289870426) (lf 14698520779) (lf 14698520779)) (node (lf 1108012517094375590) (lf 114359142252624) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 1008889885857349643) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 134703463465030) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 8191210142822503530532) (lf 2007251) (lf 2007251))) (node (node (lf 153933775577096) (lf 1008906381149601846) (lf 153933775577096) (lf 153933775577096)) (node (lf 12685107373) (lf 1117018059967332404) (lf 12685107373) (lf 12685107373)) (node (lf 15101239449) (lf 891813890416492552) (lf 15101239449) (lf 15101239449)) (lf 140203706269886)) (node (node (lf 6509830169) (lf 1117009264881107028) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 9371954898024021098554) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612319) (lf 891789699013197836) (lf 140202699612319) (lf 140202699612319)) (lf 3473717))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964941) (lf 8265096191712208519192) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 1103469878763061256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15235375275) (lf 6125057707475405668378) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9371981911925203976236) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 720657313366802440) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 999900283486847014) (lf 2007253) (lf 2007253))) (node (node (lf 12416458905) (lf 954865381221548043) (lf 12416458905) (lf 12416458905)) (node (lf 17114325151) (lf 9371846809433940754486) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 7674755336560062316552) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 11476983971) (lf 1144034161448697946) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 9150539933640156676168) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025113761) (lf 101165405732890) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1144040757645852683) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9371900864724097204300) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304280644) (lf 936838892379308068) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217674757) (lf 3441023) (lf 42334217674757) (lf 42334217674757)) (node (lf 3288719403) (lf 1144008871808237612) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 107762072641604) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 7231862355198526914592) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 116557292929076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 981894675969933364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 693629116385280008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 7305793463174249873470) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825421850) (lf 981894679258415176) (lf 156136825421850) (lf 156136825421850)) (node (lf 104466222547104) (lf 9371972910223507357750) (lf 104466222547104) (lf 104466222547104)) (node (lf 761933) (lf 5682272791614206427148) (lf 761933) (lf 761933)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 1008889885857579032) (lf 7046750245) (lf 7046750245)) (node (lf 14027399305) (lf 9371927890719907987540) (lf 14027399305) (lf 14027399305)) (node (lf 108203214782563847118798886) (lf 122058139926622) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590002182) (lf 837753102903230488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7527172396562072010796) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 134702523793446) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 6494019616045590200356) (lf 974947) (lf 974947))) (node (node (lf 10268893331) (lf 139647037456436) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1117009263874179124) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843413) (lf 7305658325498614562824) (lf 1843413) (lf 1843413)) (lf 16376365244)) (node (node (lf 10805829783) (lf 1008918476045942860) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 9371864826031473524794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 7231871351402665394188) (lf 15101321435) (lf 15101321435)) (lf 3457321))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 9150422813661565763608) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9371972930014716657754) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 828747003898052630) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1140957193) (lf 1116976279532273688) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 8486457131592242069548) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1103490773510832196) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 8191291207615796346916) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1026920779927552054) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 1144050653250650164) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101141145) (lf 7305766411889671651336) (lf 15101141145) (lf 15101141145)) (lf 3252619)) (node (node (lf 10805780625) (lf 1144030862041055243) (lf 10805780625) (lf 10805780625)) (node (lf 125907840344261) (lf 9372062984415078187066) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1071933684510949388) (lf 1843297) (lf 1843297)) (lf 3408183))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292772) (lf 9150566928849641881624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301387) (lf 1103486371437723656) (lf 121510062301387) (lf 121510062301387)) (node (lf 15168258218) (lf 7010501423015074758682) (lf 15168258218) (lf 15168258218))) (node (node (lf 14026940553) (lf 1026915282100977708) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 918834384642424884) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 101165002981384) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 882796793409601574) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 1008908580172857402) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866543) (lf 8412634131997808754742) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410684874907) (lf 675621317361451020) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 15235113123) (lf 1035951066443415563) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 8486484168583169130568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 909811797056897050) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 1144050654123114616) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259970569) (lf 9371927886321861476428) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304034852) (lf 792724803814817830) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112709673787525) (lf 9060122635) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 134700241584150) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 855785095008075808) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 119856096297012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 1117002666804314164) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 720650714149552136) (lf 1827015) (lf 1827015)) (node (lf 136905708437688) (lf 891820485338775620) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302559) (lf 1035937874518523976) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 7527172404258653405242) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 6125012663782550487052) (lf 15101305045) (lf 15101305045)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 1143997876691959832) (lf 3288637449) (lf 3288637449)) (node (lf 50032947060803) (lf 9371954912317672259668) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143526567) (lf 909834886801080388) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 918817891967762443) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 8486403088396713525292) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1103478677137915946) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007699) (lf 828759099465662500) (lf 1007699) (lf 1007699))) (node (node (lf 100615985488019) (lf 900819990092513334) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911211163) (lf 1035947767908483124) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843401) (lf 7674611221371986198536) (lf 1843401) (lf 1843401)) (lf 14093884496544902529086)) (node (node (lf 12819095707) (lf 1117004867103031372) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114603743) (lf 765688909446594572) (lf 17114603743) (lf 17114603743)) (lf 3326251))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 8043681219631762702360) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 9150612004428334268512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274569) (lf 7674593214670058078230) (lf 7047274569) (lf 7047274569))) (node (node (lf 2214731785) (lf 94561490010123) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 107759992111172) (lf 15101206729) (lf 15101206729)) (node (lf 1108019663920054450) (lf 828759099599880230) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10268893321) (lf 1116992772206690358) (lf 10268893321) (lf 10268893321)) (node (lf 12819325111) (lf 8412553067204515938358) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 7305793433487435923464) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 1335331) (lf 1008926172627337306) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 8412634141893413404744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348640) (lf 747680011448008726) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391803))) (node (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 9150620972045170425880) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 134699302060040) (lf 121510062301381) (lf 121510062301381)) (node (lf 1639370194458083372) (lf 747682207518474266) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 1035927976698888244) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 936830095480979464) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 101166881767472) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738740763) (lf 1035930175722176523) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 8043735279319965663286) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 990912328639266970) (lf 747678911399510028) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260687)) (node (node (lf 6778363941) (lf 1144037459983581280) (lf 6778363941) (lf 6778363941)) (node (lf 13893181639) (lf 8486511190180933402696) (lf 13893181639) (lf 13893181639)) (node (lf 1876195) (lf 101165808386080) (lf 1876195) (lf 1876195)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1117018061242564708) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 9371972920119112007752) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 999887088139354144) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3441021) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 918828887084269612) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 855760903269236748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1648386740299874350) (lf 855785094605422618) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12013707411) (lf 102263641554996) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 981886979388424244) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531287650685304900) (lf 8191029983444245594120) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089207) (lf 936856486981271620) (lf 2089207) (lf 2089207))) (node (node (lf 120409073868947) (lf 1144016568389681163) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819243169) (lf 8265123229802647207990) (lf 12819243169) (lf 12819243169)) (node (lf 6241869901) (lf 882786900220870668) (lf 6241869901) (lf 6241869901)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 9150359763266782461976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 9371972922318135263308) (lf 110514274869385) (lf 110514274869385)) (node (lf 134155788124324) (lf 101166479474730) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7527046280383705464964) (lf 83571943833624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 7379535393577343860780) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 101166076616740) (lf 14027448519) (lf 14027448519)) (node (lf 1949904) (lf 936836690403262496) (lf 1949904) (lf 1949904))) (node (node (lf 1237015) (lf 125351036878859) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1026932871938015284) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 7305649318299359805448) (lf 2023575) (lf 2023575)) (node (lf 1007709) (lf 936857581124190278) (lf 1007709) (lf 1007709))) (node (node (lf 2080595991) (lf 1144024265575612488) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 9150485882748046737466) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 1333122666856742920) (lf 7379535382582227583000) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893214411) (lf 9372062998708729348180) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 108861584113734) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 981868287690473483) (lf 1302663) (lf 1302663)) (node (lf 1450157) (lf 8412634126500250615852) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502292496) (lf 1103503966308384816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 111830139851395718072385586) (lf 909828290805055524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 954863185889493046) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 1117015860944044084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2039961) (lf 792708308187611144) (lf 2039961) (lf 2039961)) (lf 140204243271902)) (node (node (lf 8191210140627843104918) (lf 1026937272601968724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 8412724206189379584058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 7231979437793722482700) (lf 17114587355) (lf 17114587355)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8043699234030272217112) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 9372063007504822370404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040878283) (lf 891795196571336726) (lf 16040878283) (lf 16040878283))) (node (node (lf 5436219409) (lf 918828891312324652) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 9150611975841031946284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107603027) (lf 6272523563778688778248) (lf 6107603027) (lf 6107603027)) (node (lf 958517) (lf 891813892429758502) (lf 958517) (lf 958517))) (node (node (lf 10268876937) (lf 918836583665713163) (lf 10268876937) (lf 10268876937)) (node (lf 12819292319) (lf 8412616117599299239990) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350227) (lf 7674737322161552801800) (lf 122610379350227) (lf 122610379350227)) (lf 3211529)) (node (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 720660612706992154) (lf 123710025212113) (lf 123710025212113)) (lf 3277119)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 1117019160485757030) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 8265096220299510841420) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162520133) (lf 101166076821540) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 1026915279751774252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 134701584121898) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 936833391868379162) (lf 1958095) (lf 1958095))) (node (node (lf 14161207443) (lf 109955995041803) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1144016568389681204) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804037) (lf 828747002958528520) (lf 14832804037) (lf 14832804037)) (node (lf 2023607) (lf 111063023288394) (lf 2023607) (lf 2023607))) (node (node (lf 981886983751221386) (lf 954873081225707592) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416589985) (lf 8412724203990356328502) (lf 12416589985) (lf 12416589985)) (node (lf 794717) (lf 999880490532716556) (lf 794717) (lf 794717)) (lf 3424537))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 918817891967991832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 8265123246295321624660) (lf 14027399365) (lf 14027399365)) (node (lf 57731273252903) (lf 107764488765508) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 819738704393715736) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 8412553061706957799468) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (node (lf 1704112) (lf 7010510435711887654948) (lf 1704112) (lf 1704112))) (node (node (lf 10256524826167014998022) (lf 136348502523956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 981901273039798324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577716375) (lf 6494001586253917896712) (lf 16577716375) (lf 16577716375)) (lf 2007261)) (node (node (lf 6375596055) (lf 981896878281670732) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8265060181606887161914) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 7010501415318493364236) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 8264979098121896673304) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 9371954915616207143002) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720617126) (lf 122055723647070) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 1026904286984699928) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 8043735273822407524396) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 134704134553680) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 855774096133701668) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 1008906378532012043) (lf 88520954929301) (lf 88520954929301)) (node (lf 1548461) (lf 1144039658134208564) (lf 1548461) (lf 1548461)) (node (lf 16711852233) (lf 909828288926007304) (lf 16711852233) (lf 16711852233)) (lf 1148553160883421374)) (node (node (lf 10625756950164884619280) (lf 1117009263874179083) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587343) (lf 8781541968785162420236) (lf 17114587343) (lf 17114587343)) (lf 3506485))) (node (node (node (lf 4899086345) (lf 3375481) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 8412670144302153367576) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1103472077786349576) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973761226) (lf 6272631660065350516762) (lf 15973761226) (lf 15973761226))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 9372062976718496792620) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 738671711876317192) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 101166210678822) (lf 2023543) (lf 2023543))) (node (node (lf 12416393353) (lf 954865384912748602) (lf 12416393353) (lf 12416393353)) (node (lf 105015911309487) (lf 7822338321638029361206) (lf 105015911309487) (lf 105015911309487)) (node (lf 121510733373595) (lf 936823496263729160) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 12013854883) (lf 1026943869403299936) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 9371900862525073948744) (lf 56629748359235) (lf 56629748359235)) (node (lf 15101305041) (lf 855768601528352794) (lf 15101305041) (lf 15101305041)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 1144040758518464614) (lf 3691307043) (lf 3691307043)) (node (lf 57729259986953) (lf 8265123241897275113548) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280612) (lf 999889287162609700) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5167751181) (lf 3506559) (lf 5167751181) (lf 5167751181)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 134703731605578) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 6272640670563140157472) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235091) (lf 116553870114827) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 1008916274136809524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 6272613635771236352008) (lf 1827027) (lf 1827027)) (node (lf 206716307161204) (lf 882809987549134910) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1279072873855795212) (lf 1008916276754251848) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 104465954111648) (lf 9150620988537844842550) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101305051) (lf 6051207673089068548108) (lf 15101305051) (lf 15101305051)) (lf 3277083))) (node (node (node (lf 1089541) (lf 3293535) (lf 1089541) (lf 1089541)) (node (lf 3288653833) (lf 1026904284635496472) (lf 3288653833) (lf 3288653833)) (node (lf 936859236700815496) (lf 8412724220483030745172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214755541699262988326) (lf 12349243496) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187979) (lf 900803497418096664) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7822320301741961707564) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 101166210834470) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 828755800930730020) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 139646432870411) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399583387) (lf 1144030862041055284) (lf 103916399583387) (lf 103916399583387)) (node (lf 1745097) (lf 7674593206973476683784) (lf 1745097) (lf 1745097)) (lf 2089087)) (node (node (lf 12819112095) (lf 1026932874555457612) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 8043735281518988918842) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 7453232280287582666764) (lf 123710025195727) (lf 123710025195727)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 9371783742546483036184) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 9150621008329054142554) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274597) (lf 6272631657866327261206) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731789) (lf 1116976279800709144) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 9150539918246993887276) (lf 3959840803) (lf 3959840803)) (node (lf 15101206733) (lf 891820486613844036) (lf 15101206733) (lf 15101206733)) (node (lf 1859795) (lf 936838889426518052) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349911) (lf 1035927978913873974) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705583) (lf 7379535399074901999670) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867118911640) (lf 7674701293364533772296) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3293443)) (node (node (lf 15100813465) (lf 1144030862913814612) (lf 15100813465) (lf 15100813465)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332689952801) (lf 693636815919464470) (lf 53332689952801) (lf 53332689952801)) (lf 3424567))) (node (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532857727317475340) (lf 9371927857734559154200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849541) (lf 1103489669972656136) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 738675008263716890) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 981884780365135924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794259) (lf 882786899952435208) (lf 1794259) (lf 1794259)) (node (lf 8523800679) (lf 7674737338654227218470) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 1008908580441292858) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866527) (lf 8486421108292781178934) (lf 140200551866527) (lf 140200551866527)) (node (lf 999920078253867210) (lf 693635715870965772) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162383)) (node (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 9150566955237920948296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859683) (lf 747685509006147616) (lf 1859683) (lf 1859683)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 774702702281457688) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 8412724216084984234060) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909316706469) (lf 101166211039270) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552868493) (lf 126452897726475) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1103472079396962336) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 882806692772347936) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558434312338) (lf 123151745187847) (lf 116558434312338) (lf 116558434312338)) (node (lf 16711622839) (lf 1144024264971190324) (lf 16711622839) (lf 16711622839)) (node (lf 2023647) (lf 6125057697579801018376) (lf 2023647) (lf 2023647)) (node (lf 1040507) (lf 909834883848290372) (lf 1040507) (lf 1040507))) (node (node (lf 2214846491) (lf 1035937872303685643) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 6272586616372495335436) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 7046832165) (lf 6863008534118911098904) (lf 7046832165) (lf 7046832165)) (node (lf 99739700883462732043010058) (lf 9150611997831264501844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 936856484565352516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 954846692946640920) (lf 1695889) (lf 1695889)) (node (lf 3288719405) (lf 9150485875051465343020) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 134702523875376) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007667) (lf 7010555471708161441828) (lf 1007667) (lf 1007667))) (node (node (lf 10671546515) (lf 900819990360948790) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 1117012562409111604) (lf 102816351084699) (lf 102816351084699)) (node (lf 2040033) (lf 828759097586614280) (lf 2040033) (lf 2040033)) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 981901276328181844) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9371900854828492554298) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321375) (lf 7010555458514021908492) (lf 15101321375) (lf 15101321375)) (lf 3391789))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 8265042148516679974936) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 9371972933313251541088) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 882806692101259286) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 94567328546860) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 134703328591940) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 7674638259462424887334) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1116992771199516683) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 7527172402059630149686) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961290) (lf 7674728314962298044424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3514795)) (node (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600452128) (lf 101165137297430) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440955))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 9372062965723380514840) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 134700107661324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6494019610548032061466) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 1116992771199516724) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 999880490264281096) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 882802290967740464) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738707987) (lf 1035930178205564986) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819341497) (lf 8265096208204882935862) (lf 12819341497) (lf 12819341497)) (node (lf 999919527894007962) (lf 765693309909024780) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293455)) (node (node (lf 3557072901) (lf 1035953267681312868) (lf 3557072901) (lf 3557072901)) (node (lf 127007486189767) (lf 9150593976835685220424) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 855771900063236128) (lf 15369789635) (lf 15369789635)) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 1144039658134208523) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859779) (lf 87970863185952) (lf 1859779) (lf 1859779))) (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 954857684640104492) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769868) (lf 882782501033508876) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 999900282681540634) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 1008908577555300404) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531287651155091524) (lf 675614717875765256) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17114783927) (lf 107764488405060) (lf 17114783927) (lf 17114783927))) (node (node (lf 837756402512576650) (lf 1144016569262653498) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685090993) (lf 8412697182392592056374) (lf 12685090993) (lf 12685090993)) (node (lf 761947) (lf 891794099475628044) (lf 761947) (lf 761947)) (lf 3293463))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 819738698689445912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 9150621000632472748108) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 101166882127920) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 83572212269080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702699) (lf 7822257251347178405932) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1103486373316771876) (lf 14966989007) (lf 14966989007)) (node (lf 1949872) (lf 6272640672762163413028) (lf 1949872) (lf 1949872))) (node (node (lf 30238247673875) (lf 125353654517812) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576050203) (lf 1035940071326974004) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005383) (lf 7674584199774221926408) (lf 14967005383) (lf 14967005383)) (node (lf 958573) (lf 999907975907491910) (lf 958573) (lf 958573))) (node (node (lf 4228112411) (lf 1144024264971190283) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9371846811632964010042) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701903) (lf 6125057699778824273932) (lf 69825498701903) (lf 69825498701903)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 7527109335172172431384) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412724223781565628506) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365720846534) (lf 936859783100235850) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695879) (lf 981868290979348504) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 8486421102795223040044) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502259728) (lf 134701986414640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 101166076461092) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768329) (lf 981884780365135883) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 1144037459110920244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101239497) (lf 855785093397463048) (lf 15101239497) (lf 15101239497)) (lf 140204243271870)) (node (node (lf 1318945) (lf 1035944471588290644) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 8486511182484352008250) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070879) (lf 855760901994168332) (lf 14967070879) (lf 14967070879)) (lf 3391797))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9150503878454858579992) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 9372063008604333998182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040878251) (lf 999881587628425238) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731940489) (lf 954857684640038919) (lf 9731940489) (lf 9731940489)) (node (lf 169332575739954) (lf 9371972904725949218860) (lf 169332575739954) (lf 169332575739954)) (node (lf 5704933443) (lf 7305541231908302716936) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 909828290939273254) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 918836587893719098) (lf 12416393365) (lf 12416393365)) (node (lf 17114325175) (lf 8486403093894271664182) (lf 17114325175) (lf 17114325175)) (node (lf 122610379350219) (lf 8191246156226359771144) (lf 122610379350219) (lf 122610379350219)) (lf 3227913)) (node (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212065) (lf 747682210471264282) (lf 123710025212065) (lf 123710025212065)) (lf 3309887)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1117019159478976523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8412670172889455689804) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139018789) (lf 855774099086491684) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 1035922479140732972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 16443179156) (lf 5436465227) (lf 5436465227)) (node (lf 1958063) (lf 6272631663363885400096) (lf 1958063) (lf 1958063))) (node (node (lf 12013756563) (lf 112155286732811) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 918844280247222324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 7305604282303086018568) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 114361558171728) (lf 2039929) (lf 2039929))) (node (node (lf 2214813709) (lf 954873081494143048) (lf 2214813709) (lf 2214813709)) (node (lf 104466222612656) (lf 8486529194683838267446) (lf 104466222612656) (lf 104466222612656)) (node (lf 6241820749) (lf 81373256548364) (lf 6241820749) (lf 6241820749)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 954846689523826712) (lf 3288653861) (lf 3288653861)) (node (lf 114912455598217) (lf 8412697198885266473044) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808136231) (lf 108864000393286) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 837753102634795032) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 134701181108260) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 7674593222366639472676) (lf 958547) (lf 958547))) (node (node (lf 10256632915856673923078) (lf 136347495333899) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104749883086422042) (lf 1008922871206674484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577519767) (lf 828753600028393480) (lf 16577519767) (lf 16577519767)) (lf 2007229)) (node (node (lf 6375858207) (lf 1008918475777507404) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8486421110491804434490) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357932668928030) (lf 6272640659568023879692) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 8412553050711841521688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 130851816718440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 1035911486239457304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 8265096202707324796972) (lf 3959857203) (lf 3959857203)) (node (lf 15101206735) (lf 16443179112) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 8191246171619522560036) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 1008906381418037302) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1117019159478976564) (lf 1564735) (lf 1564735)) (node (lf 14295834777) (lf 936849886690279432) (lf 14295834777) (lf 14295834777)) (lf 3162371)) (node (node (lf 10805829785) (lf 1117009265149542484) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 9371972912422530613306) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587295) (lf 909804097522712588) (lf 17114587295) (lf 17114587295)) (lf 3522869))) (node (node (node (lf 4899151881) (lf 3408249) (lf 4899151881) (lf 4899151881)) (node (lf 59926672416781) (lf 9150539907251877609496) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 1103478674856214536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15973761194) (lf 6493992588950267789338) (lf 15973761194) (lf 15973761194))) (node (node (lf 10805715081) (lf 1008900883591462956) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 837769590141796404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 747678911131074568) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 1071957877524906022) (lf 8523817079) (lf 8523817079))) (node (node (lf 6789122479188201341064) (lf 981886979388424203) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911309471) (lf 8043699250522946633782) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066955) (lf 999873891047030792) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 15235080355) (lf 1026943869671735392) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 8265123239698251857992) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890896033) (lf 882790199292624922) (lf 123709890896033) (lf 123709890896033)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 6912532515) (lf 1144050653854679160) (lf 6912532515) (lf 6912532515)) (node (lf 57729796874309) (lf 8412697194487219961932) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678058756990325784612) (lf 90169886441508) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 7379517379178834346028) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 16442884200) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 828753601639006240) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 119855827861556) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 1026930672914726964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 7305631303900850290696) (lf 1728711) (lf 1728711)) (node (lf 206716307144808) (lf 7674737355146901635140) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 156136825372684) (lf 1026930675263766600) (lf 156136825372684) (lf 156136825372684)) (node (lf 103366442483872) (lf 9371981917422762115126) (lf 103366442483872) (lf 103366442483872)) (node (lf 14832853205) (lf 828744804203675660) (lf 14832853205) (lf 14832853205)) (lf 3293467))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 7046832167) (lf 1035911484024455192) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 8486511196778003169364) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 999903580813770814) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187975) (lf 900803497686532120) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8043681230626878980140) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 882796794684669990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 7010528450110397169700) (lf 974899) (lf 974899))) (node (node (lf 10671562903) (lf 837769590141796363) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 1008926169741606964) (lf 105015911276715) (lf 105015911276715)) (node (lf 2040021) (lf 747672311913824264) (lf 2040021) (lf 2040021)) (lf 69826438225983)) (node (node (lf 14966595743) (lf 1035940071326973963) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 8265096210403906191418) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202833862875) (lf 747674510937079820) (lf 140202833862875) (lf 140202833862875)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 7527172385566955733016) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 9371981937213971415130) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755017) (lf 8191093041535610290198) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 1143997877296545816) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 9371900847131911159852) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 909834885123358788) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 6494019617145101828134) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1035927976698888203) (lf 10805780631) (lf 10805780631)) (node (lf 11732412989545260630046) (lf 7527109351664846848054) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794139) (lf 8191210127429340741640) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 125907571875973) (lf 8043699260418551283784) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332555735073) (lf 720658413683736598) (lf 53332555735073) (lf 53332555735073)) (lf 3522871))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 9150593950447406153752) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 1103490769484300296) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 6272640667264605274138) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 1035922479140667403) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 1008906378532012084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 891794099207192584) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 891803992664358950) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107127827) (lf 1026922976333217803) (lf 6107127827) (lf 6107127827)) (node (lf 140200551833775) (lf 9150503894947532996662) (lf 140200551833775) (lf 140200551833775)) (node (lf 999920078253867162) (lf 720657313635237900) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211535)) (node (node (lf 3557072931) (lf 1117015860944044043) (lf 3557072931) (lf 3557072931)) (node (lf 12027736546106338197510) (lf 9371927884122838220872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 765699907515662368) (lf 6913040483) (lf 6913040483)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 6862963498122637312024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077023240) (lf 9150593979034708475980) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 134155788370116) (lf 891803995617148966) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 136348770959367) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1103478676466827296) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 7305793446681575456800) (lf 17114718415) (lf 17114718415))) (node (node (lf 954846693886673028) (lf 123154362794036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 954875276826345524) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826967) (lf 6493992579054663139336) (lf 1826967) (lf 1826967)) (node (lf 1007707) (lf 936856481612562500) (lf 1007707) (lf 1007707))) (node (node (lf 2214846487) (lf 1035937874786959432) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 6493947545257412608012) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 7379517368183718068248) (lf 7046733833) (lf 7046733833)) (node (lf 12175202411205714526218) (lf 9371972926716181774420) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805726941383) (lf 107762072485956) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 954846689523597323) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 9371846803936382615596) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 1103486374122078256) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 792723701350400036) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 918834388870463542) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221098) (lf 1144034160575987764) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843353) (lf 7231916385199915925512) (lf 1843353) (lf 1843353)) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202833862863) (lf 855785093665898508) (lf 140202833862863) (lf 140202833862863)) (lf 3440941))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 8486403077401597247512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162629) (lf 9150621011627589025888) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121032805) (lf 101165136936982) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 8412724198492798189612) (lf 12550824099) (lf 12550824099)) (node (lf 15101206673) (lf 134703462809670) (lf 15101206673) (lf 15101206673)) (node (lf 991349) (lf 792724800862027814) (lf 991349) (lf 991349))) (node (node (lf 101715631349909) (lf 1116992772475125814) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325087) (lf 7822320307239519846454) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 882780300735184904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 2886000675) (lf 1026940571136852058) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 9150503904843137646664) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457250336) (lf 891795199524126742) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473723))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 819749693805723692) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 675616918174089228) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291535) (lf 828755800259641370) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570224147) (lf 100064618266676) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1144014369366392884) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 81372988112904) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 891809490222497840) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1116994971229945914) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819341489) (lf 8412670160794827784246) (lf 12819341489) (lf 12819341489)) (node (lf 1810525) (lf 792714907673296908) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 6778429477) (lf 1035953265466703883) (lf 6778429477) (lf 6778429477)) (node (lf 15503794375) (lf 9371954905720602493000) (lf 15503794375) (lf 15503794375)) (node (lf 15369789603) (lf 882793497827508256) (lf 15369789603) (lf 15369789603)) (lf 3342663))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1144039659006836836) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 9371981927318366765128) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 747687708029403172) (lf 1859747) (lf 1859747))) (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 846773498580123812) (lf 981879282806980652) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 134701181468708) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958119) (lf 882790196339834906) (lf 1958119) (lf 1958119))) (node (node (lf 10403111059) (lf 102263909990452) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1026922976333217844) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 6051225685288554807304) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 936857586492899398) (lf 2023655) (lf 2023655))) (node (node (lf 981871590588432522) (lf 918844280247222279) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685090977) (lf 9150566945342316298294) (lf 12685090977) (lf 12685090977)) (node (lf 6510321749) (lf 909808497985142796) (lf 6510321749) (lf 6510321749)) (lf 3326231))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 837753097467363352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 9371981929517390020684) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029942616135) (lf 96766956208176) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891447050372) (lf 819738704125280280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 855774097408770084) (lf 16040730831) (lf 16040730831)) (node (lf 15973613744) (lf 6494001601647080685604) (lf 15973613744) (lf 15973613744))) (node (node (lf 30238650343447) (lf 126452897726516) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909034) (lf 1117004865827602484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577716423) (lf 738665112659066888) (lf 16577716423) (lf 16577716423)) (lf 893021)) (node (node (lf 6375596059) (lf 1144024265844047944) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 7822338323837052616762) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701855) (lf 6272631652368769122316) (lf 69825498701855) (lf 69825498701855)) (lf 3326241))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 7822257240352062128152) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980291) (lf 8486511200076538052698) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720846502) (lf 111060607369290) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 1008889888475185176) (lf 1433759) (lf 1433759)) (node (lf 1450129) (lf 9150503889449974857772) (lf 1450129) (lf 1450129)) (node (lf 123709085573325) (lf 134703329247300) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 7674701308757696561188) (lf 2007267) (lf 2007267))) (node (node (lf 153933775577110) (lf 981884783653765174) (lf 153933775577110) (lf 153933775577110)) (node (lf 1548475) (lf 1035953265466703924) (lf 1548475) (lf 1548475)) (node (lf 16711950549) (lf 882806691161735176) (lf 16711950549) (lf 16711950549)) (lf 140204243140798)) (node (node (lf 6509830175) (lf 1035944469373550603) (lf 6509830175) (lf 6509830175)) (node (lf 125907571876035) (lf 9150593969139103825978) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202699612367) (lf 7453376395475658784780) (lf 140202699612367) (lf 140202699612367)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 8043735262827291246616) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 134703328747588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040681643) (lf 828750302701420570) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 169332575739940) (lf 9150620983040286703660) (lf 169332575739940) (lf 169332575739940)) (node (lf 6107586627) (lf 693635715602530312) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 936849888703545382) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349897) (lf 954865384644313146) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325167) (lf 9150485880549023481910) (lf 17114325167) (lf 17114325167)) (node (lf 122610379350171) (lf 891787499989942280) (lf 122610379350171) (lf 122610379350171)) (lf 3260681)) (node (node (lf 15235063971) (lf 1144034161180262490) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8486457146985404858440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321425) (lf 765696608980779034) (lf 15101321425) (lf 15101321425)) (lf 3326271)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 1117019160754192486) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930162274341) (lf 882795696850763812) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 1116987273641361452) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 12349243515) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 7010501426313609642016) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 112159514787892) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 954873077803057204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295802005) (lf 7674539163777948139528) (lf 14295802005) (lf 14295802005)) (node (lf 1693419988264583272) (lf 130854232637544) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072873855795212) (lf 981894678989979720) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 104466222612640) (lf 9150611981338590085174) (lf 104466222612640) (lf 104466222612640)) (node (lf 761941) (lf 1071938084570775564) (lf 761941) (lf 761941)) (lf 3522841))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 981868287690702872) (lf 2617548809) (lf 2617548809)) (node (lf 13490495625) (lf 9150566961834990714964) (lf 13490495625) (lf 13490495625)) (node (lf 108203214782563847118798918) (lf 114361558532176) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 837753097467133963) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1103478676869480486) (lf 14966972615) (lf 14966972615)) (node (lf 1007735) (lf 747687705076613156) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856606773254) (lf 136348770959412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559979) (lf 1026937269984591924) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108007568218308758) (lf 7231871349203642138632) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1810621)) (node (node (lf 10805829787) (lf 1008918473160097803) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 12913288357382577569822) (lf 828753600296828940) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3539301) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 8486340027006813945880) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755045) (lf 6051225692985136201750) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 1035911484024225803) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8412670155297269645356) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 134702925938750) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 891802893152731172) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462613) (lf 1026920777309929483) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576148527) (lf 1144040757645852724) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711852185) (lf 101164197412872) (lf 16711852185) (lf 16711852185)) (lf 3195139)) (node (node (lf 15100813471) (lf 1144030862645379156) (lf 15100813471) (lf 15100813471)) (node (lf 117111747322053) (lf 9150620990736868098106) (lf 117111747322053) (lf 117111747322053)) (node (lf 9371954918371161129118) (lf 936825695286984716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 8412697165899917639704) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 134702523547656) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973564586) (lf 828752501724708890) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 900819985864507444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 792714907404861448) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7305793449980110340134) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 8265060179407863906358) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245001371) (lf 1071931485487693832) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 12013887651) (lf 1035951068658057312) (lf 12013887651) (lf 12013887651)) (node (lf 12027628456416746422278) (lf 8412697192288196706376) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15101206689) (lf 891797398547382298) (lf 15101206689) (lf 15101206689)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 1144050653250650123) (lf 6912663591) (lf 6912663591)) (node (lf 44535120437257) (lf 9150566957436944203852) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076771388835266596) (lf 1071946881200668708) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95117487743109) (lf 83571943604235) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103472078725873686) (lf 6375989323) (lf 6375989323)) (node (lf 17114718383) (lf 7674593220167616217120) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 119852807651339) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 1035937872303685684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 7674566185375712411656) (lf 1728663) (lf 1728663)) (node (lf 16712130745) (lf 8191246189211708604484) (lf 16712130745) (lf 16712130745))) (node (node (lf 156136825421836) (lf 1026930675532202056) (lf 156136825421836) (lf 156136825421836)) (node (lf 1597507) (lf 9372062982216054931510) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 6051225687487578062860) (lf 14832853197) (lf 14832853197)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 7046750217) (lf 1116976278525083672) (lf 7046750217) (lf 7046750217)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526599) (lf 891820488291565636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 918817895927611416) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8412616112101741101100) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 134701315325990) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 765702103586127908) (lf 1007715) (lf 1007715))) (node (node (lf 12282175639) (lf 837769595577647158) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 1026940568519524404) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745049) (lf 6494019600652427411464) (lf 1745049) (lf 1745049)) (lf 14093884496544902529118)) (node (node (lf 10671579287) (lf 1117004865827602443) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 8412670162993851039802) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 7305676342096147333132) (lf 123710025195679) (lf 123710025195679)) (lf 3309867))) (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 7822320290746845429784) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 9372063002007264231514) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121032807) (lf 828753600967917590) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957261) (lf 1143997877564981272) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 999906877670932548) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 828755801064947750) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 1035927979182309430) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251522628260181950494) (lf 8264979114614571089974) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909905947) (lf 855758702970912776) (lf 52232909905947) (lf 52232909905947)) (lf 3350935)) (node (node (lf 1008894837821472912) (lf 1008926169741606923) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 8265060189303468556360) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 738672812193251350) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035))) (node (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 9150611964845915668504) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 1103503963624030216) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 828753601236353050) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 1035922481624170540) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 1026920777309929524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 909808497716707336) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 936839988938145830) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 1026922978950807610) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833759) (lf 9371864823832450269238) (lf 140200551833759) (lf 140200551833759)) (node (lf 999920078253801626) (lf 738671712144752652) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244303)) (node (node (lf 3557138469) (lf 1144037459715145824) (lf 3557138469) (lf 3557138469)) (node (lf 13490512067) (lf 8412724213885960978504) (lf 13490512067) (lf 13490512067)) (node (lf 15504023779) (lf 792721505279934496) (lf 15504023779) (lf 15504023779)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 7379472332187444281368) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 8486529206778466173004) (lf 114912455614661) (lf 114912455614661)) (node (lf 134155788370084) (lf 999890386674237478) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 774698310208405636) (lf 774702707851493400) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 134700912672800) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 882793494874718240) (lf 17114718383) (lf 17114718383))) (node (node (lf 116558232961156) (lf 123151745187851) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622809) (lf 981896874993221684) (lf 16711622809) (lf 16711622809)) (node (lf 2023623) (lf 828752500516749320) (lf 2023623) (lf 2023623)) (node (lf 1007675) (lf 999906876395864132) (lf 1007675) (lf 1007675))) (node (node (lf 4228128799) (lf 1117002667811340360) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 8265042167208377647162) (lf 13356277955) (lf 13356277955)) (node (lf 1008927827197329612) (lf 828747003226963980) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 8043600154838469885976) (lf 7046832137) (lf 7046832137)) (node (lf 12175256455500754599946) (lf 9150621005030519259220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941351) (lf 936857584076980294) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 954846693215076376) (lf 1433739) (lf 1433739)) (node (lf 1450159) (lf 7822338316140471222316) (lf 1450159) (lf 1450159)) (node (lf 101553310987325458780586000) (lf 1103489672657010736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 855785095276511268) (lf 811059) (lf 811059))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221082) (lf 1026943867054456884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040009) (lf 7305703361494888349704) (lf 2040009) (lf 2040009)) (lf 140204310388959)) (node (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 9150566947541339553850) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202833862815) (lf 882806691430170636) (lf 140202833862815) (lf 140202833862815)) (lf 3457325))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 7305793441184017317910) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288604689) (lf 837764092583575563) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 134705073422430) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 855785095410728998) (lf 958565) (lf 958565))) (node (node (lf 10805780629) (lf 900822189115768890) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 8043681236124437119030) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 8781532959386884407304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707)) (node (node (lf 87650737709102135901454371) (lf 1035947767908483083) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401323032608) (lf 999881590581215254) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3506491))) (node (node (node (lf 221195) (lf 3391869) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 837764092583641132) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 747674512212148236) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291503) (lf 7453250302382673575962) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 100059182432267) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 900822184887795764) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 7305586267904576503816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 104465953521726) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 1116994970222805003) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308721) (lf 9150539923744552026166) (lf 12819308721) (lf 12819308721)) (node (lf 6510321755) (lf 101165003014156) (lf 6510321755) (lf 6510321755)) (lf 3162391)) (node (node (lf 55528894341157) (lf 1035953267949748324) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893165251) (lf 8486529204579442917448) (lf 13893165251) (lf 13893165251)) (node (lf 1892579) (lf 891800697082265632) (lf 1892579) (lf 1892579)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p33121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6120c5c08703153d360218f4c9e4f018c7935079856e3ff27e4c0610362054c0a0414b836201840a58fc8a0ef181401847bf90be1efa83ac34b050d41ce39886c70ce13806700818d1b0d41c62868120a0df173c836c4f30af141ae34487488fcb20d43f250698e5e0e32402c7e91009419e0218f6e80e301040385065894e12123d9c08703761e023bcc1b1019902c6058877910b220c42d5424d8f6609327a2c0451e89418e02f804300e9418625286a6a0bf1de4058503780863d4a434c0f7094603323c0c0f70ed71294066414d8ed60252038c14d00e11dde02b80b100ae1ddc4348781206e04a282ec0810ea141067e887608ee702c482087729f7b013c7de505b8fea200643d8800a0b3022415280cca0af0b14066505581e6075a3fbc0b10ee61ddc43c88690ec21fdc037800507dd1fce3f98879101a1312829c063054e0332828c4b70d55413e20b84bea09b134c355504b8bd20e42824c1a500fe03ec1758750a08f00d404a5043891a015c1ce9042a08b015c821c41107e1410643c880d098140fe07486aaa07b135c066477d8efa02c281dc7350b5d40e639a83568257015c0a2812aa06f0ba41114f4b8ba63d2a3abc75707e540d63b980b090c7220443186c2a0670134818c165022d40be1618390a05b015c01c841900dd40ae2e984c4a053015c0a2812c8fc721643f147a181621e840e54fc7802602c47e3874e8f6f20d43db502783c60a223fec7e90ff91dae3b580b0a04b078c10247758eea02c27a5c0b1098a3d2c3b9502385561a8a810c2c305113f660f08fd88edf1d943b74fbf80c63efa80fd00f04821ec4439500f8dba403a3ecc8810fb11e8e7ef87a2a03b0bdc1c8501b858608123b8c8150fd21dc280cc04d022d3f2e04280e905063f2a80bc2a704451c4638890158e5221b4440887ea0271f243d8c85f0f61400604390009fcb02dc0618fe48e271b7427185810e253efe1538fbea0233dec2ec500f8dda1c42412c8811049403633d86a490df21c4437477b8ef602c240cc8811031402e37182cd05c9402626986a6a00f0b34171500583720de2801c64f1e794006080818a9fff0b441a883289f8b039c7e2488b911a222c7d347d78dba0b3419487d7111a21ac3884ffd894e03327fdc4b30b9d3fe60f082049fe71b8c7f94ff780c206f417c81409fe70b347f947b381623f1c3d947ab90d21eaa3b2c8690ec93fd602c812a8ea301643a84ff385c63e5c1944ff1911a1f5a7f7c0c906f13d0637182e31f4a1c423b6c87b0ed9211636187291e8221823afc6dd0ebe3e9a3aac6c30eaa21127f6c87b0f651dae3b988790ed51d5e3fe80b10eae1df27f5c77701613fa643487f69fcf0e741fa4fe5808201c27f1c08b1fc312840664fdd9fba02c27edcfdb01613f7e43487809fbb1e0443487769fb71de47b081288ea302c43bb87510f0204ba7e2c0851f891dfe43c877e9f9f01647e74fd98566018c17b82228f2721643c94fd7834604a27eac2b306253f4e02f80708f2321ec3c84fd190f21fca7e3c87b0ee91e867e387a09f9f03ec7e6c0b10eee1d443c0812a9f97012404f4fc981fe05023c1c78310b21eb23d7c77f10f21d823aac88d10c1083e3aa87ae840f081c00d820e8313021c0c44fc790f21dca7e2c047013d3f0e05b80b906f13f0603182b31f7f0784111407780be01da7dec50f02393eee03182b303c208927dcc6ed0e723ede798870e9f6b00747d9c02f040910b6022842c8ebf222c3af887d90fa1ca2799c6ed1e651f5634787448ebb1d743ea4fb184620bb27cbcf970fad1d6e0f581ed0db11c4e280881f0e261d6c43a4faf838a0e527c8c58b1f213eb609b83129f571bbc32a870e9f5305dc0c84fa78dda3e627d2c86d0f8b22043e24fa385b200c27d0cf5b00613e7e0f1804904111cee37a873a8f9f22343e74f9d8bae3e6e40c888110753e6638d873a9f2f22343e14f5d85ca1f1e3948f5d0f8d3e5636e87129f27165c3984f9183921762432c8650d853e3e26b86a69f1b1e6c40dc87110353e2e37c87448f1b1d6c3c64f89809a08227c3c8171047223441147598eb21f4c1774f858f363e0e43887c69f030b1c15f80cc8e9b0abc12e44e989c613a41e080130fda21e43a64f7f8b2e11242404f7d8bae3dee437887110791876373861c9ef3006401683e09eef07940f183429eeb078c13d825c9ee70d7c19f4f718a5214940884f6f80be03bc0384f49874e3d227b6c1170056082a7b5c34906853da61a587309ecf02ec06481d69ecb019438384049ec71fe47b0c8590f053d7e36f861910931ca44248f5d90e2220a7adc1e503ce1b627acc6a30d560aac7abc4b301993d562cd84848bb7168c2ed4f5381da017c0b380709ea3057c2a9482d90f220b27a7c59b09113d3602f80ef00e93d2e43c880c9e93022c254844e9e8f17b439845e38bc61cc22f2c1b503ae17943984f4381160e847a1441f8946019420f839f080910b602f80f1085a01d22f4c1b50bd212942e74f4580be03c421680729e8711bc250844e9e83223443e4f3f83d2097279ec6dd0e22184c43688479102211a79dc2711e731ca43df885f11093cde2cd87309e6b15fc2ae4f338e221ce4798c86b1e5f22344454f2d821e061a795c6dd0cc21c52794c6dd0de21c4a278c4ef09e200c2793c1e9055a08aa387c6dd0e1d) (ReplayFast.packedGroup 6 0x255487f82d111ea0b0c1ca831f1252283427482e30de23ec273fc9df21ce271a6d1c70321e5226e197872f0d5a1c9c381889b00fe020c03e808121f61d1c3a285a1096644243cb88230abe277c2cb85670aca17244da8e7f1b4619dc15890e5205e23d2884c727220f01fc03e8194a20b0cbc35687270e0601fc0418673136a165c2ce868913be271c3a290e710561f8487d432f8d5a1c9c381807f010602041978979220a27f43398675136a23d434487430e8a16841a6832b0fbe20a42af89df1ed21124363866aa20b0cbc4bc86e721fe3da447a51039fe21e5a87fc6ad0e4e1c0c03f8083010219dc4da85f90d1219ac3a190ff0e890cbe381910313fa1b9c39885f90d1219b41978744a2071ab433a88f50d120d2412b87310d8e19b2880c2570cd943fe2d0834d08920cac4ef87df1052157a356c58b0d5943f639486af1f2943c62fc861e8d5b01fc04086ad12f21c7c49486e310fa0b347f8832c8d5b1ab44ef86db8e060d7c2e187468d5b43c438e807f01061ab439886db0dd221f44e3882321cd1ab638e807f01061ab42b0882910ce1b8c49450fb80fe02041a6832b06be25e2356c07f01021ab4360887d1fe20cb41a38978a1f3095c19e50f18e0643c44bc90f786be43ca87ac2c30d4d43c638f870300fe0204878832b069a43ce3448744a1e301fc04187df0fc220a439486e10d5a271c2b0859513bd43be4bc892921db0b3419650eba02a3e52874c4a509ba0332873c4e30ac1401615783392009439604280e70199438e00c8204a1c3165c2bc50df809602821abc32506ad43760da80f50ed53d8e02c887f1ec604ba86dc6e7041543662ff866aa1af0a543bd87e506a9435601c840d07e24106820806ea1a7164c2cd818700320282868c03f0141433e04385bd0b6a033400f81868b8317042798572a19b06dc0838184a197189c34050c98e061d12863c4f30b2616c42b950c5886201e283bc60720ed18f631b863d0db1430e0798047014204842ce86e9217941f6175907c849b020414d8325049943062cd8480a17f3fcc1f050bd87121cc285dc4a3080942e62148072a16f12443f550b58f8e0b8a859c3850e6142c638185b90e8d42be34e8742a15b03bc8454ff782ae3fdc00c8fd2a15717e430e50a98d1219ba845c0412115429e0ab90668ef301843bc50a58196137a851c35d0199428615481c10f013d5e0e08f56a13f17fc338509d87320fba84dc68b0199426602883e0a0f306f40309078a12f3fcc1f24f57856e3d5a84ac5f90ce1424e16683269b9b10bc03b4dc79b8e18ac6e650918946137a847c47d01411e8e3d18ff4a11b0b7c08b508b82c23f4a844c59d0e61421e7ad820ca10b12c41cf8404a107010c7e950818c5641fe1cc83f0a09f1c0c3a1504981fe0502823c1a301f63fd2822c4d90d5540ee26886aaa06b08140f38670a057212430b4fff873e0f927f9c3a507461b627f3c1a70fd53f5e38185b90e853ee60208fd29edb219c41f85d69e6b03d426f47ad8f5a3d840974f33828a3f5a446c70b062d2226385830e862b3f7c097430d861a1b4418a47d781f604ba3bbc0630eed053603e814c89d31bc43eb44e789ce13a2443c0dd209d2216248902a9107127c81d4881853e412243fc4971fcd1d7e38d875e90f71c6c7994879809a3db2434c06510d104ae0ce812a90e3123c822486580fa411a430c71f1fe5217e38f8ffe90bb1c6c7dc473b8e361cea037c05700dd157e38e855e8ab71c742ad46158dbe185230bc6df0c2d025603e809484970204125417d80fe05f21f8c05d07e110f6041843c87df01741f743f580ba0fd21f9c05d07e5087602d821c825f0164097412d80b204b2094c059025110ee041843a85cb1b8c17242e78dc60b9a281c6e10a05141637085048a031b8428042e38dc60b8a21fc083087d1cde38d8736864f1c7c19345618e3a15822aec71d0ab9216e38e8f34865b1c7c196432b8e3e0caa194c71f06511c5636e871489ff1b8427f47398e361ce239ec71b0e79186636f86188c231b7c30846138dbe184a038c06100e1214e43888648fa721c43e9478b90e21e2a420c88110c1201e44088068f7722043dd479991021e623f5c87920691f863f587e08f9b1fac3e6479f8fd61e7a3c7c7eb0f1d20fe420883e90532104414481f9082207a405c84110151e76420879c9097217c429480990be20223ffc85f0ffd20de42f884a8f5322343d441df911a077a3f4c7e910b920d63f48836902b1fa440a47f18fd21fc233cc8350cf1216641a885a9063216441847a590b21e923a9c87b0ea51d3e43d874e8fdf21ec3f7472991121ca2433c8870e51218643f872890af2214394485591061ca2361c8670d851ea643086c28cf3215c33c475390aa19e20efc7a903bd004e3a980128e9f1d3c009507d864a069414d83549faf03ec02c8fd6a0f7039401f8fd2a02f018c80b50078dc6401a3a6c0890e993dd60448f74889f022c22740a7810a029a051c0850145187e373861e8447018c111422b80c608aa113c063044d089603182248453018c114425d8112097279fc0891e7d10160328404828301840a0407380be01ca03cc05f00f1028604280a0813f021404f40a5810a0292311c6e70c45188637386208a231ba4288407580be01d238cc6e50e313cb60438f2c830f021c0c34185810e)) (q (ReplayFast.packedGroup 6 0x52c74c51ab8b421cea0a7c153029e37aa8cdc0871bc939e61a68957231a009405e81410a3a150c29187471cf13f261a58085002e02240138f6921b60a2a73cc95d06a22862509c857106e18424abd1ad231a466c7e4857d011602248bc8a1312ae19ba509c08b010e05dc8d54957817e009c111808712ae0d4473c86871425255e36e871f0116022446e918f10ae20dc84a86710bfe25444ab864f03f2266a73cc657042e39e26f3c089010e379a8d6d021233546ae8d484f30a3a15ea8d4c9e906a2251a8d3c017004e082a8d2c75d0e1d40863978085011240824d9d0951365468e045808709e6170c2bd51a18e3e21027e4c0bf017a466c7e4919f86f245e6045808921513f2601280bd02823f24397814f02960e3a7e4c0251bd63f247144deb810a021c8bc8dea8eb3048c3ac519ba31a009405e814102a2056c8cd85230a3a46448c68123128e0b448cc834d06a21d1c4f451998de246628bcd1791bf546763ec87d0a2f71f348bd519b82ee021c6f4519985de3e543aec75d10ed1d660bb83290eb21f6a8cbc025002e047a8c7c08b011219d48c75195859a3d723afc5a106a21d7a8c9c5a30ab94646045808720d91dbe01a806f0ede21928c7d09512a1463649b8025017a050404580870a86260437885170a3a14f429b857b12e625ac4b7858b09c63e54436918b903214028c4c8531121461e1a582c3072944368868854a30b119c27f51838e5e0e528c0c6890d4d45fe36e870f10da45f642388410d6e184a8bdc8770e1d45e60c68d809d3336f40c68e98a2ef0ab40f48224a2eb40b48b9c7af025145c61539168a2df1b8c3e2884104de0b9a8b6c1ef03e21b628b5c825107617628b4c1e10449459e24a839d07ea416c21f516589320e7431683f4a2c718b41f951618b2e3ec28afc23f1dd5457614f81ad1fd5456e0dc8339030945663798738a2af06cc066515581e606d40664e2b9c5e105c7155153854a09dc8a8c1e304b9453e0769082a29b010c039488b911621aa8a3c45508a6360a895d0151e51410682083eea23703d40738d88a21720fc433510981120abc0664fdd9e86361a7e6c0fb1ae539fe02c8fcc9bbf014401842c185820d2c04d828883b70a440ed82610495377624e862707e1324e06580bb044a006c03a48078952201a508cddf0a323772506c19d1fba04b24fec5870bae20ec41e881910de1414280840b0d661c3a4f8c5310a720f824efc0e90145271e1ac82d7067926d61a88f291e623e624cdc5f50c25233e41f8892824304040c2411b8242006408d432f93fa271c1978a0d119e14ec4f848cf93be01fc03e8195065e283446781c91369233e3cf88430f36206c3c589df065e28342ef85430a7e233c4cd8505082e05224fec32f0a6a28324efc32f141a163c2c589c70a8e27c24dac543119d23d61588f74900f0e9c20244e98f3e06521f4c6e310ad0f7e1ef801d07d111a61d083e088cf207c43343cf8b4615fc2ec432f865e21b4884432f904a119c4fe832f142201fc04183cf0e4e19cc4da846909d2165c88d89f088d31f641e7846713fa19d447a8e7f104a442c041846913be44ac649873088d301fc041889b226a271a1e7c32f14221b7438d8841079e16144ef43cfa28e27c441284e9100e1f6423389fd065e284437685910b1e11a44da89c71efe112437484eb079e0f642b98f550e62266c2d08e7f0cb6027c38780e910d61a9c7979116a28f162c1978a110dba1c6c420512f9032211c30891298d7a13fa233d10910da209423389f109d21b9c398910b221221b43ec882508ce27c489489b5228e13a44358f2f0f320cbc50886ed0dba1c6c03f808300fa39fc42088f50326071426985f10b421cdc2af867b13be1124897514789d216142c789df228e271a8a5c4ed0a2144a62c8910910da44a4412846713e213a48a4c6e70e6144a63ec832f14221b7438d8e7f22522102233d10910da2094885880708ce271c3cc8587220d445e33d873688cf0cbc508807f010601f48a491172232277c2ca851107660f4c1eb899b136a12ec23351498afa15fc2c489df136a451e276914587ae14428a1c13722831c2c297513d8e160c421d1c6d30c3e187402883a307c144de1e890aaa217442c89b858f138d44de8858591136a44dc4ef84ed0dd215f43988449227944fe1eb8620a27b442c2c889b50b1627c489b89df0afa15cc87085b7020244ee1a38184a273112486351378b0a442a89ac6e90e6144ce3858137062144c612b8f6aa25719cc895512f8cea27f4896c5f90cd544ae22489b4a25319dc47a5127869a0cfa892c597089215ca891c5fb0c3944867bd8f94a23f17e488ec3d30c39446e4ef91198b46157a88bc07f01061384276856113bd445640f88751f29444e03f808311364446271910f904e443640d8500a21701fc03e910910da1e640ca5109865e2844882c6ed1f2943fe41d883d103243ee43785010d663e52877c3b30c21439e2fe85fb0061415e27685729f6313cc2ba4e7f80fe02041a490ee865f0cbc4f889558b7225524bcc2bd20ad2556344904e92530d24398489b8b02439a356c697019911a6041807d096e134c4da859108d113a603f80830afa164c2cc8e7e865f1ab4393832f11361f7c03e879d00fe064c0e488cf038a1f6c3e98f83220a27f439787211b460d341af836512f2) (ReplayFast.packedGroup 6 0x27b42f98675108926c613089b1012626fc04580850052005c044909513da0f9c1de8dbe8d871b0c480c81f09fd23de0ff9006917f098447b89011286374c4a381770a6e174405e80b3010e22fc455490184c223dc2c589010dba238c38f8675225524060458089212a174406080bd010e270c6e9917913ba173c50381770b463a1247bc58b11c61b7438f808b011223a447b86f11f2a21b443588411e5e19d48bc866f140e24044bbc67b0e7123de8c78dfa91e71a1c35248e98116022484a48e391ba23dc474858f05a21bc438f88e291d737e46f4818d1afd238e36e808b01123e54436884111e6238c47588630be619c2475c08b010e138427190e111d523de13080bf004e374c475822311ba052c05f80bd0116022404381771ca239dc10b82eb11ee3a0c1bc868f0cdd22fe0eb81c91ccd1e8e3d181ca84c322fc727826112ee38a46c888dc899f121c24284cf07c9364616886f11b2123ce045808911e5364646d8d3785ca34a63e688771f2923ce339909511e534862c885851355344e04280170112009c105828a829f379c6f58325029d34263098ce3906e1f224bbc2611c52238221cc2cb05c9098645f8e4f029602fc0138261126e088c48386f10116022421c89730b1642544bb865d03f245fa483c08b011219d484a8976887310e48cb8ce31a12097c00b80270e62166c4b28093040a241c0fb80851aed342600b80270dce436c73c8c8699c7097c00b802706f60e1c10289071bd607dc6eb82eb1c0d10e612f8085002e009c37485990e620dec1c28205120e07dc6848dab1bea25940498d9305d6369221bc43708723f1a130c261004e097c00b820519c602fc013822301123a946898eb1046a3ada689c087011239ac1c58da699c702fc0138223010a02246908d9119c634a46d682391daa0e2c0c68e9299c70214044822f1a6e338c1c5818d1a25364605980171ea6422c6f34d218112021c73a82311d01342604480871cd6369c1c08de492a31b741a8887a920325441a88a0684c3052c45f8e4f004e097c0458085002e0224130837f212a19bc104868712020c9468489ff8cae19744ff4d099b8a0994765490184be009c00b8209017e088c04280870eb2254432e81f91ce51d6648082650eb239c2480cd911b320bac6d044e989d21ca20a7c087029e37aa130c9010e5e02fc05e8261233e0e42130c25f010a005c01383811a120c9413082051b55342612f8017004e394a480c14b117e393c00b80271a420e2c7a989011a12367473690db1d31342605f8027044602240438e751cf608cc68449019202074c1904d37845e08b469b426184ca09846dd4e99870e1cc2480c38707020e2c05f80270446097c0458085002e022410289011d320c9484a8e791b55240638f86dd129a463c480858b03ee3aae3e390069d33097c00b8027040a02246f291491cf134860a58d209d1b21b43e290069ca736741028e6c9a43394c0428089010e0e147558d211d323676042808704ca09846ce4d2186f605dc6908e8d1bcd3aae1bd838504be005c01382051cda05dc6d38d211d1b0c946f54dab9b56098c75d4d2184be005c0138205070a0dec05f82230166465c8458dd3128e348448c4e7983ee07e44924df58116021426984848b6b022c04385b50aed379e0448de71cf206346fa4e79810a02246bd4da7810a02246d3818d1d19394e045808920e537ee2c386dd10ce215440f90fa9367022c04486751365348604481f71cda37941928eab1a4208cc75d4de59d6a394c1758ea4917f14d445f4dd38116021c2ca8e78917f009418f8017022e22fc49b88ab1202250c16682e50b1e1f2c3c6879d103e374c28080bf004e088c04584e3128e431c8cd894c9ba7163c05e80b3011607140eb819102ee23168638946917f22fc2c788c4917f009418f8017022e02fc0138223029602f405988bf0a76075a45fc31f117e02cc00b8fd311ae072429d89be91af37cc6748dd505d608cc6fd837f1bed231618f88c5120e0b2c17287cb0f1a207c46b808b218e25bc4c8c4e30a01235e458897303920524036853f12c12316012831f002e045c05f8027044602cc7e9814b017a021404388d7118a14ec0eb89f90a7e26440bb8ce7028a378a4c8c9d9132207240368ce893f3374c6b8818d1ba923161688087114a231417281770f86374c6f28ff105d60ca246bc31f2322009400b8117017a02cc2c981d711ae468c05f80bd06f246bc4fc48d785a202fc0138223017a46b417287cb0f1a466c8d1837911ae46be1a88deaa33707240a4919b1be546b605980171fa622940e491ab9be633a48cdc2371c09393e0a5898112ba393c0bb89e5125e0b44045808705ca1f0c79791a309e628642bd835123554636280902185ca3f263e688209d33366c1358e7a9cdb021404480871b2e39ac1318e6c9cf313b42bc4e4f9cf2393c49781f710c139e6727895d017e009c0438e7904461d640fb892e9cf3097c734c017004e0812727c8fb1c5340847e44957810a022414547599cd20bac727414fa3360bac6e9414b817e02f48c689571cf2052c1bc802523461c0c0a0854312ba2794168858502ee0ca43ef8829029e1acc37b855d141e16843478742829f463473c8957017a00940a0854312ba0b4405f814b06f2468c3ac89e48297009405e8141029e02140438e291d06))) (q (q (ReplayFast.packedGroup 6 0xbac478c62b12a5229e03082371cc920e6030805f1a060bac6aa464b8286018c00f8015023a387a2eec5430122231c6ca85dd0c960c6c453464b91aa369c37a86e5002a0084102834b0e6215f42eb88391e5e403439b45dd9b2a235446387170bba0c6c45388a30dea192c6a187368c970194031867b0c96233410b82c321e223c446586531d5d350e4498d25907e162c2eb45dd918e1b94451831b114e0b2c37a8d2500be177439d888f11221f143e982e305da08bc11888ad845a350a2eec2cb016a00541a68351115a0d1c1c881c50bba20ec3e282e303ee227c4b2908f051937167c1883c9b4b0194031868f0c9536566d285430a7e0c6c37c8dc51a2e36546e6c6890d4935060eb83909a2f018c02f80150042349410582051b3e345c6b58d33046a0b0c6a04d1780c6018403689391332085c77b8e59047e051476d838b1a2d371637c8063002a008445988a71b8a34946e6820b1bae367c77b82171199371645986e5018a02d4032806300be137c6ca86a50d1e233410b86591dba3bd469a8239081a14d46e28ef108f21cc26ebc06500c6104c6e9c2371de53736032806300be358c6b58d330c56197c4668d9f1195347611a8d1c9b8b007c00a811d00be00841a582051b87382470a823f19d523c60fb81fd11e136fe031805f235536f67138cef046e38626ddcfc9201536ae031806106de0b5c18b4d1780c6017c68b8e97046e3a8a6d3c0150042406a692c06300be369c6d58ead046e34926d5c06300be08c411e8d329b4f018c02f8d6b1dee08bc7694da58df21c626d0c233045e3ae26cfc06500c636762fb86489b2b1a847c586f906fe1c626c9c56b089d36463b387f908220fbc002806e9a43199c334864494330d2419f4a07807e039403949ed808a37324eec4b10809274e34d85ff0c8911d623a89cd8742113a4e3c7050e89200e21e868110b2200a4e1c55902f926ee0d682a320711f5e0d187d68ef701640d5877a93730a6410e49b3835204ba4d5c597088217024c2c0e500e9260612587b90fd21a024bdc3dd009a18824b7c347138d25ae43688470c2125961a3873092c31a3c380874292bb1bbc387494d89d6251e38586d89287010403b493d8d7e0b8a49bc6b30d6a4632497c70506ca1d1a483c4f30ae6201c29748f583664422470c3bb225d23762fc909511ea19aa462c449090d22762fb861c8eb319442fa86730c221194405884c88d3187c30e805108d116d633b809308db215c404846c899f15fc2d1855a886f0f1c1ea803084cb012c05342618116022484f42498dc63aaa123cd2d1dc21034771420d842e3baa0bdc5f702f30ff4324414f9c520212047c6fb0e310216047814f13021b7449b88e1120e02144b98f2902f221b4420871b22f22612042c08f029e260449b80bf004e088c13088e1029602f404289b112ca024c6ca8dc11b5e195c33082eb12f625846de84d906f21a3c35141798b0e15fc4b58dd312dd053e13080918dfa1c62047c08f0a76023c13284cf04c223ec4d8808b010a022404389b90126425404888dd13c9024650189b9017e02f40428029002e374c2c985b5139a0f9c1bc8a19077a0d446e1408f899e053c1308759118a26e46e989e511f62274045808500f6005c0448027010e4254501892f041a07fc7378da91d863acc0bc817b0122023c1238249086d23760bb8d9e918b374c4f288fb0116021400b8089004e167484a866f14061214350892f041a05dc0ff8e6c8eb3133c0a788dd11f60994130814b017e02f40458085002e02240138087118a12142cb89e502ee42548bc8a0304120de411181f90eb23792462c08b0112134484a88c48fab1c043ea48c59342273447d8029002e009c50183e504120eec46248e3812609ca46ec261099e053c0458089212a26e44e688fb0052005c0138a0307ce08241de88c583f23b02455c1f90c31053e29a88ab04ca052c05f80bd0166009400b854303ae04648cf814e915702fc013822284cb133c4ae82651156251c13080bf017a02cc8c891a30a861cbc1bc81d7071d22fe88585d89157253405e80b3004a005c04381770a6a150c45581d7023207246f1426584c222fc0bb826511b922fe04588c4899f098404588e3117e133c4a689ab118a250c2c7918f0dba1c7c0bb87290f3e26c449e8093032926c62cd8df49357374c4a3817704c923de0ff82e284cb022c04280170112021c73e8d9f04ca40d473744cf8296098447188bf0de2133c6e988f713b216644d586771bea26ca4d5cdd30b3226a46fa8d2093531b7438f90ea91ef1b7405f80850112009c043858502ee0b4438f8e7d1b3e394413487290fc20ca417582231ced1d7e0e98394899f238c45f86dd0e3e022c04484cf137e163c84a89ed0cea1ca43e688f71241133e47182611362022c0428089010e26ac84a84cf138626a433a80930b22367c0bb89bb0b6a15dc3af89d29357238c13089b10b1e133c16886f10dba1c7c04580850112021c33786710cf61b4c2f98579135619dc0498d9f0d1221f40bb91a913d23cbc39c44cf8116022484a80850052005c26749b191c622fc4d8859b0b2615f416886f10e3e1b74130808b010a005c0448027212a19c42f982091356024c73c8da8935726cc4d4884509c626aa4d8c57d05a21bc436e871f011602244df89b10b2e276427190950ce2) (ReplayFast.packedGroup 6 0x1752456cd29201519f6287867c907314c4508467d82ca23c2281c50f02ca04621f6c5d507da101c03085dd13e6336433e89ef0caa1bbc387886d0f8a2064456840d1196140c2a988c7107238d2281c537137a140c36082e5123922b61f6867d13de17744f986550baa017c4018d4e8cfb33641f685d50cfa177402f88ad1006367e6a7840b1a8d22b64f9840700be375c4568d4e8cfb101c0328023002a104433e8e1f0a1e37ac1f248cb82ca232a66cc5d5142233641f68537119533662ea806500be33626b7c6b505c9357e4368cfb8f8a10e22eac5d500ca017c67a8cfb1c7e106c7214d5b9bde37fc0c68d8499f70fb42ea80651c82390c2f385dd13e622b632a88ac8bab0fb420380c5016a018c2ea8411081a104c7248e3d1c42392c2f384df08a211bc7238da713de18b4466ce271c99232e03688c68bab175429d85dc8bab017c0318ced19f60fb42ea853d13e633f431588ad8cb627bc6f589ea8bab017c45685e70ba922b602f88ad0bab227c67c43ed80be17442ea83ed0bba233467c8cfb115a017c0318ced19f6019467a85d10bba101c01180150a6e146c67e840b0c5633cc1f28d9f119534963fc8fe91ec23fac0038ff4915b101c06280b509be114402f85530b3a37d4275851108de33dc02f806319da019467a8cfd1b4e18ac4568a0a919b17441f6806500be233466cc8031a9127f633d806500c6189c6f28661141527ee2058d5a91ab35bc2058d5e919b36541f6805f02ca353c203805f07da17540318d2d0bba008c00a840b0c56351c28783e51bd6232e50589fd138923062fb861e915b195432d89fa912f22b469a480382ca36521f6c8031bb617541f6867d8cfa018c0328de5080e17746eb8897081a3bc478e86a104663bea44bc06300ca37947918ef50d4208cc77e467d80ca101c2ee80610832104c4608dd702ca3c5c72f851b028a367c46543ed9006376c2ea840707da19f420c8897118317740328dd702ca20e474e48978832101c2ee806500c2375c0b28e5f028a234432a88cc90f725940c2467d80ca018473180631dea3c942ee805502ca20e475080d9028a2334468889712ba1bbc43588751e5e20fc2eb857f1182170c46a8fa70e6e19f46f143ed9006376c2ea84070bba018c0308055081a104c7298e5b1de2336478f816510723a7c06c81451a4a234444b862d07da378c7908f1310f61d0446a4e5b9006376c20385dd1bad34966928a0a9ca7375c73048038baa101c06280b500c6394c20684131c92388471e84df08de11447238495073a396c72682a10c5a200a72dc0631c42389e35082331c4d39663e282e69b4f0e7424a80c5018618946d285cf0aaa369c1fa4e5380ca38760318e1d046e390a465c8d10cb6232a6edc0651bb639467168e4f882638ca71ac50f1cb6051474d4ddb880e17740328ddb0aa6143c70f4d258e2a349443a4e1f9c3e10642068f089c3f3c042098f049c0710347814ddb8a6e28426ecc2810409284600f8015023d1756032805f1bb217546a4841b1e1117566ed84171bb2101c2ee806500c217540a18a111072375c72f81451d3928462ea81431bb6376406180b500c228440eb8e02942305145084e0380ca37fa2eacddb1bb2175420d80651c8537d6275859d228937ae3838d9e9bcf1bb439b4de58e0e17fc32648b7889219aa2eacddb082e106c6ec84b9097612f42ee816511a222dc38a886d10ea206441f85d50b1617622eac89700ca018c03080550baa141445d86e90b3a143c72f8eef1bc63c441bd87309bc70bac14f8a0c9bb7101c2ee80651bb2017c6b384151ab2375c67a4dd98822103c02f8d4f081e104402f85dd080e10246ae8cfd1baf059428785529b4b1c046d24da7a0b610ea6cac01f002a045a6b2c39d087535560d18fce9a8721b469fc7c505c5348e6748ce1031a339a46bcd031a91227e032805f19fa103c67a45dd91ae024418f85dd0a7e22ca2eec091063e235c45188c70bba12dc372805f003e005425d86ab116e0e146d382c3113e1cc40fb859d023a33ac20d8e14915719d44554127823a075c0934d1780ca345c20884171c6d345e032805f19ea1024679412780c2017c4534125824e04947e34d038822105c78048d7932a14fc46b49958dfe0c6c38c48d78bba235c02f8995081e10440a1801f002a14d408e8cfc932b0194031805f00da34c46b38231046a348c6d38d3e91af24e446b814300c6018400f80150dfa14d408e89951bb1235e0a1806300c2017c00f80150dfa14d438c811d132a3884676823f028a38641c588d6932b242402f80150042085c4cc8d9f132a082c0fe8ceb046e38524fcc39921a9254e67182e292930d3418b464b9292085c4f745dd80c2017c2ee81430a6a20e432588f1114f33c46fc81451bb5192e6ca85dd0a7e030c3258535114e02d40a1883911e2254c030801f002a0d2c1a38185013e36fc0a289f892a7050c478805f19fa017c0318ced070a08d467747ad8f5a0872478c01f002a0472453c0c50186173c28d86e50e32229c06280b51f26137a453c31b1a2d192e29a864a9073030c05a81d68c971bf438c85dd0dfa0194030852f0da6018c32488390c96050c00f8015023a23c445381451c0523c602f8cfa9073192c0a1806500be007c00a8381063604744a98d651ada20e4478495380ca229c71a8e4b1c82)) (q (ReplayFast.packedGroup 6 0x19ec35351c78092029a8e2c1ff23870b2c17151c194221ca28dfc1ff05cd0ebe017801d075d46f6373896488d7024c23551bb89b21a8a8dcc6e512c9238e0ff88e2a36f1b242ba51b5868e0b5c1ac833e93e33ce4139480b8126219c405846a875f0ebc1d089f0a367134c8a24c0b8b1e162c2c88c0aa363012405051af8b22303a8d4c84d109e1f3440f91a905c52576327895ca35b0a1c1448049014203ac35551ab89e645028cbc3bd232d46a636084fe9dfb128477e51a383fa266a8cfc7cb0f9a207c39486b909fd466e3828746a32f1ca443387cd103e3c828cac6e321d5119e2338504a11724dc845518f866a1b628c6c33d0372061a8b1c8490c25350e1658d42a2bb440c73e514585861aaa895c7070db144667b98f94a2271c0c36c511186963bea885c101022d43ee36e86df1691267e011899ea1ab05dc87650d181e201d27cbcf972125433e38f86e323293e968058fa5201d432e1d783a10c39431e1e8889ca13f0c44847c1b7020e061a845cf9520e721b4759c7c510323aca81cc6c10a0140d67e48500a06307cc1d98620a03721b438a4d6f908221544368f831ade1c3a80ac5f71f513ade75b85009f9f44447b14fc78a86046a7dbc36d06213ea637d86449c5738ac6784f7b8f860b8a7b9ce5910d93d8e27184ce9ea700c416f8f3f89ee1b62790ceb109fd3c6627b813d22813c5e09e8f1589ee0442789c5a3118d3c4633d86a29e1f3e0c4134f0b803a082a77ec4ad0d4d3bee37287309def3dec38a4ef3a1da3e5c803488b91163e524c8c2cb13223ca2778c3db1ddf080c3104edb89a20f442194ed59f060b92765c6dd0dc22cc2761c1af0199283602c8a0c9d831c6c420886d201d242601189089c6321b43874df99c5e37e42e98e309d7710bc0b64eb98a0a3ade7e482e69317008c4c54eb58df21d1a759c5011d631b041724ead8dc213a2755c71b0dda43aa752d0150e293a7e37686f115f916d62c885b4936b1bd44da424d834a0932697c64f1a5d364606e8d90841b195c106475987721d6274ec05b22b93a6e0d58f6286af0a6c1ab4e99893a432a726c1bb219d09ae25b8e4c807700ec13543ed88260fb24e1c1a7138523162cb88c4929b1ba44a64e97893a458a749c57f223122160708884910706b444145db8afe176a730c1eb1cc110ee246843a9c3b06ec70e49fd837627f26cfc0e91b3d3a162c0911290cb03444324e83868e3dca4c2c03f13093a061568f3e9cfb01fc04090ec9cf712cc73cc2b1019939d67c282e49ce31c6c42b4e6f83fe09ca736c1e1044539ae1b289c69ccf194c0fc86751335399615382289cc700ac00c820a8fef1fdc000800b2081398617982269cbf07841134e5d80160fba72dc6d70625394e07580a49ca312cc0e087410b9d26e60ee89b89c9f013408f4e4d882219f2725c7090bee1912723cc3f077a3092720c0e521a108260f182089c6f13b42ba4e3583760482716c5851f51180e30180309c4f1bb47db873688770e6c229843a9c3f0de41a383429c3b12ac2b785ce9bdf1814223866a9bd7007408b4ddb8e0e19126ebc1e10455370612b82869b570a9c1124d9f84f23656025809e9a973fa41f74d3d8ce61842697c6ef0bea25ac3874d178b3a1442685c58119ef138c27f4cf5869644d2673c7371e623e52668d10b0bbd27f62b7818693f71b24362852e91ab067446a49f1840a1882478c58b0bbd235606f8e7e919b1b3c36b8316913f17bc0eb467d8cfa105c20c8f228cfb3c5420d8f188bd7106466845038b2e1212062c5eb0e61015606c81ca8047019402f802300aa031433e850300c6017c44f8cf31a5e35740b282351a7a1a8447888d50a6a27f244fc05f003e0054205903119f921fe2a988038b3a13ac288467d80aa008c032805f1b3e3522062c0550046019402f80c51a92351c2048d4c818b008c02a88030189140e4018cf487db103c4fd40c580be345c67c4055818a106402a802300ca387c03288031c850a86383852e84d709ac04a40c580ca008c02a8f01100638da02ac02300ca387c011840d082601540b28e3c80ab008c20684131b2a38f2011c407018a02d401180150cfa01541f0850f07da104420982a11c910fb602f8407004600541f0850f018a02d444f8cf9054327c426f40558542007c00a85031a160fb433e805508260154228849b00c63924710846f1c8e0e7443f9165119921fe3fa88010879015602f84510936030c0318055003e33e4676846f19ee0e7467e862b10fe1fd4400843b0aaa15640c38ce69a1719f402f8411081e33f2261c77d102a130a33ec2a10cfa017c0328e1d19e90a860328dd7054236aa508c7cd05cd0a8650884071bae0fb4150805f004600541f0846f1a9611446a7839d00be018c696849b0186015400f862b10fe1fd4400843b0aaa15640c38d0a85430fb424d8a11080e008c00a8dd707c211ec03180610826393c72e8eeb1b8206ac06882a104663be2150c0631dd6018472e8023002a0f842378f0b00aa1a8478788f1054245940a18d249baf017c032850f1ca233c2508c06500be28442878cf11c5a10447174a1180be375c5088d4d08263c32508cdd700be10445088cf09baf01946d5ca111c59369e36b86d10a5d336638789919f4a0b92465cce30c31231e445900e90731c146d545d58b0226421f6c3ed1072) (q (ReplayFast.packedGroup 6 0x370201dc0d500754bde2c992f6a1f71b8c87d412580b204926f1c05b1bc53f6e02c8fdaa1af067c86b4d2580b23492996c417007201ba820c1451b2210447b0812b001e000c820532b80fe35527d0c0431f4147ae36f91eaa653175c4678f9888cf1b84233517d8dbe45f2993c58310a94c960208072a64749f43ea45bf8b7e17c2990c0f51ff94c7e716931d9f0a402a356c6950d593e362c284e30a023e34716531b8556455298cc36906ce033298bc5a30e754c564b7835904ee0e42989c04500ed19363368e810c994c46043808b0af14c3e40390bb09014c3695492b885f70bec36c530b8d9e1b44088530981ca028a983c5fb079a1872982c6230c3e17ec1f053038c7e1b62979c5f908d24bca87ed0fd0b0e16345eb53018942137a97fc7090c914bf62fe861ea4cb1c2c93252fb965a342c59a5263a4c63d8a97cc68d25ce1a9a97bc5b11f61479e8f38b2b0b062c720fdc1fb200d4bd6343866c9e7f1c1c79f52f3a59643c2978c08701120d0a96dc08b25b54bbe0e0833ea5db161c2ef52eba552251e2798946a5d341bc2bb52e7854a0aac33652e58bf2230434391530cd94b8e152825ca5c322747d988c0a4d302dc93452b38bf2187c95992df80a21872936c6d503ca49b296ec1b7020e0502871c02b21c54b6e1d08030a5b31b7476052d7842e30d2341c6830fd21f9a96ac0070fd54b4e161828ca5a30eb42274fcf8afe3f3a2abc7d910c6155c1944ecb8dc63b2a967c1371f5a44f4966c2b304494b2e2fc912d0ce2078c95b52c98d0e44b2963c6ab256a1a92962c70925521b62961cb511d72310a960c67704e9368632b8c069a7734ec68f8da11d514afe0fb8240a57b07dc8034d49881e106c6a452bb8a26146c7ad52b98e163cfa95bc6710d1a0972959c5f90ce2409430f52a985b24aca7d1cf191f46253269dd2a91a754ad625384dea5670b6c01852b1894a137a957c2b504493cc63768f3099cf1bb467352ad8b1212ec2ef52ab82aa23d418652a9847208b46964ef99a9e3be41198eeaa54f1c2c27b82db0db14a962d08e268e7b1cf48ac8c530b463172951c13503853eb63858faca5432eec8038b32a53f450c2a94d3b9db2368469d529d85c23fca3fbc05d0fed4a6e09f91408fa71f4c44852998206041436c528fa51e3b6411b8d3a876313d41d85297859a0b2c5ab52958cae27ba949ce8d201d09360ee824ca52316ec09f852ea48b1c3c8079244a51f08d411f8d2ca027404c17150a386b6428a946c7070c8d48e646582e284e307fc94287bd04e148a60ff922892c32b9c0ff8b4c91570ef445545b98b722582455c3bb17b91d261dc865f115513562de874886e30dc491c833c898f135426380cca5173e041ca495392a6184a301c7070db21804301528987921442943c675250d1e9e40a87a6a24f21b443588251e5e449c2ae488b8dda222a943c6df03fe4702942cf8305cd4a0e16586f510a54a0615c8270a4ff168c538527d8d1e258435290a10d4549ee7e484fea4f307fc93b51ef83fe47ba93bc1fd15210c7618e8718a4eb1acc42d52738b0e15fc5f052718f8a1e22937c2170c61493e931924ea4db1874935c05104093cc67ca8f310e7149a606484dea4cf13d488943f789ea0fdc1d84eab8dba3aaa932c4f50db13e761db84bb1f3a342a931c8271036342a930c4370c393ece0288fb307c1497e420888f0e6d497625b85a10bad496e2fb925282f31c1c0bc5259856a088a92bc2cb1eb9495618c9132a4a70ff46ed50318be640c2928c3b71a153df67be8f94a49f138c42d524d826e2232925c01b005e0f8287ecbd30b122f8a875d0fd0f9a0b8c35d86b521d5464e2719192a49309140468272a48f0b2c37882eca48b1bbc5a748b3804622ca921c5870a09490691d833c972b1bb437886ef17293a9636e8ea4a47f0cfc1a08089247548f60438089068148ee16e82df00613d763718f5ca1fb21dc87e523985621d1291bc35f0e8d48d63768d369d633ac42ae523383ee0b8a918c1f31e8148be7ad8204a45b07dc8e148bf839222fa915c16f23693b5676a86af0d7634da914d00f244f3cf443686bf1a7d254e35a8952a44b3dcc38a522383920642910c6e30f361e7c7c187290d760b9290fc6751a5d48760498e74a4370a9c3525219989e15fc62c521781d2027a90ac58b0b0a3122909c06d029148462c5858516693b5636e8ed4a41f2e2c2bf8b84a41b1ba42ce8964a41712ec2eb47118dba1c42904c6d5067940468088f94a32b0b5c4a64e75859639d40ca4ed5a32a215435a8ed4a40f1bb43778c26a40b17f4100861ea40721b43cc8190a403162c5a151ff8b22162c60e51fd8a6e29da60dc58b0b22306a8fdc58b0b222c828fcc591164547de2ca84ed00a2013428851f58b46209c4488e93224f3e9c0b79126a3e730cc7338acca3e31b9416b86ff0db147be7c191c2985716142c58c2aa3db3df480751eb8cea2102480c901109947a62c0858d1829479e2c0858d163d479602883e4a3c70ef489751e18b1e422a8efc6d10daa1912810d0210a09400e2fa86ef2005477616586f70f512be63778af8a3b7162c61a5023a0461aaa8c2c6e1230947660ff8d439a863ca28ebc71b0e51475608d8c86a3a73e0c40d903905c5474626985f08f1f20843c78148a39f134435151cd8df21d0a8e5c4b72393) (ReplayFast.packedGroup 6 0x6ec6a88cff110234321d2c6a320461aac34386e50cfa106c1d287310a1639846e94dd988e615949a143a5883619f429a872f0d5637641ef8e3f07ca0e941d084850ce209fc90b4e3f809e38fa90bc3df07ca0e8490b84849bb31b94878805127861aac6ec90f0a7874aec8784e61a2e243c4730822b2783006c01783e49cc31b9437f8719044a398400d9096a39b14ec2eecf8b024a17742d0864b00ca018401189a30b4614bc279898e9f1745e43448f8b239a1a8c2d085e70bb944ae275912a93ff23a44ff4345811602240438341068a1cbc36b857893ff022497a89ff04c14efe3799116a5d3030405e808b010e4ba29dec41b083238ea9ddc237047e3862978c34725e14ee6209867ca76f03143554ea7846e08fc11e8ea6a76b005c0138e290409098647482609a3b35dc3068d8284c34ed41308d1d132a283a68ed3b50ca626545014d1b9a3a346a9dad179017e02f4044808727061b5470f93aca76714d41f253b18a1e0f929d7cfe907e14eb60a793ab8112021c1a38340a75313cc2bd53a78cba07f47b9900ea74b00bc01682e0a747162c2c78bb4a7431c9c9cfc65d26cd4e760188183247d4e6e22085b30ae53dae2fc802d04ae0b7c88090951ed612b40c1844e9ddf0f74777539984ae0d246e0828b01d202829cbc5c3209d0b3e16782e4a72b162c420538da71a2cc29c9c5a122494e46221866aa71f0784997538d877a2c9a69fc8471a7e1afc30a49538ce6254a9c5c6f122f6470a9c4cb3f03f22a229c3c1fd03ee2b72380c6750e014e1612b896ea1bf11ec86f4a138bea284a996c0dd2659172e2e590aea70702240458670a70301147ff537f819212947ac414b8d961cb4978814aa6fb4c6c351537b89b61aaa9bcc6930d494dde3848316a6eb17fc336537383fa4a4a9b8c59d1df549be37b926e9f171a243518f8b0d494dbe913936d9cca1a929b5c58f1eb94da68708e350ae51c060ff89528d1f1a3c38083fd0c894d9e0fe8952a6cb1a64735536381da075a986d30d00614c6e259931aa5df1c0c2e687468ebb0d44378865711321d748074edd83764bba75ec4f325a1226610b8898912f3af444b8d269d7b3b74119822f1d793b7675782391db94d8602b80db0522417a914c6ed0cea48a29afd01106ca271c1c981d10d594d7637485950e613e2e8e690a11f15379e2d18de6a6131cbc144403f807e4c229adcaab03fa29fa9acc35105a20c9a4fec25706820cf436a810d13fa19c297ac5ff25e9430626990c0a6af1a1c86c535581120ac49905353848a05bc1928341177149d62d18f2f104649d439b5351877234f29a7c6e10b1e21029a6cded031a37f29a5c1f703f22d229a4d34915ee07dc54e534983fa07e453e53478452089417f875aa68b45b412e5343895627323a6d16d0e9944d62cc913486fb0df439847a1852a1e829a0c03500dd4cfe0498a22a66f006499b533d85a20ca299dd05912de0c8299cc1bb03094cde01683e2a53b00bc016929ca18b03c486253358086187410552f383d20ab411152e1847a33b294ac44921c1489e15a822892a7489c3588952a44f489c38746018c024aa47d64ff9891a1302562d295158e195c32e8661158a2b0c55883fd0e0e17dc44e8ff911814a5629a853f25293fe61ea8ff90c914a5655886590cbe2b149708ac28c0318042008648a2ff1b7c8bf86b10d5e458a8c4d1891f311e3e3c78504a2b312ac22750f98c3a4adc23792f28c8f17fc323502f9dfa1a2c3355011839a0d8c1c94fe18cf643d2760c6dd0b223b0276dc34b205d38de02892da9c6306bc04380f51fc137960eb859b21791dae078805f03821daa6eac089055a03326afc495073a0fba0f8c25d03e219aa0a9c1b102a6075a50ac1ab025d282e2fc866c93ef1a2433649f38b2a38da4f7c76700dd26f62ff910092b30b3491a493f9f0a0642498c5891081249e21a866a91fb0b3419448338fca20ca44cc2d105d913960b7885e8437103478e4125824a086c37e8533133d086e38581250436008c3758533135a24e210dc533121108662c39010824b1c0c383870b0dfa0494505892b12b2192c50a80c3016a01940318061003e00544cf854111a204740eb843903921f0c6ea8dff1be63cbc31682eb22b1049638187070e161bac49f88fd1262249c7ca890910da21d42a088190f1a20fc00f8015023a228c32589110b0e226406180b500c6075c28085051f22072427285a50bbe051c0a48df30072037410d8219024924fe325870b137a24fc4f5c587211526f637589ad9abe3e524c9c58f0a0923b638f82cd0f51192e32589f3004614fc4c9464b9bca27bc37792951c6226f432588398d124bfa325c9bd0f8a211c01189931bca4a544f780b500ca018c02f801511da399c4f58edb135a028c41c864b012636d24eac689225926f64238de513de4a544fb90f913d6399c47689bd0b42275471352ff85861a924decde513de17d494a86ef0e1e21cc42589bd0c9618c44eac2c3201926f601189930a6626f40308065228213cc38989d4a1f32064011899300ca017c76d89ad0bf218741d983d3137a16342824de580ca018c3438de492e3019403180610e124bfc36a8316923b0d2487c4839907225c4805891ca667440412b9208a6630f4c44e532f8c824aba6c8c48f1b210d5e0d283569857163c6154dc18692))))) (q (q (q (ReplayFast.packedGroup 6 0x462e02f80ef0199459e6b983230309443e040829b1fd543f66bf82fd1af1377e7f98ddea1f335fc17e8d709bbb0fc46ee86250c56363c6bc92af00363f4a853c0e30812204469850618bc235fa7fcc4091b0601142038e8b9d1601da7cdc62b1b193c760768f01847233823b5c49b0ed6362a77ccd7d1deb0e2c6bf4ecf81c61312753c2fd1afd3a8e24e83f293030a744c04ea185ee35fa74cc2351b193a2e0b58d7e9d1327fc6c6476b892a123c6c38d8901161daa42cc2391aed1fee14b80e3091e0174207823f046a08ec6708d7f1af235dc81b8fd91aea36040cf87fb1bba002c3be87e91d311fee14b87fb10b23a62730c15b1afd340615b87411a0139161c08d809c870dfc6c04e3f871635d271dcd8d046235dc8538d7e9bb301e40abc1571afd36f63168399093a0fd2564c0cd0d5a4184857473d8e721bb439e45278cea19cc564451f8a3e36f2292c5250a4e1d6a6e9cf291721373e0c581c29b7b145436c4d698a5a1b626b0d2a9227935768a38e3a88b3357472284591b11357622f84531b0d355e01781ed0c3e0f9a6a9c01d08091dbe068876e9a73013c08f4d33808e047a698c4531ff134ae39a8bde9a37050c08d4d198ee2130268ac419199934461d083e49a1f1bec323c6870c8d341673f8d25001e0fba5f6cbed1d8a3bac1178d4e97db2fb411b82311a3d2fb6754823d1a5917b62f68f348bd34a3c77c45e38376159c0c4431da4da081a014cf8b00521b945f685e30dfa1cc42898719094a47344ca85e90d4a4bfc07b837f063a0afc95884710cd619bc36a8edd03e117a637285e30dfa1cc4252868d0d4217a42e285670b2e3cd41c883791a02159467f4d018daa199470f4cff8db20cd433845e98bd239441c8455b89c6443c2ad4bfd8b9e4ba40664bed8dfa1c643728bed070a1a9434686870a264d1a5f6c0290dfa1c645fc838517d92fe60b590c497db1a9401485350dca225c95d83470696081c2fc90f8933b36f44ce8cfd04663882558c10d030926769dd823519d9263637e87190a6a238e0b2811a912f225c4718ea71a352626078932491c7225c11d823d046234aa410c67311c51bfe97385638d1a1a921d2c71b0e3e2e92014c53b00510c764ca93ad1f0109863398ab081471bfc18e4029814616842a1853500523e2c1308bfd17d62fd45308f91058b3e6c2ea42618d461a1c33d82c504c22fe45f686f309c616041d242618d461a1c33d927304c2297452c86f309c60e9639b918b111d098613085630e6d0b165f38be314ae1bcc39b8261912620fc7c840298a6a00a485580a30d461a1c33d85a11f161c347bf90fd058a09844ce89a7131a265c4c486f3077a19cc39b912f111d0b162e286ab0d461a2c8e68f8080531a8c34590230d5647347c58029058a06ec29a80cd12f203a429d8e1d0b9e140c6ec42c58a764734351868b20461aac01491550766028c343867b0b423e2c1628e510a6a33fc4108737111e0e943e289951db62d74559922d161d20865f58bf51a1620843e689951db62da455e922d163533fe2b18c070dee19f64ca8b688ac71bcc37a899516c90e9644788191a162fb49398504858b1a8c6e980290d461a2c35591cd0dca142c2cb856307be1bf42e290f10bf21b644bc926c81471aac33e8cff0d46408c35586870a320e9433e80a3058a104c2078d01038206ec6a98d0f0a6a3984699862b053e0bac3eb87850f0e083c3fe89b9043a34e4008866707ea12546b44d018d461a1c28c83a501460b1420784130d5619f4014868b204647347c586e50a6a03344bc8e6101d234cc315853b1a62173c028855521e2459c1ef84491ad1028e28e8519074a028c209840f1a01028e28e8519074a028c2088d04858b4734351868b0d5614641d2867d0052028c2088f8b0dca34446ab8f5703820b1407485351ab9344628c83a5014610446a786ab0d461a1c28c83a5239a1a2c811867d0052455405184111a3203842478f8b0dca345469a88811a2206ec29a80cd12f203a46aecd31009e33f2051d1cd0d461a2c81186ab0cfa00a48aa86e51d463c346ae8f591eae06ec745818d1b9e012c0514d5d8d561a8c345867d1f161b9405b82c501d214d4698804f1c9119f628c83a50cfa0fb46868f1d081a35aa686c4110812357233ec6ab0a320e942f0867d1e1a1024782467d8816103c78145e181de05ac03c43a5874a4734351868b20461aac2f08d670cfa00a47c58d0d12f214d401480cd01d21b94698804f1c8534c669890f125760812698c3df07ca0e847aa85030b9d00a600b802911d24eca686c3a50bc2359c33e86a30d0e408c35586e5038206d40dd8e891e12345477a8d0d045e01447674d158dca398428393469a1b3a84686818d1b91343605b80a39db642cc23f80a28bc30e9435580ef00f205ac78443a58d560e9467285e119ff03bc02280748bc305ac2f04ce581de01e22f0cf01082a3c1a1d2d1cd0d461a2c81186ab13fe45543438f8b074a358c68a84151ab2178429d80e10b9e06ec29a8d0d1cc234c467f848d1ac211d467245e19f161aac35190230d161a1c6b191cd22aa34542f08dd30ade06ec4bc8f5901d214d42428dd9a5660f7a6e9d06d0892198c29a8d5188d20f7a2f0c0e10a1617846ec8e611ac234c42468cff0b2e159c1ef8d0d21e23f2c672c18d19c933fe2e78e51037e) (ReplayFast.packedGroup 6 0xaac8c584329bc712fc2288d251e91376625880ab05563a248c54d258aaa16aa506c2ab1ff91fce69283ee841f02ac1478297231635f20ccc231046a35dc7a68d7c81f7083c4dc40ab83323f7467080ab080e4f246c480b701f6050c03980451b0610546c640fb9fba33840558407016e03ec6ec8d7081f74f246c484911fba338481b8d750156101c06e87f31b0a03ec6bc8de30372360414f82eb228e18944038d87010628326f1cfdd19c202ac20380fb1af2378c14990611af9378e6b993c91b12124406e932a837f106c6c640aba792362405584910333362c3f985191b0902ae9e48d8903324f146ba8fdd19c202ac6c081bd037207046b88fcd1b1606fc7fa8787102a22120dfc7f31b0a03ec6bc80b7028635fc214914d0bc235dc1168d7c81574f246c480dd1bc602ac9e28d7501f635e402d8199053e451c6b881bf1e96362a8a3c0fb1af24f246c480dd053e0032055d3c91b12037407d8d7900fe02ac6b981b7037235c40068d8083db4ecc67040dd81ba03840f64de38c4a1fcc6c28fdd19c210a481b8d750fe636149e48d8901f635e406480b7080a201c00e839f0752361c24180730106451c0a181351ae2378c6c081b9038235cc2bd8d8b0ab22f529e7cd79276708dc6c64f9b8102020c6ed8d7a8fe703ec6bc87f31ae206f46c0829f033206dc6b9807f279236240d88d7501c206fc6c5805b1f3633842088f4a9f371fcc6b893b302b23e6a9e6c40921394ece9e48d890fe635c40db8d7300fe066407d8d7900b606c46ba80e1037a360414f81bf1b16101c7a55081880e10bc6c690811b053e6e05b80788fe74f246c493c51aea038424780fb1af2016c0cc80b7208233849e68d81037235cc03f8f9b0fe64cac7f58fe907e6101c9d947f39f364f246c493c51aea4f346c081c11b16174c24780e101f635e41498d7d279e101c3f983f2a79f4f246c493c51aea123c070904120c233827cdc0fb1f3635e29e6d3c91b124f146ba848f01c203ec6bc829f1f3600329e2c0fb27894f269e48d7d1fba33842189060a793363407d93c7846a35e29d9c14300f14cbe5fc8d7e9fbb363407d8ddd846e35e26edc6671b0d0d5e06f80db03db35d481b8ce083d73a846c040fb816e031c0f58d7103da03ec1ab82230036055e0ab8fd286af07ac87c41ed83d635c405b80c7028607b46708fd300363a9c11141ed83d635c40638d7f22ea0bf473641eb818e07ac1748ddd19c203ec1ab814500da363c6ba9175035e06d40f091691f9a362c99786251b0a285424d8fdc83d702dc0638223003607840f581431fa645d467041eb818e088c0f581ed18f6147c0638223003602dc07d8075080e40dc6ba92f31af602040f08d77045218940cc8d851bb6363411d8d7d0d423624070848f07e634143fc829b1ec236047fa81b91f99376e063822303da376c1144ddda76602dc10f81231b1a04b46be823b1afe35dc0218ddca76702dc06382250452006c7e983191afd03ee6c68ce1018e08f411f8d771afe35f473682fd05ee35c407d8e3ea2eb4ecc6bb4fdd8f0e1ff41f947e390621fe21abcd8d1afe19ec06382371af20d5c6b882fd044608a40f685211bb51a1628c8d8a86af05146ba805900d206cc6c082a3036a362c39a849f035e35cc03f8199018e417c3be87e30fd21a14312822922ee0ba41ab8d7a8eef002c6bd83f50c4a45da07dcce101b236040cc80c7018602f463d80fb1b1e40b411e8d771afe07847369171278e0bfc17982e90c4a18e46c286d908261ddc6c581bb1ae63f3479991750f0e3d846c187fd0ece377c03784fb000a21c41f88d89092a3f72816d02d19c14b5611f8ce081f7338407d902d847e35f207dcce101b203ec6b981bb1b16127c9e48d810332031c06180bd00ae31ec11e8d771afe0784736877722e20ba417f82f31b0a18ec36c810f1bbe360c816917525aa1d829e3c0c70c8245a23bbc0d90332104c24d87f720820a8c14a8d891b1e14963508d7c81f74f2467080fb1b0a12743bb823d03c235da07dc1c5024605bc0e18c7b0a4a03ec9e48ce10eee124c24c8d891b0e4f1c1d38199018e030c4ff8ce118f639b417491751b06014420f92db255218ec95c477781f601fc0cc80c70eed4f26670829d05460a5c6bd8d811afa4f249e353cb85d2088a9e4cfbf06da454a9e3c23d1aed347614a82a31afa363c07b84a720a504b66b890371aea0c1c07782a705d208943128d1d1fa601d40a18407278e3aec21884291b0636246c28399091e0fc43fc8f6102594f1e0778ddd82d63f4a68ec7091ae240dc6ba83071b1a00cc02180451a3a35fc17b8d8117f20c646c18d8d1b12105481b8d7501c2016407780790852361424783991bba1fd47f487ef221e0f0c6bd8d2108b11de611e8d771afe0bf47df443d81e61de21cdc48d073610f281bcd8d1afe40dc6bb823b071635f29e2cd791dea1eb674c8d7c801b06a402c82eb00123fac3a887ab001a0872004c00700121eb23abc625080e0ff46c2805d0ead4f0e14782a7055235e46c081dd05d608743c187d6860f06740cf8d71060e36029ddc23b1af94ece11e8d8c8f5f1ebc81453ad9c8635fa9a1c2b318f600ac08693430db24ae4383822aa68700ac15986391d4208aa974c3f3251f104c6c64f4b89223d2a939c4251b11485e6bf8fd91aed473607880ef0d55)) (q (ReplayFast.packedGroup 6 0x363c0b7930b005a006400f8025015631ec3b38d8b0ed60c940858d71034600b463d87330b5e16b42aa85591b0e113c1c0837b1aea1cc42e984711b111dae0858d7118f602ac0b7930b0a5a363c6be815702fa0ba418a8d7905d636043b38d8b06ae068c147807f00b21a7c3be88350eea1e4407c876b0e6616bc2ac8dda8ed702ac1bc866706464f523b3c025003e00b400c802b0e8234047a983788d3f042c6b883151af205f41758d8105d235f40ab852d1b1e05bc0048d85005a006400f80250156126c24a8d8b1b0e1d04333832586f248ec70f417d9afa055c18a8d79001236140be8d81064a1dac74b43259afa0d5c3b3417d82ae0d5c18a8d79021635c444080091b0a007c01280ab0916123c0668d8901e23a5a0abc3570a5a363c18a8d79021635c40d180091b0a03e405582b7056236046bd82eb064a055c3b3817d0936123c2aa8d8b1b121a7c2f38ffa8a5b0c546bc87ad0a5a00246c283151af218b40858d71054a4f0c6bd452d8012361418a8d790c5a042c6b8852d06ae14ac3c18d7c8a5b0c546bc87ad021635c418a8d790a5a1e0e6bf82eb1c8514b600487831b0914ae0048d85021635c407c801f004a02ac06780dd019a362425284a11b163a6c6c3431580560c5429583571b5635f2295c16f062a14ac015852d0ecd14ae0048d85021600ac24e8d8f056a14ac1154315862a36323c1c49d0ecf042c6b8807f034603e41478750862b05bc0048d850216007c01280ab062a0ad43b3848b091e40b40664767821600240b78315056a1f8c6b881a300fe0164147905f1ec21e543eb4315a616477c32286d3022100263b38d79021635c400482eb1b0235fc9e283151d2d1d9e18a8ce100120ba40159017228d0c5618a83fd00323a2a27bc10b1ae2007c01280ab0ecd0c560168315080a13dc9394767a14203dc6c0905305d635e227bc68501ba00b418a8405021635c40d5849109ee10a467044f7805a0c542028407021635c414780f909ee3fd473f8f61000227ba27bc00905d2042c6b881451afe35d427b8d7905d6391227bc02b044d0c5600482e9021635c414780f9003200ac06580bb091612bc25484a30456362c6c38d891af206ac04180dd05d636046bf8e7f02860c54039838119c204a60a28d748013042c6b8828f01f2002424584af0952128c6c58d871b1206ac04180dd0ea1002600c81290012362427b90d119c113de3b38d7d00123624016812909ee10140858d71015614646c58783028605146ba911b113d1e0e1ab810b1ae20a3c63d82331af2190c320810d1b1e35cc24f932a8ecf00246c4802d0252101400f80ab01ee416497a40098d0a03740168129080a189427b810b1ae20a3c07c8c7b035612443a8807f001235cc6bc810d0c8504a62148ce1062a35e48a3802b015604a415387ae862b10a40f64129821635c402c828f01f200b409482a705520a946bc8d811af606a404083151fd603746c48425080a18944d981bf8f0626e2094c10b1ae20a3c07c801f004a02ac06688692316033c0798d8919c235d40a2819d02523f6c7b080010ece06fa3d7c4991b1e1904112479580564f2a3c9c28f01f200ac3a8852d85d2089a295c2db1e29055e3ca87e520f9042e08581571afa0a9c6bc8e3b03d9055e0ab85298f5e33820abc10b017200640ab410b804a042c9eb824d9af204c46c6410b8176042c6c093d71af24ecc6708ff71afd04c60558235046e35f48c58ce0821704c429687e3020e35cc9eb8d790212042c294805b18f614ac36c8665049914b609887e3020e35cc03f828f034a4f5c6bc805b0212042c294877d100a36f43c980f918f6362c6b48d870ab2270c1928d7b0cca1b6421f839d0a5a36126b4cd7300b6199c126c24d1af514a663d85291b16126c24b8d851b0e198c6b4452998f614a46c29165092a361a8b2c6630a561b626dec1310fc6041c6b981a527ae35e402d807f02160424147802d20be36f46c59165091e14a46c25165805a04240858131020e35cc0d2807f051e4f5c6bc805b0fc6417c012801f0156122c0668dbd1b1636243c080f11ee335f474bc23319c136f663d84910936361431e927313b91f8e00f80250156033c06e80cd094e3622098c1071ae64f5c6bc801f004a02ac6c78131019e03740668d89094612942508d851b16361c2ac91650fc6220a098cd8f020e35cc0d293d71af2016c03f828f1ee23fac7f481310a4236146de8e971b06101c989928f19c13dc60848107093e12746c58f711b094f5e75393d68c8718ec32186d8a05b362407b80f120594f460158224851f4f4414781eb05b631ec151829b1b1e35ec33292b8851f4f4414793d78056088a9eac9c31b0d4f4e2088ff919c14c0e74d8d708c7318e498153d19af20a4c6be829f27594f263a186cd0cd54f161bf8d7c9e9706847a544998926127424c8d891b0a361c0458868a28f35f43d7c23f1b1900160d48145000a1ebc438c0dd037f06fc03740058352016406e8001000a000c01b81291aee1e1c7ef91710ffa18944388d850c82363c7fec49305463faa7eecd851fba189c6c64fdd9b0a0e6424784071f9b0fc47f4881111093bd66c18d850732123c02e808b080e037405584ab1f9a363c77a8d751fba017c077918b20a641641548d791af63604316819f275e443a7eec4b708653f3625584b70156) (q (ReplayFast.packedGroup 6 0xc01c80371b0635dc7df81e11bbe0ba41829302825f016c11b8ce080b702ac02f8d8d13fe016c6c78199026204bc6be82ab0d220332097c13100b6363c6c689ff00be02ac0ab8d89094e04ba0abc131033218940be8d8500b6363c6c689ff00be02ac247840f01f60ad406684ad02ae361c408839d275d04c60cc862502fa361402d8d8f1b1a27fc02f800918f602e407780f11afa3624247840f026235e431f823b1aee35fc0218e6d03c20bcc01886391bbe0e5c1d68d8307e2361c7f490a683470c044a341319b1a02ec05c89ff026106666c689ff033235e40d180b9017604c20d1c17d1b0a36340cc8d790c56016c6c789ff206e35d402f80ab01f635f401282ab034636240668d87091e103c259839d1f9a362a0ccc05b1b1e36344ff90371aea017c05582b5244e4abc8b48307003635dc0cc80cd1fa601d40a18407206e35d402d8d8f094e36242598d8b0ba6037424584c510261e940e541999b1a03bc9dd417da39a016c6c78dd91afa12c46c689ff00be02ac097c0cd056a4f1a02dcd8d00b6189c6c286291af218940be80b9025d05f66c6805b0c4a189c6c286291af210a403a8c931aa5016e02d932f1b11016e02d8d851b1a1fec6be906100b636146c687fb1afa103c06e90371aea10bc6c1817d1fba3fa46c588111dea34c46c3405b8cf6016c25186a280b736344ff805f0012016c6be8235047635e46bb804303c200c41cf83ab2669016e6c689ff041e40dc6ba805f015603bc82c918b20a635ec1548d790102077471d8d8100b606646b8819f084e0bac6c4821d01ba1eac7fe41a3895a0aac8c5417d891e102483f4157a06e35d424784b31b163fe42e98ece825f31ec28a93471afd04b60a290f8821739940798d7501ee3624002cd7f05d20bf417b8d71000a3602054c0d91aea0d5c77c402581ee2832006cce1004a003429240259d1202ac01282ab0f010036031800c804b14a46be400d846635e2004cc7b001236140ab8d73021a043c006849d093612542478d8f1b16361c6c486630db21cfc2f38e1c801b055c6b9810b1ae20a3c07c801f004a02ac0d18d8b015200346c78f9b096603340968d8922361ecc0788d751afa33840a288d4825b00346c7812d1af2068c6c5801f004a04bc6ba903726363dc2097c0a9001a363c7cd81a31b1606fc0968d79001236140858d7100b20a3c07c8019033a410473f8feb19c2050c7f4817c801b068c6c580a9037e055c6b980091b0a042c6b8828f01f2006400f8025015604bc6be87b31b1200346ba819d208233848c580ef09563f4c6c38143010639fa006c0a90346362c0978d7d021635c40968d79037e0a3c0048d850c5a003418a412f825a03ee74c8d78815304b46bc80091b0a042c6b8828f015207ac6c7862d001a360415487ac8153032c0968d790346362c0048d85021635c407c80a901ba0d5c6c48d7d09ee0aac152812f1b1e35ec3c2862d01f507ae0968d79021635c414780f9056e0ac46c08d7b03520bac82e412d854235d481b8ce103d618940858d7100b204b41538d7d06ae0a3c1568d7b01020acc6c081a91fd63fa400492e91b090a8609681eb055a35ec040828f054e35f41ab810b1ae201641598d8103523fac7ef80f9003239fc095814319c21d5c03b41eb825a0a9c6be8357021635c41598d8103520ab46bd80810f2504b60d18d8b02ae35cc087810d021635c414780f9005631ec0df812d1b1e18e47cd822b05d21d440d493431b0104b615080091b0a042c6b880f9005604b4670841127a218941f987f91ec2088c17489b303d504b60048d85021600ac1118d8d025a1fec6be42a18346362c0df810b1ae2007c01280ab1b1243742528d75019a06740788ce1028a068c6c581571ae600246c2810b1ae20a3c07c8e7f0fee020c2068d871b0615bc7a141bf803e009405580cf01ba03342528d88834700ac0d18d79037e0acc9e581a31af206fc159810b1ae206ac0048d8502ae35cc087810d051e03e40158c7b142a1e1c3fe82a10ea20204041800b1af6361c1fa8625045619a418486d8854300ac19241bf834635e401581bf05420d5c6be82a7064b14ac31282248543360415080091b0a03e40858d71037e28543c387fd1fbe068c6bc81ab02ae35cc0868059051e00ac3a8910f001635ec1fa82ad0c4a44f411542a18012361407c810b1ae206fc50a87870ffa3f7c0d18d790356016414782a10ea2443c3bb42a182ae35cc0878c7b06ae35f415393470c4a14aa0dfc1a31af20ba408580090b42055c6b9810f00560a8411341a39d3235f40048d850346363c3168325021635c407c82a5055235ec6c082eb037e2852192c10b1ae20c943c1852a864b00246c281a31b1e18b474c8d7d021635c4147800d2759068e7cd81a2862b0e0c6c041a39d3235f415587e3021635c40d5828f01f21e0c3a8417da10201da0abc1570a5a363c0858d7100fe00246c2828f003e009405582ab0fc605f4066918b01e603dc6708d751b1205142478d5482fb14b46c7810b1ae2068c03f80091b0a0164147848b095a129c3be8d871b121ff40be41578a5a363c0858d71034601fc0048d8500b20a3c6be83570d3e1df43fe8157095a129c6c38d8902fb0e749e983ee82af35f41ab810b1ae2068c147807f00b21a7c3be8835062a35e40be8d7f05d6360417481570a5a) (ReplayFast.packedGroup 6 0x33860b492aa8d871b843614c938dc643aa63dc6e1233d316e2c78eac98970d2c98a4c478dc64a0a50ac6751cdd28366d2927c93f3161c7ce49f186964b4a4f7c70b252127a62c0919287530e7c1d4851093cf19ac33884b11cf12766103820b03c64c224e1c6dd0dc62cea050c0e70141190e40385150c864a324dec6cf1cb5235e46b8f0693730acc11449b39dee3e4244cc6f711312626163937a91ab12dc8a2489f8b464ca2444c2c30a5a4b4a440c6fb202a36744608871856a39b242cd1770679202e35f82ec900b16348f147fb8bea49ba3fcc4a7006d1fde36f86510bea19cc42493508fcb05bc97b47e38b3647423ebc3d711391ebe8fb908683db0d2c0f647ad8ece3c9c19e47ab8b1e06423cac3df07ca012c7aa47939112050234ec5c92791171e06685c70d3a4f2213ac0930b223ce413a47918dbe1b845f242e182120b823c3c67727290f461e8861c8f0b4df435547838bde3cd23c0c04f27611de68718e4e8a1b143408d477786220c4c15980dc8ed73a5472b81451a591d9e159822a851f17d4147475b8dc244323a3c5a31f210fee1fd87468eaf0d6416b91328e970d7c1fd92368e7f0d4455646b583fa18fa11dd0c90cda0d3411d46b18e3e0b44431469f8b861a1627991248983123c260463f8dc6215c39488370f9a18fa320c67503fe211c3e2863f927a184a31cc5430a7e290a313c0fb0da64a522d7c6ed223116b674691048a5b081c813820a8a5741dc33845298b12482a292c48f208113de36a82db05b2498225cc2cd247112be276844926d2144224cc0f31bc9122e3738ef125d5120e25c85a523d902be2fc80fb0c462314024827d015d11d698c92ef0d59109e1e8862287fb193c3778f4087f70e3c1c6931b0e890fd60c2818b037615ca1f9c0e701490fc62c78eb8875b17e430f861d00a240921d5c6891cd50e5e250844e87030d2c9ae437b81ce0d5e02380a0864b197460142718cea09c218ac6770ce62b62187cc170cee2b6a184c57f0b4645ac2ae428b8ce20a2c2568474860f00bc12e82b11bdd087e0fe821f05cd0c1622490a88603181c07d42ff82c6262203bc04300ed0bde12b834905150ab6878805121550aae59b8a871cce2ce2154d35725ea3d2469042a582660b5c7db42a18d0e26f2149c68d21350a3e1de8d3c849b0f6468b423d8d6e3cf211dc245064d04c611d813113b21bbc623864b264508ee098823d1fad04c611e86ed0d6a1ac4625813118a22cf432e81fd05c61f2441b86150c2608ec3398bf5239e306210fcce30c2904c612686ed0de22e243778c550bee1b9c4f489e70dd614f4539864507fa2fd4330806d11822274098821f1a9d093637686ef18aa17dc946423d8d121bb4377868718a9087e179821f2572377a11dc3bb0a6230c211ac02d1bd508761a3838e841f4abc33641ed85860e320f5c58f1b7614120f4c677101506fe33b80930b2227c20ccc67b141505f69168b2c82af1f1c9164131885a419c355412f8cba316a094c2570ce103ee2248670815f027c0758f7e8157163c2c58c3681531b54366830e80b712440d687ea806f0adc8ab40258202061a006c0412171002607090b6800f07848b8820724d62272002c04b25b5000e00180bb017202cc126800d1aea001c05780030166016c67080ab0012360414a8d1d1afa36240028024801b000c0798d7d000e0a546c082931af23c7490b4007801a35f402d8ce1046635e40068d7d000e016c670803710b10036003800301ee36240068d8509221a12006c05b091e127424d8d891b1e00346c5403783c2000c05c805b19c208948a38003017202ac07b84991b12363c24786411b09001e00381291af20026750805b19c23f048ba400780b633849e780091afa001c6c0802580b633847df8d77006e000c07d8d7101e635d40a280f71b1206a4067805725e635ec887876510e10026003805b19c208e411980091aee07846bc4009800602e402d8ce10466088c6bc40079b02000c05a805b19c200240978d79026202040418d7b1b0e07a40038d831c6e35dc0128d8901ee08e46be4025801202046bd81e90106361c00180b51c6e35dc0128d7d00b63c02003c131000e000417480fb1ae206a400180cf00b633840548d7d01ee03cc6c48d75082e05148b9806e82630ba407d8d710352000c067805b19c2015c7f58fdf026200948a3413181f635c400180cf00b6338402b80090156362488d80f71aea35f4799916721ad0096001805b19c203cc012412f800603ec6b882111b02033c00480ab0e16220418b8d73025b0b5c0c2410b8ba616b207dc00301f6016c6708c7b025235e408587070a2e1d6c80b90fd0253016c0f640fb9afa03ec00480ab1cc23a9c0a040a980b614a2001cd8d0006016c96a40039afa000c6c64025800a35d2001c0030c4a0092001c05b19c2000c0318ddc800727fc02d8ce1001202ac63d8003046e08f40128d791aee35fc8298fbf03c20bfc7ec848b05e602a46ef8d83083204a46c289f9025a38fa094cd831b02363c25784a909460fec6c5874b0906116469540dd8eb60892001c9ff01560aac0668003004b016c6708237047a35e48b88d76800702ac4ff80251b12016c67084ad1b0e12c46c290430ffa1da42598d8b083603740978d790c7e000c3bc806f1ae235fc1c581288007016c670800918f6)))) (q (q (ReplayFast.packedGroup 6 0x18c38d871d17ea13cc198802902490cc61ef80630e362fac6018bdf077a319c38e8bf500460cc4397843f089a15ac092864b00361bec36a866906851bee633802323e21e5497a86fb231d1e5638d806316d2301c3b382171969192e00a80630e362f7c4d38023247644c455e80a701263212092c3df00c61c6c5f58c0317be0ef463380231812049460385ff25ea1c1c8c7443f802a335c38d80630e3a2fd44d3802326ae15ec66a81830672125c295866f003a2774669839d1d4e10fa198c71b00c61c745fa80230aea0cc439845dd87ba25ec28843a5814e0994024862283331e547bf412797d222ac60041258e421adc4ae864f12d5046636c80c3802a41da05ac44b0b8d0196302915880c71c0c87b802280c309140cc405f8b863ad2011c3a50e3e1c746bf8b9c80430ce40c44015804214ec00a4021802a14fc2ee8014803f0e641e04015802a267c0118015003e24e437889ad1211007e00a8021003e008c032806109d645042d0805f069a0d9444589a280bf008c00a870b00c2018c18b82c91212017c69b86ef0faa266202fc023002a48d44d1401f8046050c4c5870b003e257c2a9805f2162268c4ac890880bf008c1a6836513461bb444585a11c321c4c4c74021802a22cc29e8021002a192c4c5858721162422010c0150a6e22ca00ac541002a228c468853323c222ea00ac0150a7204943258143064214cc00f805f0042240c4888e791229008629c812502860054190805f003e14cc010857d016a259c4e482cd115a48d437789cf138a0d944b840b5a11625f46dd89e080bf14cc29c892b1c31007e031806105ae0d6418b40158a72030c05a801f002a017c0a18533024d017e010857d0a66150482140218a6633a42a08021003e005408c806300be0c844deccf11c3608dc7194021803e005408c806500c6018438589bd22821b5c18b837f004233ba674c5390a8224ae00f8015023202d406181d70b42192c031805f1b7e234449581c91f2237cc674883b045e39626dfcdbf0b0e414a6dfc01f002a046445d81c91b7d414e87f908b1f22228a821c8d11176422c4514e1980ca01848d54021802a0084829820499df018c02f90431c3233b41168cee9c3308bc11c8e18a0a70d2c00a802121b61cc2821c06300be381c67582331c11410670c8cef045e382281bc5930e6140b62ca914a9d130d3474450298e3a4c9a71fc2cb1c7d4056165871d1eb940462fa821e937b01940318061137a45027fec4d90d4d3c8e2c291a09ad722dc36991249acf096c1a14d0d8db20cec9a2474b868e0d7c91e874a84d709ac62f865f180909ae32c86531801086e1358d6b04363c8a135c26b1a1a359a7fcc2d1059a2bd27fbc4c909ae2ff27f3d36f042e34d27eec5fd03c2187a7edc37725dd11d623a931921913f669c393889d87021c7614fd78e5a0e52682cc4f0b4631623f9c0930005002e682800b0fe515b62b684ab25a13f561a4833c9f9b1b7c3708c3a8ee3123422a84bf0ee202527e4d265261913e627d84f900613f0624984c49f6f45dc9578a0b04153e86021820a9f3f393c69c86209f3b04a425691009f3701241054f8d89ba1a9a14cc71b0e3e2f420eec1dd0532092a7b8c60704aa19b27a9c3491e87095c1444e7b8dc6163c8e04089811239ea79ec07f1fcd0cde0dc833715613a2e2fa81fd1d153ce67bf925d22493cce37490889e3b0d7c78ac34706793c06403866e9df307e493b4ef78d9a19b277ac58f235d0bee95482fa9de306f40d8838e9d6302041488fea9d5b31ec1724db7810201f46db4495892a3a9e82d8d5e9d43166c26986ab090a03a46ca4d619ac2481421b4e9b84ae282a6cac4851b2a120274cce99184219dc5714e998cea19cc5634ac58cea19cc56247559d1a17d43aa4e97895a2732746c6510bea4d42745c6530c2927e62d189f89d131bcc2d18f989cff3f242ea4e7983923e32737c71d0e3e2c0a087c18b0312423c087802d01921014297485b8fb2209419486c110b539ae0dd81889cc31f6c40d85d49cb7138c38f910c9c8b10d49ab4e438392402c93892129c7f1bc466c4e3ba2f6402a70fcdbd10d937de34391ce9adf1b746b74deba55200c4303894c9bcb1bbc32b870e9bb3035c6ec4ddf869a368a349c4ad089d08861108693251935866b0861c9bbb00b400e811e9bb7091497a44e582ee13926b0d0e70406188a05fc0bf25521c2c7ea8d609bb31154246814c9bab16140c8879b0f2e3e0c4118eb09b7b20642ea4dbb9b761752069c0d3029936962c58bc69b3b162c61c4d8f876e119a6c6ce0519d208fc6fb4d219a424bd26c5d177112d362695783169b0f43142444d859b022d2a3d5d1e11821139698e87aa853f139497b429b853e0a6c76b4d8383e60fc2483c9070a3a43347d84d81a3c230f26bfc689272d0fd61fa8578822b0d4439d41138226045401848058ce620123fcc0f50ff135f60ce90288ab716042ad4d0d881e34326bdc6e9225527f61a489fc9af319749b94d7781024d82623c71b188d283650687d49aeb163c0ca4d658466457a24ac4951ac90e6e229839a9ae7123c9e64d7184fa3e7a006c163001935a62ce92889aab164c9cd40d181a24d026a9c2c320e934f60318dd49a630c648084d2b8b2a415a17fc43105fd172e38185ca9a3b03ac86f45578e3e155a680c05f1f41) (ReplayFast.packedGroup 6 0x30045b38ba30dbe0a7c5fd858b136a216c5f983811e8e2aec33a887c90b70d4498b85a302ee216c44749b583ba1bec6048c0116ce2e8c14f8bfb17d22c641a882d117c22fcc37d8c0906a213cc2c58439180a1f0c79793930e750a7e5d186fb181230042988be9136a2fcc58c84390f863fc414f49b585a21b7c37a802302ee138c42f87db0fbe214c41485f5136a226a602cc0100462f7433981fd04912f8636f86f500464c5c2d184e3111e462441285f51ec626d67228c048f731604271927b201516b6279929483bb3b0c7ac81dd220a21b443587d90f720d4499e8f4702ee16b470c47b9a20a21d441f886b1e5e21b40118ba10f722e7c6b091eb15460e045ce9317079e0d3441ac1c51db51ee63dc838119d11ee62cc910510da1ba40118cff23d63da455141dd9eb23b0c378910510da21ac3ec87cf1f020d4416889b51e62466417685a110be4d6409181730f7220d40ee858f0b162f8a0eec1ab004647ac0ee87b51fbe3fd40a18552906b1f649ac824510be19ec70c84f325ea3bdc780852e8f73441443687d926b2217c0bb816f05a221ac3e786f106a20bb44da8f31093e46640d585a10ba23e3c3dc85931f611ee60118be123d607742d588350f713e3e3e2843916293e067618f59220a21b43e2843915fd3d667ac8ec29ef716747b44f598df61bc47ca8f5910d91ac627186b09eb31f1421c8b1a956b1c1c15445ad86a2441443687d9162216b48ec909303e62ad47abc2451aa53b0e37d8b6916c63b0c5a94f4786a23cbc7f8873b0b424cf40b789f29e3f05dc2c28ea69e374bcc9464ec39af22bba753c87d1fe2217a5f0c58f0b0a2f824e9c69b13a612a486c4ac9a1e60d9c1b486890dd2167473d837d15913a1e847831680cb1a2403290f29cf70b1c7c74e79a45a2d8a3c2c9110f0938de8ce832691ef1c0c47b4e318b161c4270cc17717dd0bae32b8bfe80cb0bac0324df38e0a0c641fd4deb93e629626dfc58b16c135862c58b9e82230444126803099ff16145ce48bb8b22162c5eb45c38b8622ea677c1f703f22c52674cb531546476457f4ce3837a14ba670d003162d335e1af8da289ab0b1c26a4cd59db63d1c8a24cd3858e11d62e5847489ab241c35684d4811303a40524015802a022265ac0151d851d2e00a874a992300547e44c89802a37aa089c0150225321600a8d6085f7005417d40bf802a02fa4f3c01513cd1fe600a87f887f700541fd4785802a1e12295c0150a5513de00a84f68c0700543014601802a1802245c01509150a4e00a829288eb005423a4c83802a3f8a002c015000931f600a8e36806f005401b4ac9802a2b2263dc0152589319e00a939c97fb00548734abd802a2ff24fec01526fd278600a933a939f00549af49c9802a4d524e2c015248126b600a9318934f005499049a3802a38c2356c0150d59267e00a92ea93330054851498f802a3e8a4c5c01519c1131e00a84c692fb0054954497b802a4a2a4bcc015247525c600a923e886f005421b48f5802a23d24b5c01520b1259e00a915492bf00548844939802a25e2495c01521c9245600a90e89223005486e4909802a3d5a3d9c0150f65241e00a8f80920700547ac40cd802a0332018c015006113c600a84f091ef1a2412b80650e85171e33a85c68d3b181493345c783fe39ea05ac0150d1245e42248305016a234434e825112f23e3c2e348d18d12112418288b703e21b3415790f2816b005406580bb019202d2130c67504c122ee38189069167170c49748ab83fa17d416591dd1ef5228e6718e668adb005471482c30d121f543538f6909ae132423893190ada19aa3eac01522f21a2436286c7058643cc3a189f7205e1a9c0e082af20791eb61228ef28c9b17fc3264795886a43023a6c2450cd91ac6358860b1a151c8e4ca8b5a85d70abc0f882eb0e990196854806513ed13e63448dcd09f21a8a37dc01522f2172c23a82c71b991b3e00a86890d4637348bc93c90cd642842b6c6cd21e513e600a8705138e42843a14329869a0ca221fc80520350bae36792d10ada42ba092c34b0729018e78f8f1b0ab23a1a011c71b00c6008c09286e70e3a2fd44d3833f05d60d062ca8964867f00542fc84490ce2096c19f84f907b642aa19fc015089217e4338825b252a0cc41a0833307b60f2c9ce42eb80c61c6c38e8bf509e6018c38d871d17ea10fc5ef81250bf21b9c011833f0ace15ac84a92c90252096c12c833b06722af41d28d0d0126320c37e871b0e3a018c5fa85930e5e04942fc86e70046147c94f852316d21eb463e82eb18fd0cfe09285f908d2018c38d871d17ea10fc3978bdf024a17e43738023025215ec55e8093074a1bec19f82df1f3e000a37dc51b19fd10fe01191bd024b1c6c03180230e3a2fd409285950dd22592092c0630e361c745fa84f30e36018c38e8bf5024a300c4d38023224a4a540c1833113fa0d041038d391df232221a0c015252a060489284490b2e43047bf84d71fee0a4c12c866e8663005494a8183224a112419c852b0cde3d5c26b80990a050496031871b17d6300c1ef81250662018c38d8bdf077a1c745fa80230e5e0d042b5843f0c97095c90481288683018c38d872f00461c8c35d872106822c6c12b8abd18f623da198c0630e362fac5ef83bd066110fe55e8093190a029c0238c908663008c6338964824b)) (q (ReplayFast.packedGroup 6 0x27bc49c4311825e02fc3738311026e04fc24c8403005e179a201c12f0dce02fc1888137027e100c24cc51d0931179e00e82052609100e2fc8f8e862304bc05f840313c2240c87880510bce1aac38586e7040a3ed493692b307c23d6c18884730a260e2c2f849038e1618743118d37131e35022f3c4d3099a0e8c2f39141080a107c89144039fc608862fb82210e16100c4ff84d309ba0e8c7c780cd080227ba28bc6e70bf24a9a219c1c10b9d083e8bb820e817f3eb409780bf1a7a240c1fcc4cb07f21c2c8a290e31f6a368428b8432920704bc7db84cb019202ec4ff83f912063c6221bc225255e486a219c6e713fe3d6c680843708653ede4ff862325fa10da69ec70b1f5a04bc05f89ff09ee43c47db9145190a481469e8fdf027a0c5a7dbc12f017e3eb487889890e1627fc7da8da1027e241c2b180cc9b4327fc27b8da106223f7c1bf86aa82670c641b1813306193eb609780bf1fee22741ea88c10e1208147ee817a9f1f187484c861e8a0f141c36c4ec3a3620a226fdc97d129937e62fc86d898c3241c1c84777a1e204ba05fc12f18c202fc4f0870d13fe154c983870b0eee43c44c78da1027a37ec0288c889b4327fc6a0861d00a225f46d083169a831b546a0498f869a0dfc8068f308eef1c2c097930713fe1fe43bb813d0a3a14846fc8dfb00a2186c4c74dfba15604ba3bbc31124da1dda630c0bf025e0c643fc8c609a6f1b5469b4df993fe188c30f83dd17f91dde37386230c3e141c36a86cd0eed318618c8c61191f1b546474dcf80ee4c4c3114da19fba3eda6a0c5fd062e34f695791710d4934de366831099cf0f2c30e4c8fa4da187a3fcd18713fe180697f91450ff207b2188c3130c020c42089d30707ae37d430e85fd022531869678fdd1f592b1626b84c9019927863308da08c033f7496640bf8e1a02fc09741a3a28a0d2c23c9148817f227446080510bee1b9c4ff80bf0346154c98384eb18f5068e29b88c106321c244ff889d00a218042fb84030dce0f841d184012286068c3559145000d068e93490430346173a05fc7090bee100c44e88c100a20f5c1e5855313fe25f418c8137226602fc1b180cd09ae34f24e9c9ff09f126a633a89a8926309140df49118ce624c242cc2d710b110f64ff843c90b32164926443d92721aaa152c657189909be8bb9169050d04be152826f13a610f4097896f236a0d1c1ac82a505d60ac4350866505ae34f425984ad09623c64385818709e63e3a350c4a70d42136c65a8390887b1a8c4ff812f068e0d644b782a522ee0bac265843d09b6244438689d313c235024e9c2a5025e0d644b7917705ae46d40db888c887b0e341c7830d057e10f2488c2d706b24932210c591181904be09782a504dd0c9632e8c6084df14e4175412f825e0a941b2834d064a19ec32e903c8387244476d412f825e0a9429982ea825f0c9434482a504de2b148a282eb064a19ec4ff865d025e318481d871b220a339c163838b10da21ac2d087c51e5e274c6f3858b05261e64423813f1b9e070c2108f7f02de2b64155916f032909be56289ff0d560b1c23a82a5064a45141038dfb0cf61b7408d865d18c204bc6468e2f1c16323c8828ce71fb221b42d0858b0b46174c3cc88411bf2065c85e826f0b2e2b62562c2a505d627fc25b84d109b611d40978edb038a302c32e8c610dda441443a883f0bbe3b0c59f412f825e2b1469b867720a72a2c8f08ace9bf715046fd503d9e6231826fdc2a505d50c9619282a513fe0bac7ef86a298c3195c6304d378cae307a192c3250d45274e7ec865d167e401c5e14325854a0bac26589ff207a0a9497f80c7064a1c2c09f83170dae1b2c36a93450cd904be605812f1d561c7c35786bb1a6e2c2a097cc0b1d5604ba192c22522ee181c33642eb8cba198417541f183e219ba152c3251bf60c6438482a513a5410e26f8f3501ee0e4a69ec9ff0c8b241c3554325864a1914690c53102351916192811b1bf6483469044038d22100c32243258e1a0c9469e8fe309a2134c2a94dcf911204fc78c8dce9a7b1c247f18dfb236a25bc82184dd099a34f432350439bf634867f187091a4249a44e9c9ff13a61a1c81ec9070d4934864b791b506b20b5c38484cb09b634f418b813f1a4134f669e8181055137ee38492f50d0e191c97f8e809a43132c4ff8fa3120e4de2444c4f30b8a4a6a1b6d0cd275104be1b68dfb025d21fe05b80bb0b9d0c963868533064a222443f84d31fc5222e07592c691130c94816901a864b3f8c192846f26ad21ee1a58888864b3f8c2999365064a1c2499b887b0a6212942d089ff24d2173c79a890709da165428c888b1a420d342bc913b072121ee2988533266e3f8c934887b20371c241544ff78d0e4bfa43dc6e90b2a21ec4f94fe38d0e1a8a7efc36306c23e8a7e4c6e909da1b627d1c4cb09b603327c7c5730e561b621b6c65d18790dae1b5836d01993e061438f9b05113d6626680cc864b19841924499a09a12643f14f0189ba1aaa77bc6ed0afe168c7be47af89da1eba761c8ad1785391616b8359213e46d270cc71f23d509d633b8274843b0d6410e4df386ca37ca3d7c6e90f5d358607f831299ff0d8c0664ce986924cca301c58b162513d627a8602980b163c8f54be18b1e16445e949c5859648c24dac99913890a7e9168ab683bb1bec01181dd1812) (q (ReplayFast.packedGroup 6 0x15da729c0891ca61aaa8c9c53d064214f429c811b04d638ca8c7c673157e19dc8f08a8a8ee3035c3b8518b8cf6249a8c4c8e90c46145c1e650d588c2065a74bc5f90ce23a5c5054bbb97762ccc86a8c30a13f1c14879430d92de46d48bb830c879b0f741e6909e8eaf0c643ab430da11e0c3227ac5130be1100627a80310dae1004297475f86321d7a17dc2fb1db54616373899e87f70d9438283faa2eb0d648da908f111945ce168832ca0e709145054937926e41cc387516fa4f610e28b5c0ef0519459e21a912ca2cb1a245055163a2f648b28afc34b22911ab60e786aca2af0754149428b8692095c14542f7a732012c17b515583ee4e2a8a5c4a71b2911ae2c8846a9d0f3a1c50c4a978ce619d454b51478b4626ca89ec351201e21ac3e7886d0fb22174463849f0dda1d74168935905da091410992f5130219dc60f513b8b2615d2899c687237531066208c3d1cce2b52895cf8d0199361e4f6872f20f6361a891c15b0a5d446e22180cc93bf01244ef42bd848a10d484a42af81720af41578697051211f4353510d83f2428a884cda30d120d9c1b491019f4643d287fcfdd044d39ce0bb8e72a1fb1c7438f8aa691bb112446e4c1d986e0ef460e4f55898e3d5287cc58b18b143de2c88c24824f42bc093502b8dbe40aa159c2b31e0d41865698093181d1d9e9a68002845708ac3b39060a1cf0e5c35149f78d9e019487386cd13ed43be2f990ee98470a4c33645278a4e308a875c031089a14aa318c5f50c613d3e7a78fba9b3b163c6ce509b8b1e426a874c58f0b0a2b2a873c6891b9a1a8c971802f072d019634480650e8543961d984aea1bf19cc39450dd8d0e17fc92950d98cee40a286bc24502de189a611cc230cee2b92868c71b0e3a315a60ac3151829284e36f8a12a193168433d8d6aa1831b4c45b44b5888612d2403c807210a19aa7a7c02b07e9348e6918cfc9a23134c7a78d111b29428640390a1216300bc8584073808a01ca183c605060e38e2858c6051f75303638d925e957f30343398675157d09861308bd90cee2ada857d0af216230ea606cacf0cee303285cc58f0b0a30ba85bc57d0e6142c61db83bb184142be1dc83bb181d42a62fa90a2a14f16142c58c12a1471b7c8b150a1880a277440380cb03e13eee95b866a805b00b42ca844d07e93c6e38e871f177d38e622386708b83112c2e04e05972a1c3a6ffc5a317a937f60e083789bdb02dc1bc4de194b229842d18a5a9ab7024c9604d239c0a05146f04ced9ab6348c206800319da06346f644f59e7e13d40184d5d900e2774896445988b2357471c4ced9bfa10346ff422d99d608b46764f0d805a0f9272dc6871e364bd2326c6870c9917f62fe86208c0318048c34411882234b2701cfbb22e20e326a7c5991ed1351e3518d470cd5104677184111dcd353602783e48d5b075435646019c5218026a3c4712601340e05c80c703ad0fb63708e5a84370fb410d485790ae340c20d84151a8d340e6a784171e092ac65588f0c91af235c6818e031a993fbe07880789e1b353c78684111e11340e68184091a8d3c0e0658fee90af3c346a684191e0518463708857106e0eec30886bd2309427e5fe8dfa8b0728ac2c18a2ea1371614618505d8b224172843c585167942062c78585165541fe2c78b32a0fb163c2c28c2ca0ef1bec58d50758ce64b62830c2b50e891ac640c86b09f9b07f48e14e659cca489c3534fc1a40a089a752c58b1d49273e2068d4e91db0c644e744038b26100a175c6e311d909ae175826a81c7038c7e0423d8d5e08f2085c4910215319e0f08c668a4b0364292402183720082673c4d31e9d192e1a4864a818302ec0604c038df6300a2fdc5fb19cd35a636e8fcc89df13bc6b4450d82be1432145c28b0cd907a62c881e88b0f161c3884d57869a4d4a11ec721047912be2cb84ae80130684004410b8342042a633c01b1aad0d161a28c6693fb1b8c8ee42498e3e0922060c0c113f9417e0d7892aa0bb161458f505b8b22308a0bdc17b24b2496a4efc28313bd41663e6922ca0af163c8ed503d8b1e164458e50238b222dc2806c2cb1a913f7e1e986229f6f17348274fad83023e3c2bb86d71db93e3e0c085789e330d2c34b4f07a5de1ab48644ec3a3d230342c18c2c8843163c210437386e64bba57cc6f115f13ab62c5859116dd392e2c7858b16f5100e0e78402936b0d1c4da417b8e0e05ea6d0c58b0b1e30ca6b1c2cb077a3ab26acc4d307ae41347a78fcb0c4535262c790209a83039c1444cd599aa4b1a69ec1771de534de15c905099ab03ac14443eda7720fb46ac84151ac52ac66a48d4d08263c1a445c88b0d5527be07591b093c313ac2ca85730af23f242e28ab093a749a41bc498f8dda1ce2481c11b00051dde2c7875a8d2f3b0c143469185964daa2f3c9911721141e1c6838f039a241a24cc6e70c36141a1fcc09b09090dd62c7858b1659001e4e9800684430dd434b89c6825f0f5c30e4007825e08844ff8007017f145c64240078eee04bc05f822109b2262489b800707f2408c4ff80cd039e43c49598fb5089e164c2014007a08a1c24460800702f5100e2db85f087470f5c8554221817e14c411043118cae2f6a110c0bf062246cc11089e1025e1b9c1a587f9131e3352110c12f074617dc7c7840304421aaa201c12f113a0e7c725869113fe) (ReplayFast.packedGroup 6 0x3a245bb435b86b62be4050865b0c9e081c97f89b30d0e2f6a1adc0a106b64bd49ab8687040e35c41a582c306e643d4128887b1f1a320c00e81cf072e3b6c2c990370b6e40148db435b83862be405081f3271602840f98b731ee625720e1c65d15f220148fd8af10de202840f9823d0e1e21b48f58a831fee2be440291fb014207cc11e8af10de21c3c43691eb15060d2c423886b1e5e21cc42587d9121e2c942fa861505860d6c594918113de3d4c1448b01048a09441688327069a070c835435b91c20b0c592890f15e21fec3ae867b16020d6c67448e185862c8458683bb0fca2c741c08b1e900b197466c8ae115f20284649886d2266309c586880511c22c7266ccae115f202840f990031649324e8078b2906e6081a570caf915e202840f98ae1157e2c92570c64f12ba17d45708a9d163a21b44398847109618541dd8b0d09b243d4620c67b0ff52be632e8af8984f2a741034af98b2219cc05081f322fd16e657c85b91d3d307e05081f312a5306e21a82450ce1306670f900e979b1bec5ef4bb785ce183c790436f86de427a5d8c5910ce6358a493c5f3124d2e5696c8ef922fd21661ac885886831ba438e871f167a0d045854b8d9cce286a570c6750ce62a0a35dc2cb0e363d72357cd6f0d5e1aec66c4ac98e0243a219fc8e9067d1fee32987fa805b13b401649f78c0a38e24c0c71f1e3d04462778110915716346c747558dbe1d52070c0e11e951ece1618f188f5745e456446ad8dc622aa2e4c1d10725028605083698d9e373434482c3057e0b1c3518c8306d21d1483586d10d8a1ecc2e48e8313ed1a564598e868b6707f49c543739c524bfc34a86ad1db626b426e9144864b0d7c9d583470e06172c23a83730e96241c19081d10721028619280a1000e0b0c6a989f125e6149e72088968427084c4c040a181422b8429383250586354c6e082450f560e042d98bb1183207f469e47ab8b661eaa570c0a10a4e0c9487882c31aa637041228bcd23c230f41c08c5102ee43b43ed886f0e2910860948f9d089d02860508527064a43c43868d5313e22b845ca8321171a4e9c2108381201e21b43e2900b149a2f0c8a38bbc971b093c5c64b95a30e07b47b380e711e92e361ac91b51db63d9c82f4ae18a4e2e349cf8b8d15c2403c43687c50ce6149c1928d790c023f3418c8b54971b2b84807886d0fb243c429383251aa6091430083190a6e47845db935916f92dc618c835903d9028629393a7014116ce339939e81430c942938d5313e214f405090f1153a10862108fa521162eda050c2c30e1a093c5b8832106b246d476d80a1035e0754495801921a63bf40c389290b661b242b94b71a30e07b40e7892b069a13347f0885c8a4f149c8788b4b165219cc32e86dd0b221c5443691a115c22c2a574c71f1d49087618c821c95c30c94424c2c31b81177e05c8ded0721149e293865d064a177c29347e59bce472c77b45df90921f948fd900f10da1e6483a8b2113e2023430083190bbe28aa424c7e523f6403c43687d90586354c6e0824520ea21223f2ca9d13e2023481e900f10da1e643769075163a1c4c0ca87e5163d212657893591601149e19290f11092149a4d9c2c32089212632b92ff0d0e2d1a293c3250a4e43c44248a9d167e0e0459b86010b460c644d98a32953b1ba46a74849a1e22c8c597858d201e21b43cc8849167e27c404686010632177c5194849965e1634807886d0f321bb44f8808d0e2606543f28b368e9319ec35e926e8bbf07240cb4527a1e22c8c19290f115ee3b04878913d058637045834325a1e2177c54e83250a4e4e7a192d0f1064a177c54e8527000e2ca477c8749168a16248bf4749a1e20c942ef8a9d000e3be411e8b291522149c36e85911092266c3a48b4f22662c6a54ec5df274e0c942ef8ae915c2001c8078a9d10d92b862988ae095d32a0c33980071e612b8619285df274e2014003900f10da1c6c8f58a83150a19cc9a745dfa1e2177c5728b4b03ee149c82d8c928bbf43c419285df15d2001c807886d0f8a1c6c36e8ae10a62463a574c00721e2403c43687c50dda1c6c210871115c319dc5918add83ee0b9a2efd05315c22b0c003854515ba16248078875107e21b43cc871b0dba463c29b8a21039243542ef4ae1a0a62b0c003900f10ea20fc55b853115ba4ab429b81c914410c961928abf8bfe396a54ec71b23f647aa545d059109d20169d0903c864b43c4386880515160c9413585450e3643c436e865d0cae306c5708c1f0cee21547c18b8c951743c45458527172a2ba2545cc4121e22afc807886d0f8a1c6c36e8c2715162a7433b8b70953b10e454e4a8b967e2a2c3c38b2295d3458c77c9003169e1c04574516396962e448b18ae4957f403c43687c5157e4b649cf91faa31f306c4204b71a45a2dc2811c09316513cc69cf92d90b222a0a620c5311009309e807886d0f8a4b64811843923f12e3632e865715c22d1c9168b8c900b43c48c988048f4f1e9c4424abf8cea2a5c3398c40900b302c4028325220a3aac43687c5157d20166058b950e1e21b43e28abf25b2201255fcabf231e309c33a8a9718833f345414c27a3c22c8a402c84718820d744028ef91336309a1aec93716950d6e1a6835d06b63cc47d191c8a33f32b465b822f18f146761a3890713320e328c9c70d21e2464a8ccc0870116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dae2a680aa87eb165c22483f496ab45446114b01898e3e1c2ea4af9a22e44b2578c4ed0dd247dc9174aed8bf2251a574c71b0e3a3142107c1e1041d2b8630e861f00a23242564d1a90c312a8614986a29533194c63249118dbe244254bcf85032d0c3618687091c8929f682a838c8c8f1c2497a8e810c8d27f638d871f155d27a60fe81f915010fee1a583fa842b162c4f441df842a077a4f4c58f159927160fe81f9150d119e1dd8466936b07e40fe8a1a811b26d480381f3051a0a1c0468245032e440c84949b58f861f2c7f8879d2126065c122808d051126ce05d8443229607c24d8c23509dd240656f81c914451ade328861088cf119c35b86b91202185a4d4cc29077a310a47bcc230526096488d866a91d7164485348b78b1e28b2402c1ff0c7d1ece07b8f588f572614831874581e21222358ce631c9d1a6e1499100890f461c0e887b2888f4dd4338869b25a10f262ce89f70792111c13e84868c5b1a248c090f30e8607045624605957e09aa1fbc0f3196906662248198878b111c1e2860507ed182e27989b28b7f173c7fd93908b7b00bc78545b9840e028226ac6752219131e0bb89e8890b0d2c1a0440390ba432446343f982ee3a4a1b8cdb50c5a3722198c6df0cea07fc79d42c189a61a1c87a427f8bea27f20bfc9b109a6166c22483411efe1214025809b050a09fc35386270a5605fc14941c38b4235aa042c65d05821ba40428f7b03850b060428331038615b40e18e2905860dc412b8f5313ee0b0404e89b50d16132487a4371838609c41a58e290682182c61589a90de230ac305870f10da24dc3ec87c525422eec0f98f568683165c2248f930d921b1c2b990e1116e06ec3468293158a0fe2198c0850696070c3058e29058615b483f8e9f15fa2ccc387886d10320cc458582570c963d4c4fb82c1167a02743fd89b516361a2c26586a686631f6436f91a105a21ac459e8f930d921b1c94a80fb02de091419642718ada38a41a5859b09a61cc487a86cb0d8e0d6c34688e11db637f43f140b5a42223da042c33106820dc40e1920d010a100c05a87ab0d121b343758e7b0cd619b42218245135a41ac2d08271100a1a8c25b8f7d1c762aa2138c27105723732201c60b0b7a49e49c543718a620cc21a0c1c306620dc41a087030f550d063058b451d3e2a441a0858b0cea1c421b8c1c3241a021430585b907062a4433a8341241a1c4484388eb095e1a1c1d9921f169d07561a3859b0e621b14365835f1d063c741b892370e8a06ec7268667098e07547aa84811b3e0e42198c60b09aa0cc4201860b19ae1c042df440386ea335c38a886d172a2a4439091ea8663135420181c31362182c1c183312136271449b8ad4938b070c4d883830c16190443689a90de21c3a4d4c9371701100e26a81c31362182c2dc838306622cf45998e1f0e1d0cc61a38f370d9226c426988eb08063554198835b18c1135626a80850c16070c380890f0b7f478456a45bd8e022a8226ac60b09aa02140e183750b7a1bc42df890f8d1239ec23a45bf961626a454845bd94fa2bb457a867515d113560e191390b7d0e0e26985bd2302073c1c184d48b7f243c2df87011c7e422c54c45bf8b7239bc3888675150a1c4c54345bd8fc6134c2cd8689230216fc2de8e7b057e033247bc6df108245f473781ff21f923ae26984031362166c73d86a71b2a110448344cf9bce462c267464b889204a432586d30661238612b891d1f3a0b044cc48058b0a162c56b460b957e23ac0e1900f10da1c6c36f880506963ccc470860b18562102305c1c3100a0d2c4708f3311d6403c43687c50e4e182c7e682c3201e21ac79788f7126e1f945bd48f7a3c22de2305c1c30696238479982c3201e21ac7978873109623dc4e287e5165a403c43688190ff60b0c4358f2f10e6212c3f28d0b16262d0430584d11fc249ba4e2c609167217d43ae926f160619ec12b8f711f0123de57a87e515e523867c986c90d8e26ca402c8eb201e21b438d81c30dbe20144209367201e21b4423921106ea13b44d9920d21de12ba402d00f10da1f1433a88e11f9a2012470c675201e21cc425886d1032070c53e8a8d11c217d4937920d0cf62a1447b85d5150d23de8608597201e21b43ec9295136605bc363885f12ca29fa475c1c32366070c2cd900f10da1c6c36f860911ee21042698a97226617fc34392f526ae271497c8e7b1bde22dc353844304ba25ac00d802b039e027c0c584891a221e0437490b311d52a5e0e1871b201e21b436f88f71082211c3048585152e4d9c1554a9788923a824f7c4ed136527162cd834712ca3ccc364890f136722dc892867b2549243e564908091ef070c4d884d311ee1a1c9ab86a70886241c0e785bb0fc523de0e186750e1a2014470920d11ed2386807886d0fb2211c470938b151a1d7453f48e18c1223849ad48f79362166c1a389650d9623dc0e987e31d42413476e84ab120d23de190811b19192386304935910be09140b781770c4e07f41554805a74e29f20e1c60903851fee1dd8d0a86b7073c8ab40379c5243d40f691870d16075401b41c38cba070c1ad86f1138a02821adc35b03862be40508b6f1d5a1fec97a93570d0e081c6b890f523c221ec5b5801d23ee0e5a3fdc1f316e61bbc8f0917f1e8225745b58a9705920b34435838116aa3cbc5b688f7123a) (ReplayFast.packedGroup 6 0xe3e2c2824886bb02a45e78a0f0dce17e45a6835d254e0e3c31180af03e625c462989f702ee1eb21c7ca0f07660f5c1e58c3f09161ee4629435d81520c1c5738bcf169a07dc1ae872f071e0914779816f02ee314c224906c871f2b9c5a692bd0f86208c0fb85f9141e425407d843518a616140bb8d710ac230fc270838e86bb02a45e78ae7169a4af43e1882303ee0c1c2fc86e7141e0d541ae8245212a03ec21a8c5302ee35c42b08c3f09c216741c7c5dd227e438c644435d81522f3c0fb86e71de605dc7c98c5286ab162c2c28c5d206e314a198c191032a07140498edb15cd034e01e80d285471bdc3798b9684b30724478421d873e42aa054d1b502de25bc12c825b05ae4bc49c28359068e0eac1868207015210d4333838f06aa0cf41638907196a060410e8331000e028479987e318560a8c7ec835d201e21b4437879923ea27146e042a38236081c70b82a31c190cc61c7896f04b246d41a383590152199c19e82c7196a087416b83ab06aa19a49c2830d040e096c1228995187a0cc4151894d0236385a198c2b9194a3afc65387310afa15ac847838b09263cdc238833089274b447a49140867b1a9c4d1839085470c8c17482a306790d5697883471dba3874483912a85470a8c24f89bb0e6a1a0a19ec2a306460ba465587310ad6423c72a81a906aa1f9c3f4833d093a124c7668ed108e23d2219ec2a305ae1a04312833d11190e3e05491b5019212a4255844b0dd50cc67478ec91d8e174c5a18adf06623162054c34712de096c16b9357067a4e141868207236a0d644ca832305d20e3c36386cd0cca02a439883170632423c2aa935d1f26159c08d80a1187a383470b8e13137620cc441438f868e25bc16b9385061a081c12c92f1236a0d644ca866b0d160e3c0c0935d120e03341c88e1f01ea24ac08d8503014230f46438946871f0d1c4b7825b05ae4d5c19e9174861b4e14959896f0cce4e141d78347229246d42b588f705ae4bc41ac838f03760c3247bc0bb1cf6113a186c347229246d42b59385075e25bc333830d0bf20b5c9788359071e0324227913708e21a9c4b7866707161f8c6a3438f8bf223dc140430d868e45242fc82d725e246d41ac9069071e0b1c0d78293233a19ac225830c9bab07242d18dd4987b364c9a581fd151d0d7677c835d1879387e0e8821c9bd349fc53d4d93a6962b8a43fc5031eaa21fa6a2c1c112bd0bde7cb900a851717e412b8623051603ec17b47d38dea0bb43e9873a976f20643e2934f0b1e2eda2b4c56903d931860e4931e98230d4444c43ad875a282a470c34704ae0b0c6a98f531f02398c2de804903ce0b747bb852b1f3a23846c94c07800e48a25d2c6df0dc62c52541cb1b200e2e924dec70f201e1bbc60349158da21b5c46b82f50a5d1bae8478f2d228115a619081d11db50a06045891521960a0422780bb01922a82140c9150d56432c04586e70ad215c43758281113a17dc0288c7b1f7e1a1c94642818dd615a42b589150dce45c4140914512ca42cc85e87790d464334331846918c2419c4de49718406080401842818ad215ac37389650dd607cc2b4856b0572245437389710d460a04331861d223a42147a690b3217a4334287816d114e2ac40118a55143e28a4371827492e315a42b591488dd7245430f86630d4515a62fc861f0bf215a43978e1f1f6115a68658915011618740288e39095a387c9ae8fe308d2241c8c285691c9a45c4833853f0642351476f82371dfd15a60458e39095a241c9ae84690dce1cc448a90cb0ad242dc70f861d00a20ecc6d1914512e208147ad853f0dd5277e75c8ad501263042375c6eb0ef2454c4ef81f31c9a0c847228a831c5e446475c8de91aae388a717ce2f16120d4457d4e2fa20a3aac43686771032141458e4a838642000c717873f1d5644642308a828e7f1cfc54f4e459c8a4b0c88c8a909c9b07349514e458006408c88c92c29c77267c0a04e39922a1a8a70fc5c50956022c48343f78b2615bc1fb85f0922b17e4855891509b214c46a84915a15610ac48a42e183ca0b826f6d1530d49245685590f100a20e8425089cd0bf2022c6a08915230a39b248ad0f1094242ac4e685f9122a1b9c028808b0742267a48ac6e70bf242ac87884a1139a3544276891513e62bc437e84df01ee03c429b8dec9bfb29ec1a88a509bdb0c842f44af18db23d6c0868c7c922b42ac87884a1139a022c2fc8ded122a37f479a8d510a363b6c57849158dfe24526fecded0bf2022c37f8fa29bdb128485585c51399309e76d834b184d2b3e56781f7165d3726003917e9b8331149118a6e9b6b314c10b8b868997132c55046cf9b6a1b3a4eec9dd21761a8a6dac66721cd158e0f1825d22a6158a6cfd1310daa04a26c7c2cd02ee35c47308435065a091484a4d7182ee401c787889a910f1b8c8e0448d90da21ac4128f2f099d035606a8eb088a712342298886898310242604d6f88e21cc26b1d2f3112d358600c8f0c9aab41ec8b580789a8302e48524235846a045c4be8d609a7b0f5c3114d11a2f60b9a66ccee309363ba2649c00710b9318675d861c867b45dc966833c94fb29f41c744f18da63bbc2784c279a821a5a1e7c59722210b1616283ce977711249594b9585b63c5a5c0c6e721792dde22f819696e7163c2a28c3a8fe7288c532811b014a1fca5b7d0e32031)) (q (ReplayFast.packedGroup 6 0x108e0748422815b3ba400081e31dca02b469680ef0847108c76c40ad83c63b942118ed901e602b2211c29705221a0477640ad83c63b9405680f71dce124420d80cf08461d843b4882d102a378a211c0670836108a0f1c0f71dce124420d863d1022203c3b288010eda078c76c80e901e603bc6d78d2d0847139406841e381ee3b9c6588295052e0a4476f8eed1dae1bac6d7845500763aa40f1843b1dc201446b28d2d0846386a21dc43b0aaa15640108e76884702ec059839f084600c42028f650c6e4a62375c2b901ca17a231ec41b01ee3b9c06784bf08aa36bc0748ecf1db1000607b8ee71dd2124402c8daf01ca039c2618d2d1d2a03dc773841b019e139402b8811101a1d94004800100dd130e20d80f71dce033c262405981ee3b9c77484910836033c03e85211cae01640d584c2867334b401a80571db201f407b8ee70922106c06780b908aa1dc425f825f04c6203469d8ed71e7a016c8a88e7706723b7a261c7eb016220342aa84bf08a211543d6441b880e03dc77380bb016632c43758eeb083610546968ee101de03940768045073e146476c8daf1d2a101429085151dd2174c0d08e5700b2130c14a829705223b7c7768ed70c6e18f419a8c7b0e75130e07b8ee7092201f406784c30162114422a85550f5b3d24772473b852a3b7c34c8fc28dd703dc7738ee3081e3baa370ced91aca34b235dcee10d3f1064775468384c61a063338ed68cd3357c3338ee48abb14743b544e58a421daa24bc18d1ced025604a826322b63b5a07bc0f11a5a03dc249cd651db10f2e3b590491c350dd67ee9258865332543984215958a140a055c57d042a0f2c6d0808501563bec1948375042a0f2c6d08e4b1f9a1f2441b8e67157e415a245d35921ae217a1e5cc0b0dce30ac2be896522922374878433183e643c210ac3311b4215f410a8efb01564e841ba43318afa452410ac3cb06960d1c1ba93a3059a085482b92330f9a21dc6f2833087970d2c1a3837507964d946ce43cba74608544ca80ab000e07dc9494331932a02aa194c34b04290af6373862306960b0c15e42c58886419489642bd8e6211fc146415da0161f0c4118ff111360af4876410589da0fd2069c0d3179e05740828a0f02cf0b0c1a5914525fe129c4cc80eb1e850576082833103da0c840828edb03da05740b3810505860cc49b7899c8427060c87541d583920b12069cb4d06622e4c1948c6506a21bd408281d50dce0b441a5825f01a6314c81b8c5d08721f0c79787cf1fe21cec39c82ed26b2169410940d386622e4c08281d506523194373885b01a631746a78c3e865304141a5833117262d341948c3f1e664d746298177069e0d563ed8f8308710d3e16190ed091623f2194cb4d01a635fc62940d386622e4c08281d508721f2c3ce87c31fe2208c373834b06aa0b4412f8a0902ee139427187b90652226c2ae88fd032a068424b834f01a50dce7d1914483ab0f2c6298c5f0dbe0cc45c982d10e3e05dc0ea8c3f09c60dcc63286f506a2217c3ed87df0fc2214c41488950be6226c21a89770cd50dce24983730209124e0ea8c3f0796314c0bb83311726317442d8c65169a39846ef88fc83ab0f2c629810518be0d2c7998c250ce607545a643cb820a0f2c1c08c3e87972d340828c5f141e121461286730b1a0f2a0eac6df06622e4c0ea902889170d341228c2683ab3e0c7e64105820a122c612920d179e0cc45c9868118be2b9c0ea8c5d092619a2340c10509160e8c6124669941e1b7c33a8669121e3192334c58b10b621f47a38c528917122c5a644a98b1610e40e48a968917122c249c71b0e3e319466b8bce89171b8c573867703aa31742c587c715ce0cc49168b92820b2d342458c5f0dce0cc45c98c3f03aa31742c58ae70bf2124c61283a50cee024c0018f9f0206041488986bb18c9124e0ea8c5d0b160cc45c98a0f121e319437a833f18a6124c2d18fcf112210d457c433f8bf2165c22484f3067e3d3a245c33117260b2c61f86e103aa31742c58ae70cea258425482e3184a1f34394871b0e3a319434f8c5283ab14c40ea8bcf0e3e122c62f896115ce19d41988b93169a0b2c3718681187d07562458c5f12c22b9c33a833117262d3416586e3141e0d1c3348c2503aa3ccc6328c3f0e361a062c790b48cd30d1c2458c5f12c22b9c33a833117262d341659135095316442288c3f1c8e127e17191a90f96185c24ec81f2251124e27182cb1f06206c62382e3206233da245c48b18a62d341988b9308721f2c40f84931ab2175461f449386622e4c5a684391f06122c62986e315ce4364612448b969a2b9c1988b9325ee44e40b78c2521ee4872243c6770dc621521aec5a31ec6462c606433181522f3c5a686e306ba30941988ae70cee43dc38f87c706622b9c0548bcf257a2d32198c0a9179e2d34166835d06620c6424381ed048a0d3419387db1f06402a198c0a9179e2d34166835d21ee309453c900b0f861f2c7f8879d107e0ca40b7817718a60e0461f92f718ba07249768b7703d50ca6194833088e30714162435d81522f3c5a6835d069611c46298f331b7630fa238c35d141e12121e5c1fd04910d760548bcf169a0d7462f8ae712c219d41e582451de605bc0bb85ad18a50f2e0548bcf0796314c180862701f611240b790cd0daa1b343378861069a36221e5c0a9179e) (q (ReplayFast.packedGroup 6 0xd423b8f68806b011c1bd90710901009600880091d2a32c470d837b1f8a11fc7b4401180223b8470d850f1a3500460a180010022101c20b80791a59004600880091d2a0e246588e1b0a1a1cc2008c6e11b5e00d40218ea91dd61834012801108523b8a012c1430049004622f803d07320f0c00887ec806b050c01a40418f120522004c143000200246968fb91c3500d60008fd2804b000403c4009838a019c3b5852100ce071470d876b01fe050c0048e77022e011c005c18d1b5d002603381c50aba33640048ee90342386c3b580ff01b2015c0a18001010e06dc96e8793001636bc03e81c9211e06148ad855506d63b5c05885ab053a20c4776881320f212b477384111dca115425f400b810e0484012836b13560d5a004c067038a1dac0048daf00160b5c0c690cd1ced002e0048daf00ce07143b5814325ba125a004c067038a386c023876b01fe050c08b4001816602dc00086d1008200246d780e50016050c1e58e1b008e08d2005c0091b5e039469680e91db2002c77480411d2a03dc773841b008a3b5c01a827d1a75011602b80810522038201ac0091b5e0394696805701d23b640058ee900823a540d080f71dce174c24880010daa1b4436b80cf017232c40f7825d1a1a0cd473b8edf00fe1e82004ce1b00823a5401a80b7031a0022020c0ed01e617a201ac0351cee01046d7818d1d2a386c07680f3008a013469d4045800200d470d8103001627cc08f40418016000401a89f31c36040c699403581ee3b9c0058ee90922000405b810d066e061476f833b05ae06b476b80351b5e039407480e71a5a3b6474a8d770ba61e9402a8143079500d600083371dbe043405b818506760a6c76b800b1dd206b407b8ee70922033c01a8ed901e603bc74a8d2d0ba6015c02c910f012a3b8a01ac001021a02dc0c2833b1dae0cdc76f829b00163ba40d680f71dce033c15c8263006a34b40768e950ba601140e58e1b02860104846403581ee3b9c0058ee90922000436a86d10dae033c658806700ae00d46ec814d1a763b9422f8af11dc101160058ee901ee3b9c20d87a6801703dc773800b1dc202b40228d2d265a1d847e88d7300b502b6056804580b6002c77080e5008a36ba056c51d00163b8407b8ee70a323b8c05d80b701721dac4958daf08be042a005c0f71dce002c247805b8a323b8a005c00101ee3b9c02d85190a3a3b8c72b80d5001634b46c88f610159002e06a8ee30002106c07b80cf017203bc0768ed91d2a067400582911dae07bc19a914504b903560a180011c36040c7de40ada08e0cdc73b405b9dbe02cc05d80b9015a3a544b38ed9052a016c6d780ed1a5a015c03e80010836033c28c851d1dc6395c0d4877d0ffa34ec70d8d5f03ca040c63e8ee4815b07140568d2d01de0e4a056c0f700763b9a02dc0f7015a3b9a01dc51900b63b8a004c0251ced000600080091dc603546d780e300763b84022c0f701de1aa402e80f71dce123c22f81111dbe106c06780451ca2174408384be822303b474a80ef1db201f420d80f71dce033c14a819f0ee5011607b8ee708be106c2aa80451cee15bc24a8ee4808b03b40c68e948077038c06a8daf01ee3b9c022842f0076114422a8ee507420f842878e1a8077038c0778ed901aa36bc07b8ee700123b8c247841b019e04447548d19007504460718001083602ec05b80b3196210bc022851b0a3a144c95d8ff30626340436c861b0df6425c1f187810a62044429a85cf03060772085c0f71dce033c260810790223fa46b940e3816602ec00080b900123b8c0718e9512ce1b82071cd2d01ee016c77340d581ee3b9c00080ad80123b8c0728d2d01ce3a5402dc51d0a4a395a008cfd11ae5002628c800181ee3b9c77480010ba63a5407680f30dc1000607b8ee71dd2106c0008ee3001236bc0568e9501da03cc6968ed9006a0044772833905761dc2008c0ed1a5a03cc76c805b01ee3b9c248841b019e004425f880f0eda1a0c432401181e63b640768d2d00fa017407b8ee70922106c06780bb016e02cc658845108be199c3318ee11dae0e844e6829100221ed47f687b70eca1dd43bd80d11a76069c72b814300a239dc0838e3a8023098c148805d0496076c0ec80111d5231f46a580d5034e06ac73b81071cad02b603e805d01ee3b9c20d80e100b603dc7738491083602b469680ef1db20a4476b84c310223fa433440ad834203dc77384910836033c05d8095102220bc25f845108aa117c7728ee11a4a273204ac067038a106c07b8ee71fd21d9406881430ed6386c07f8d731f7a3b8202dceed00b63b640798e9500ba106c07b8ee7012a2214408880d015a20b433f810a815b106c7f48ea2812b3a5403e80f71dce106c070405b80fa017407b8ee70922106c06780bb016e32c415c829701c60384408880f101a3a543b2876d0fd6016c79e80ed1a7606ac76f8e771a5a0ce472b803501a23b9408380950286114422f81411dc20c2c75e8f5b18f900260008ee31dd2002477280e51a5a03dc7738ee903c602b477041e388a6203c400839a815b3b941ce80e71d2a06840748ed900ba03dc77384910836033c0568ed71a963ac2056c04b01d2039469d827d25660822004c0f71dce124420d80cf098a039c74a805d01ee3b9c248841b102220347f484231cba0022000cee90002078c77280ad1b5e) (ReplayFast.packedGroup 6 0x166c494414d946e0214003900f10da211c50d814d1cce28d20a6ca1b0c120214003900f10da02a45138e190bfe1c240a68a2b0b06163451687af0141053645b89ef0b0a28ba095c53f146d04a6054808482430eac042411f944a189451b8085146643c472f80d48223162c2c28a31227228ba085cf45229a188a083c2f5064103a696f861e81c70edc1f8409f81c6413404f80e30b362e0204fc1070bf2038c373859b0e62042c1428fcb01d218841ed809e8217038c3f184d30bf24be42cd88e9058a042c2dd80cc82170b1c083d04d01c5040e2c881018cee215207fd33f14c903f60bb815c81c717e407180fd0bf203fc97380e311d204042c992f7030217043d983f6820323a408180bb0192133455040ff81c617e481780ff1e020404081d0cb089d04062fc88e90dce40dc97b81810666308a07fc0e30bf203f609492b281c717e430e85f90c3e14e42fc80fd0b6214c427980e281fb17e437f86e71d2e454c7ba93b681f337b450540f7a5ca23ca04ccef915ca07dc5a54015802a0262079cc3d194100464da801081db266478a40998b2e11248c8862706020c14338866f04260604369868d05262b142b9809910fd022e39686cb0685005622480148033163c49b40158b2e0054398833320d900562cb86c91f1e15cc00c80150a05006636485970ae63e3c00c80158992135c4b580150d49006600c8597207e365200cc597069203cc00c8fad2292344c161808b051a0a1c04d824f002a2b14353408b8032165c1a487312292344c7d680f30116093c13e821481170b0c36583491a260a247ea809b12121a9c2648998803303cc1a485970ade110400c873106921b2c1618edd14320d0c4af809b09ae03b200cc0f3088a11042b7808b069200ac00c82df068a3b741a1895f1272026c14685972292398a079c5972332192a076c34905120a34244825318f9039e2ff874c81cb3d9c3c140e38b2615cc892846881c3105467940d586420252068c5f9025208041018f6b089a00c2067c3b3215502ce271848c8163011c885406f80de1aac26b88a508e9025610b800080df229466940598a6a28b202ac5a92139002e216800a809f166c77d403580b200d45668b7b069601bc61a92d7009e30cc3298b2d03fa0b0c02a936f1d5d013e01a8acd16f601bc96b8c35009e0d2c04a8a690a7e2f8c32c806d240a089c69a80ad80ee355204acb7b00de4b5c01a8acd009e0c7c7e0800080df00d47fb8acc80ab30d4027805507220e54596834d06362dec37b92d700b70b2c1768cfb0fa1015602a8059932a013a02acc3516f6397c96b805514d2453c02c8be30cb201b469a40598a7e013a02acb7b25ae397c027831f0001013e02a804f1865015661b8035159a015432b8ff71869015661b90f103e600f45bd938b1659013e61b803d0109011676d81ed0642074423a403d986e00f45da91b502de0b5c4b78359006a2b3476d81c5008a30e49b2870522ee1a52022c0070156480c807403d986e001c1d58c39201e21b459687c5201500e60d99362806b02ac01a8c330cea07e401c8c371b92021201ccb2d006a30cc33a803918721c6c0558995003e2dea01acb2d006a14fc022803504be2f8c32c803d1869011601a825f007a00d44ca8b7b245a1f243d881f725ae4dbc29f824300022f8c036831f14d100f64ca86e70bee2304440831d0a3d00d601c8c39186e00d4003900f10da1f1459692bd01522ed201ac25f006a227446080510077409497a4035986e2dec61a80351bc900e666b83ab0d122ed45bd82d1007217e459692bd0f863fc411d403987562dec12f89bf141a30d45968a8b23e500d643687c502f9007e3718156802328840fb8a32801f166c050400d8dde0a8a000c0011c35002e3558f4d0c3d0006000853d1a41002625980cc800300042a0800d02350006000800d1f8d00060058ee1001a00242a98f5102c6054474a8d2d1cae036401c800f00de00043b0877f1afa04ac17480f901fa32cc0428e4f17d23aa43078776801f00342a981631a5a002c35d400180720364004800100de1d843b187691fa21dfc3f788150256003c1e1845100223b9c84892b11dc6336484e401180762214774400b8016003469c400b81fe395c0808e77001a3de46b080111dc6007c2a98f5102c63a5469685251dce11ec005401f800232c42a186fd264a4a6430d8bec8023013c0068cb11ffe34e408180110bee3cfa008c39f1ab9003629980111dce003429a85370069003629b80111dce143c770800d09fa00240008a5b264a34b401c932d0ec21d8c3bf87ef003e0f04771800f0df6146453085211dd2169c7fa8e56801b000420484171dc6003469640358a1e3b84004845b08be11746d78a071a5a105c5148ed514bd004600480010022143c01a85332122137c9588ee91a560bfc12385370b96378201ac0110002128429984de804b4d5c20f401188a213f4004800119620bfc2878d2d1dc200e429b8011004a3b8c123801f0fe21da4068806f1b5e036c8618ed8804b142421284a303ae340c0d9920d03da26c47b290bb268a4bd2008cee105fe34b474a869f01b200e4004806f0ec21d8c3bf87ef003e0f04771800f0a4204ac72b400980123a5465880111a5a386c28690bd092500460088ee702864312008c011096e002474a81431962009470d837b1f8a)))) (q (q (ReplayFast.packedGroup 6 0x43cc7db82af127218b205ac1ab21e202d45a185f90dfe069c4ca8dd715ea06145898b41042e000418f80eb00dd06ae0d580b5168606ce29a80aa8357069c5a0818516262cfc32885f5151219d405a8b431f162d1438d8fd92145069e05a8b43034e06a618d8abe834f02d40478b428343150c5184185816a14fc5a140eb880e19640368dcf1a6902d60c281a1167e02143828a890cea02d45a0864f0dde2484344836f0442271c0f88743008a0ddc255871f0e2234bc06691fb24220ecc07541a1830a06768b28cd721e2368c1b39150830b2d1438d80b516821bbc5448185167e193c33a8d2f0e220ecc05591fb242200542574185830a42aa05ac19d167e021405a819d9242283444e818587662a245a2871b0dba17e40c28b2121e207cc0be418587662d1437683d7067e445497d417d837e306c0f4405587561c345a0817d0bea0614022871f0dde001c36e89211236247c5a2924510da21cc40c884b033a19d4544834b090a3ccc59a803509c61fec1da83bf10c62c4c16982d509a21d3c87a87f50cf6389c02a862e833b1c340be83b3030a011436e8f2323422cd425780aa830b2c843398b43000e0eac7608b4483032d0c05ac00726ca2d14807886d167e04a40c093571fee081c05084490169060633a8ff7151105f65a1800712421bbc0be86750ce61c3c5448b2110da0d2c24288191e664bea0becd2f168503ae7bf80eb118905ee2fc92cb075e113c06580bb01922d520bcd3a50d390346068828a82af392420b8e3c80f3281c03c93130e8901160ab804503022f1c0c28bc302f24cc401a4179808a06045e38185178622742fb8157218e05f427e817b18ce05e20c2c17d16ae2c1432e85b2830314fc0ab404582fa2c140ab8bc50a7e01120bec15702fa14fc5e3417d82fa43740ab417d800e2f14377870f10da211c0be8035160a055c0c081f3030a109c0fe8bc2830b2eac87881848303001c387886d0f8a0b9c582417d960a055c2a58bc702fa2f0c0d0800712e625748078bc5141a2f220bec1570a962f1c0038b0526623f7c5e281f30301055e0ce8bc702ae2e7c0be8bc50caa02ac0d3803482fb055c0d4803502fa22741d983f1160906760ab817d03562f140ce88c083572e7c32c85430352292c0be8157173e01b46e7819d1a4d06a60f990f102f9069e49b8b0482af05f41988b050a6a2f1c5cf866102ae2f140c0c6ef1a21055e29a8bc7173e198438a886d0f8a2c140be85f721e207cc0ab870905c60b247e487d70551055e29a8bc7173e19840be8b570de21c3c43687c502ad05f65e1817d178e2e7c32d871510da2f0c0c08b04834321b40c0c1fd1cb105f60c08bc3132a05f20cfc3b90ce6197c0fe88cb1f9906065cf8bc317560ee43398b050cbe07f430c815d9422213a022cbc70cae2d5c0229155155101165e38b57042e1bc432b91a5248e0d344b9804502b905f65ab8b05157e2f140c0817d058640ea0cec0ab006a07cc29f8543173e01dc5828eb907662274525806d178a196408d8cfc831b0d2c1618cd5228906161478bc283032d5c37b8217252e07f41fe8bc7030a1f440c082ec830b1f147e64181973e19645ab8217069a2c1494b81fd02fa07b418f8a4b00da404c121417d960a2aa44518fcc82bb2f1c0428bc31792403c43687c516ae055e582814d8662470a095c3711ba1048666e840d19b5047e90a8f5c822307f453b406f80b201bc058c36900b328e4058811100b228cc51690ab013e28c40d190ab07664acc5dd843524c628ba02cc059024214ec51b4111816228e4088812b0dca43c4855853f00521bf42fc82ad07c2354404890bf073e42546d3902504ae0bd41704111816228b4515858d147228dc08f8a29076e3cac43688190a0902c651c80b11456047c08840b1947214d451b811f016104460888a31013e28cc090814c822328e4088814d8a6a28da088ca2908a2053451986dd0e1a1bb487881f3224211440a68a330e3614a408885a3143628bc0df815720e502c60908a330bf228a404f8a310dda1b9c1eb859d136244fc7ca80b1113a4c3c3d5886b145e3cbc77b8de7096e19ec46b90b30d4d044629485a30221055e33d8a37024228cc04f8a310e361b742798687146a19547d5885d1c4e21b443a834d0b4220fc8928a2b0f0e4ab441a8a1a82230e045174059824228dc37e86e5023e016451a8fe30d0e17fc38c84d70d4a351c85940599462047c514871b00b215f42cb859d145e28b42d183bb0a0a493c931881d02de05dc21a8837144e367c5c640598ca2048451b86e50e620d2c50d86750222184402c411f8a7e28dc0908a33023e447c516411f8a7e28dc0908a33220a027c51886e7114a17e485590dd016603a41e38a35145e267c08f414d8c1204ae5198121146e01645158a330e3619cc09588ab145104ae09581218e1a055c0a681211471055e04283ab1472055c0ae8a2e82af021409483ab1472289c38f8157010a001c30483ab1472403c43a883f10da206445290f502fa0d341b18361118e3e8c2d18a2914621fec54e8a2c82fb43d425b8f7105860d2c4528edb038a03d42ed8f81146209440e78f5882bb0d2c0428007114a0e041a08a2d1456163483a4157810a001c807886b1e5e21b4452867b10ba0d3476d835b146224446f38a2b090a28ba058c8c509da40b4058929482a3) (ReplayFast.packedGroup 6 0x103410e429b9076211c527867b01f2293473390f514390a5e522867b05160a4402285d7096e3c42145c291008a0a3c52985a10b4635ac524421d81d614d45238285116220648978d0b0cea29242428a1c841b293c14880450b12083433d8297009e12ec07c8a4d0eb23a3421a884d0516087214bc53f01d50836148804501d60a5c25d820c852f0a44022828f14a6293c37980eb0a7e013c14b85a10e6e233c294429781d614d414880450a7e013c2c48451149e087421a8759149a17e4234421d81d614d45238291008a0a3c529853f009e27e452484f30b12293c38d836d0a5e1fdc526821d1ab90a4629d80ea851f3e2c075428b907e1684294428581d60a2c2a5804f050a19645274285850a03dc526428b80de03ac1428a4d148e18e432c8a4f113a23041d98d82850b03ac32f863881d729441428a4d01d603e43438657149d03ae148804f051e21d441f886d051629141428a4d01d6294c38d8a510dba027c02285290f0e168c50e8a49070201bc00c8a4685230a3c439884b10da20641428a4d14a20a2c52286e701d6294c458809f008a16242fc911f21ba42ac0748a47149e0ecc1e380b309fe292435e899f147603e433d926e851f03ac529900f14a10a2e1428a4d14a217e414583d10cc2013a145c285149a17e41458a4701d6294c528900f051e0114059860b14910a3e142809f14990a2e14283a314990a160758a5314a20a2c807886d0e3601bc9148a1d06962edc52386e92112307c52240eb94a201bc1428a4d03fa0a2c3808a1d06961c0c4588953148a03ac3ea87308517193c32d8a4f21ba013a142ca5100de0a141d191e1148d0a161d586e70e0642ac94e8d7f0d9e4592131c3b7009d09767c1814c84a717d47e681fd0ca63422106c53f009d06fe0fe82e7043e12743e5404f841a01bc0df8a5f009e028c1d58007015229845218331252508360df8321147a297c02780a30bf243c437f8abf1cda083452e41bf809e028c2fc86e70046094c37f90ab132a01bc51e8abf045229740df8217143e4acc000801f0cee2954237847321661aaa027c25d0dca013c50f867500de1bec53086df004626540148a3d238a1f0c3e68ff10e5215f44b28a4310be171c2c2816f1bd6295a12ec04f143e01bc37d8a6114be1974914404f80de1bec530804f14be04a46bc8a42809f0d2c03786090df6298445a8efb0afa238452181fd049219cc52a9371009e08d452b8a5b160229620dfc09f132a06fa129c09f0b16296a127c6730b121ad2125d0b3156106a60488d3d1bea06a48719032848f39fc21c40d191d20342076d2f101d908ee8bc890e846b38a42424227a706308a10ac67708d5084e00a88d084131c1c2004201a246154a0f8c2b7055d043e735810e83d316041f641db8b1e45ba0ecc58b2445072e87881f31a85068660491e117d5044e5b480a30226068451e809f16c21b8c011858b03920b9c3e587cd0f3a20fc3949223032e05bc3a382590bb22d7c23085a122c22d6a0d0c09f03e607dc54a82bd0355044e0518b69013e150c5b386ed1b7e47845ae8abf1276044c5ad8b67013e008c5b281a10cae2a5433b87108147076455b8b15039626545b1922d03d2076c3c880230f963e0c40f885501462e840ed8be503b2098400a85d517dd072e6018c010dda34a458a81cb16c6076414f41ef800e403a0f4c1db0b1e2f920edc0a317420d1c89a81d9156e2c540518ba1241a09845ec8ba500462fdc2c487290f9a072c73c41d9932e028c5d0816785860d2412b816705ba3e020b3c1671239072e05180a91741061e731818681472c540ec82cd1806072c80387c30f9e028c4ca8b630dea0d44176821103b60c7c03b820710f2078e161899c83b707640e590070f86300c4ca8b630f9e0d44047889917fd028e0ec81cb200e1f0c3e781db063614d470580a30235076e6018b6318222afc5ff41cb8396300c4ca8b6306a207cc6a9824506aa424a0ecc323180630040ee80071f49072e6778ab681f303e487841bf835206aa0dbd145035206ac21590aa83574bfc8a284a71c5235049348f351db61a240b383788353068c85541a1a5fe0b0c714854d02264b1c2b481670d123f0a0c0c0ab126e00d2083c0b5015a06840a180550642180205fc217035501560568b43020e02fc59f80a900a902fe05a8921017e02d405681a102860d2c2a991490a1642aa083c0ad1686001c0d08143016a24843849365168a060437388c10bee080c10092ff0c0219ec71385a1254e32440838400830302b40c041a1816a0b0c4798a31015a2d0c05a82c31682195c0d0903b016a0b0c9bd92ff228a19ec25381a91db6309c0e689c8835302b45a18921069a26b442e8b44834302b45a08a31016a0b0c0d081a9258e06342b4834d15ea02d41228257008a3fe471b8898835302d418c8600834302d41a58a311e66068459f91490b2e02b401a8b4316821bbc32b892103522bd410b870f035621ac3e781b702d23b6a0dbc34d1132059c02241a9966a02d40568b430cae28c4161892111da30645a241a1815a2d0c05a834b010a216402a40ad834214fc05a834b028602b429f8b1300da06a20d5c1ed137200020d4c53f162606a45a08659132a3f9c57a41a98352023a0d3c31b07f5061638493570d0e17fc3728d0f1f52473c38c82f30c8503ae2e5834b0d12)) (q (ReplayFast.packedGroup 6 0x1bf44e89237209e24bc75a896912820d342ab87d105de048c29785cb0d3205e4202418f80fe20ac3cf81d8812f150c03e891711862654254894480bf00a44fa89d70a6a3a1401a402980be069c04b81e7012e00a41a391b926ba165c0c785431179063e2c5807f00fa35d43cd881b0a0a14fc2a18263117104ae2a1806e812f00a44ca807f00fa025c27e80ab2372165c095853f0392063c3cd8f831036264c28086c105ca242c1db890c825701fc03e80ad1cea252a04bc097132a14d403e89130952250204bc5350069023e29a8912805314fc0d5899500521a140dd808f0e32025c19790a10d9a1bfc114820908960cbc03f807d010204ac10d8d991b5a401433390430d4506ee0148685132a1b9403f807d01021c5c55f936f065e428472982090256086c6cc8dad0ae206ea095c32f041201f40408db90cce04aa10dc07d0c5218ac6e586671b6d0826041807d1b8e36ca0ddd345057e3504176409787e6022404b80a483570f3c4ca81aa834f24b44fa858b00be285c38d807f00fa1b8c0d384e911f219dc33a89b7067e28020d3c05f142e1c6c0d383811395069e03f807d1aea316c3cb8ff11cfa25fc00a89b70ce60344500405f80fe01f40dd805f125a1b6c4bf8e7d0fbe1e742c5819480bf069c2a1858b00fe01f4040806f0392064c3cb8ff100be241419682d1116623fa0d3c6f900fe020c0d382090a86086c29a811b044248dc8dc85670aca37c2110c8b31269086e0d382090a8601fc73e87df0f3a07644ca88a8841301f425482090a8622bc73e87db1f0648b2104c6f900fe020c1a3874b246e46e49ae831f0ace159408d8df080bf0d7c02f41a780fe069c2ca854f222246e445088df22ba07620d3c58b00fe01f40ca879b10363e0c03d843905ca1b042808941034e239a0ddc07b00fe01f44fa80ad037623bc0d383cf129626bc2c88e7483cf150c46441bb815a07dc0dd807f00fa02ac01a8d7523a61e6a0ddc0ad00fe02042ca91b91de6011208bc1f9022d06ce41f8f38822f021400387010cea45fc2c58106821f053c8c086a706b6460c1c985f11f86242204bcfc30725014e374855280970d8467f4047a04e0a32016c02f0c0e00b201cc20b03ce00b612a8086802f0b0c61340058a6e0c7416d8005022e00140268046800b0d2c9ae8005063a1b54275802d049a3d2433584b1003a1c2c29982a90809001618e802d0daa13ac126801d0a620d2c29b8535000a021c00b827704fa01440218533007240bc227403983e61b5416b866b0cf6012c37d830b000e06cc2d080391b4d012e16b82db0316086c2538f3519d9005e18e86d5005a0074275824d000a021c12885350a6e0b5c00b85310696028402980971c82012c299830b04f2043c33592b50e16235c17a82f10a5e00241c8410fa2b20e5c48a40878cda1a4c3384053805a14dc1a5828d19ea142c2998ce500a5001618e82d7005a005c16d82d90daa1c2c1a5859513c2222481685c123ee001449c828c805b0c7416c82db069600b44ab80310a6613bc29889f10586222a01cc13f06060bd453e402d863a1b549c18533063a1b5416c82db0a620b5c01883c9007200b40438519076212ac087822108660a020d9c3330615043e16c820a810f0c7416c82db010d00e618e82d905b600e4043c3cd041500e618e803906060b6416d803107921b5429083b10502082a01cc1bb010e27cc29b831d05b20b6c01883c903e614c416b86d50e160d2c27586e90a5e082429a839f074e0ea41ff89e70cd619c433d824504ee09f43448039021e10f42f68390821f23ac0f986ab0bda03c4691806f036609247798e3d02ee380422b8a6280730b5c178803912f61fe42f68e2b021d06ee18e82d905b600c41e485310daa13ac94d83a70ce209dc93486aa825b4a4c5d4410f861611641998bdf1bfe2f5a043c31d05b60b6416b86d50e1613ac3748087006204b40dd813f25360824299839f205a043a096c31d05b604b2199c7151c4e21b43e28a82863b253416185f90c0e0d2c7c086650d490c2e5f9804f16322e8c6308bfa808f011c4f84305860a08842e58d7f139a2752110c8e904422834185822522d217f2185c70506160d948cd851d062d0c2e36a861c860b23a41108fdb158a172c32243018e523d743e682cd05ce07dc55642f38bea194c26a42ed85621a9a170d01d072900e6834803923050b7e6468730801306d400442d583c23e6a169c71b003d0b167ec81c9002108c611892e0857b09240c242bb8f9620fc12c42afa0ee2c3c0ea8b1085470f94025828c853f07f40fb8ac2853b402c21c8a9285370e1c2f242978392484a148c58d03fa0a3e33983bd093d0a2e83d908305190a16146804313b1093e3719196845b410411682390466381a10ec72920561f3449e420da00e01120c2c0eb0dfa01bc1068a4d03660a44022828f14a61c6c14280eb049e29140c28abe841b03dc0d9c28501d6293c1068a45043a06cc526899514764dbc0d4811b042e38820d9c1b3051e294c37980eb051629242cb8efb051e294c38d80eb0a7e14d41a5804f148e287433a86b685171b7c1488045051e294c2d18737181a224c33a883f143a23542eb41b3852206cc075421d852201142c5867b0d4a19ec1068a451bde03ac8e78297053642ec41d828b01f2293402782850e3200a479285e11ada) (q (ReplayFast.packedGroup 6 0x44207fc4fd01fd044629f8bf50776197c0df40ff98622cf484d8c57010a27ac00381310d5e1c3c075c721176e21b204ac095128638ca05fc0471f4102560b18e32811f0b1c2e4408b813e081a043c08b14ee023c0438a75017e29942c48095030a01bc3398248812b01bc04a8a23017e29940458a77010e29d42c486e319ae02a453d8a410e3647bc0804095817e29940458a770ce6023c0438a750b1201bc04a82bc811702fc469808b01d6038e2fc86ff06e645143008c8525fe1b9c7b4834b21e203a40718989041e0c841b181391db60a0446686a1053615ec0a640eb817e022c4c4911f0fe5038e97a8ff72049022e2fc808b01a6035634380f7118223cc94680a91f7d022e0438a75017e299402785f9011e01bc071808b14f603ac1a582c31ea60a240c2824501aa3bca075c06f0e3629942c48a2301fe19dc481801f049229048ca80ea81c7013c04780bf14ca01bc1d28095030a401c3e18ff1069e03560bb8a710702038c536408b8c4a1a241d5808b1481023e0f990f1011d02fe03780bf02220cc405fc06f017e03ac00a80a9241a29c45208a6d1cfe470a05fc0bf144601bc80387c90f861f3441b882301aa084c224935701a6399c19f8a7681ab1c7c191806f1446021c53a86e314e215fc11d8de901aa29b4394867514ee05dc2fc855f227e10d496540d5810e29d42638a7a817f021c53a806f11a60d2c1a0856d1e6629c453d8a6d012a061480387c31046131a04ac2a10152034c5208321017d021e037809f14ee021c269809501aa02a40c290070f9220dc3df810f14462a740bf8a6d1b7629c2087c6751cce034c97a8687048a4a0435340d5812a234c043838309a6166c04f8a4104e20c841038ca112ca37f4087837d1d7d025604f808f94ee07f40374087813e29dc532808714e2164c04780d30ce601bc0fe8083109e1f3480380eb068e02a44b28a41064232847018094811f19cc04f806f25ea44cc02781fd0772197c25c80eb04ae02a44b2820706423282043c09f14ee2994339806f0aaa021c054818503fa401c3e488370106406c069408792aa29ec38d809f00de290437a82cb010e034c04784d91cca0352047ca6514ee013c3aa84e30a6229b2045c32126da0252043ca4114ca027c53b806f2266067c02740838ca6468a040c6e30e3e0b3417586c3108a1f0c307900680ff2c9c0498a8e80fb162c0e385a70bb101ee37681c70b4e0862014c07b00fa00a403f80810106021409481ef0756021a041c07d0052020c045407b80f600a40f9808f010a048c502823b0141048e047802900fa403c55f8657065d023e03e802903de020c0fe893326ca048a041c02900fa07bc003807b140a4d940c1407b80f6020c03e80291bca0cbc8638ab480f701f4014807b1bca0cbc5068179005207bc04741838e1e1bbc197412392ba0cba041c07d0052020c09181ef116605e679589a4824701f4047c0290117379455f832e810f24cc7798982810700a403e8de521ba0cba03ec86d010e020c3ec808b0dd20e042ca807d12ca069a03ec7d90f7601f404081790cea07e4139408b8fb21e640478123011625a473e891281171e640454123825200a2047c07f00fa35d44e0408390da2094014807f0106048c0c180a9010a023c4ed412390da1f64412818f03e61f1403f8083035602a41d581a7024644d40c9896d13063a4c02241ab805202144a791c31245063e41287d9005206ac0c181a7010a0eac0c741a7924639f44ba4183904a1f6403f8083030606dc73e81a6831f00a40c781238052001c3ec87bb00fa02041a58179142a19d4499812325b106de41287d912d239f40c141ab805204a41a3802900fe020c4ed889b1382063e79980a0829b027c2fc911f07a2167a043c18f061a21b404f81b7068e20943e28799010e00547998183029a06aa043c5f90dce259403f807d01020e9495983af0412021c2b58d9a84134acc878825b21c631f485541ab80fe01f46ba8940831f21b4412879900fe020c03e818f0412027c022821b06960eac4c18e9312da4d740d5421b920a43c446f88250f8a1eec03f808300fa02040f9827305c61c9c33b86c112c61584965844912d90826436818f013e064e43687d91cfa01543cc807f00fa02042c58193065a0cac0e482c903cf0d3492a806e8377027c0db41ab9aea25a20d3c89b12d9060e03f80830305063e3ec807f0102063c47f91731209063e3ec8e7d0f8a053449a41839226226c48b4179805204a446f8e7d11b1048e2c28916812f1b7c86f408f9136270202fc1c1157900a6014853b00bd022e2c7910680bf24b402f88f9005201f4040808b068e25fc73e87dd0f7e2854047408b80be23e4045802900fe020c03e8731206e16644f181231395022e03e80810dd21b9c49689cb1402025c3e08a1480bf00a403e808106962a744e580970fbe017c4bf825702f240dc0458c81030634cc645417980fe020c03e89e30247226c415879f1ae9025e03f807d0f3a35d2047c09f1401017e73e892c8053017c014808f012e1bec50b40978052017c047892d13c601fc0418e930b46209c41588291f061f844498e7d12fe02a44ad86f5262e1cdc1a6867b19d248b447c408f8a86025c742808f0a6a22f2047ce85011e14fc2bf808300fe063c2af85610d821acc35e84e11d26168437186e50a6a) (ReplayFast.packedGroup 6 0x4020bfc129043221b43e2800702fe013c18c81d3230e04064f481ee8167086443680070146045c33a864102fe01bc011934f0a922c3a00bc0d1002e086443687c501662b7404f825f043221b441286dd0046041c3c38b0d061a43c404f810702722c6c9658aff086a11241fc8b108167040409c80d1002e086443687c5000e17e405991e1156643c40f9919503dd02ce0688017043221b43e285f911d21b9c902861f03e60b8c1648ae0802f02cc00b810180122a0200bc0d121e207cc05986090272005c9c58009157e06a2059c0d10272040412f8609002e027c2fc818f0396041c5878b1b17763ca40598b10831f17e430e80d10202097c6a892b28203182409c8017013e17e436e802321e207cc30e812f076622ec0c7825d2716040455f8310831f2c6c0c78b0c81a307740548b1903ba0a8c14289a101a22fa437488e11251034614280d117e60a8c5b380a303ba008c27186ad0542034a151cabb050a028c58c8b670cea094c55f80d2850b2d9c0ee80d117e6008c04f8bfb0afe002455d8b190596067460486f50b46007c91986770f862f747978823241a1cdc5f4867b22ce3d8a0eec28515760a8c00481dc85470a1455d80d10df630241518bfb17462fcc580800517d10a8e58c828515762e8c0688bf3153a36ec5f4428597460a8c5b381dd0272027c5fd80d1050a2fca151cb1901a22fcc151809f060a2fec60481f7257a05dc030c7c324ea018477942a3963203445f980a30cea07fc1c7428590b63022068cb1901a22aec0118285013e2fec1518b6705960aa400a8bdd0cee024c254808726d614dc5f442a985462d9c142809f17f6162c0688abb0dc6008c1548bdd0cee1f1c165923315750aa61518b6705521f0c21c42a997460a8c5b38ff10552122c60442a98b2e268450685c285470a1404f8bfb0b161b8c0688abb060a07dc1518ba3049219dc19f8bdc8547034455d8023002a25bc4988bdc850b034455d80a303fe008c9439285050a162c2c887bd17462fec5ee900709a61f2441b810e850b02a40688abb014607fc0118b6703ba00545ee859123861f3404b40d196320024068828517ba2e8c1668023014619cc9b5838117d103461428bdd01a2028c33982a101a6008c2c8829b82c60fa2142c9a1090909ee805804484f30b746b3420da1d24204380907c812b05ac04a41398d12067474d813883e31ab4390825282273f6408941bba3ca0a8a0d4c6570cc22ae20d1c53f034606a41bf8090835302440dd81a903460e1438b820d0da607c430e420d80121b9c64787171bf107c60048c8f0dce0ab4959873108e642fa0d1c53f00121aac0d181f1215611e428582ad07c107c64ca91b903e21aac0048203a15611bc95941f180120674355809f1a82274c0ddc00905024aca0d1c01d1f6a4c1c2fd9304831b08647024113841a041a071cd6f0d4d00260dd8995058638a43008319001240ec0714009837638a430092ff228a129c90280090696027c37390f1040617e439890ab0346167c2f6930709e20bea00bc11315dd0026161834b1c521b9c7c98731001207c40c68c8513120dcc97f84fb0d2e0d8c00b418d8dce0d2c7c9809f031a1804373800904f20bc45764279a5fe13cc00bc6fb00124014373834b0e6207c47c980170cce15ea00bc1c101a20de2004c34b0dce3e4c04f8017001209e41588d4121e909e6004834b0dce3e4c76d809f042738a48a29269042500261a586e71f26005c76d8e2913120a048a292ff05621a8400493a884ef0d2c37380a113e21cc423f8622849f19cc12742759b8a10e20c3c1ff030d09ce2e68ce325dd098e7ae86c10eb5098600a80a08443166c8af421b843221b400386dd10824b6438e80fe8433001c38a4213a28a269c97f402980523a72104c0290ef907e6014877483c700a47f540138052004a0dcc0290ea1066601484e682ff05fc0dc89e9236602820bfc5310c121bec00381c716362c3c21f8b0d09a63064588817f089200548588198838f001c91241b9837207cc00381c703c6001c0fc86fb1ee626f20fcc005150107be5408a8325262a8a0f1c7010cea33820e3c1b90286182408d81c703c60b0c1a5852d05aa01dc4ce41e383e61bec0118007137a21b472c8b0f180a2a020e3c1f30c1201440248ce717c2071c1308dc8838f010c00d811b086e078a0dcc60925ea4d5c34385bd040e09ec160825104ee1a9c7c68397190640dc2db86c9227606e419e41bf800a154a0dbcf05139e3c220d5ce7f05c5069e38d8ea68327318c62c885b1795063e38d85b51a6e09d20c3c6750c7d061639981788307261414241798df603fa0b1c83701050536714910882731a2407c4131a3c230b2091c70f10da1f1480391e1176504460c391b481ff044462b80ff0a7e2fd2088cb3d02224784618411181fe14cc5fa40ff81fe315c330871510da1f140888c51167a07f480381291781044607f8c570cc21c5443687c5022243c40f991c31679044687880ff18ae07cc59e811118aa1bbc88c4111971217dc07f8c570cc21c5443687c521e207cc59e9007178204448ca8c30822303fc62b866100322cf207fcb3d01fe04444ca8b89059622741d985350a7630c40559020822303fc2a18a7300da315432c84071b9e04441748fe6822326545c440ff98a203fc29a8c3081ff2cf427e80ff2136))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac03b8079014100a6011843100e1009e01186e902c2046a012c0230002009421886aa804b333400b80230e561cb40128cc9081e009a012c01700461cac3968025198e1054013cccb05fe0b7a012c0230dce1ba49c04023804e009401180010e561aac35280c1208a136c01c4027804a008c000872b0d921aac35284db004e4c442e28292804f0004355872d0046412c01280010d56136c01386e71e0e469c44b402780a200cc012807109b600a436386c50d9209cc347822b004e0acc7d14051804a01c426c84db00461294000872b0e5a1a9415a8039157a06d41c8403380021a94019868722ed00ce01182b50cf61684000872d00ce0a1c01989ff0f0a0b82019ccad0dce1b9461e86fb006500e63a082b700bd00ce7138098804b009402e40298a32008a012c0230a32005c01c802500e20004660823900a232a2012c071002e104c0008cc50472014465640238046014c03886e70d8a1b9437486c900520f7c23784d3004a0802014c023006600a400b8419081a000402b86a519ba08cc11c8cb7271e32b202bc001198900a60008cbf047e336a011c053006601c40008023198608fc66f402380021a94215842509b2136c20389fb00ea008c65f8cc1197a0e6424d83ef1fd200a406c8153193900a60d680570002443c0148cb905fa4bca011c05701b6020424d823f19b6333c84e81ad052a008a040c23f19b901d617c814b20f1014e038807500023f5c029815509b200047eb80f50e5a0e340de81d680a700047eb86e5010217bc0294081800205547eb407580e227ec21280170066345403889fb084a00cc00086e70dd232ec663839f23ca08e46504033806601c44fd842500bb0004352868718f21b9c372826a806731dc0008c6d00e21b9437480750a4231d402e849b0066154c20384db08561a9463c8c7313fe427483c87fd18e20a540d6820901be31a40d8829280671b9c37484d909a6005c1ef803318f101d60ad8c6e805300040d6802903c60a54657407180021aaa033c0010dce1cb40f08f81040d014602880010dce1cb437482070b7a436c1f3847b008d00e60338121006700cc2f58c748067102c2098c72805f032405d84ca80471ff41044001805e1b1401180010d8e14843244023805e008c00086c50d960c4c1bf9376805f008c10882b90dce1b94374802f07160c6417e8033193e326401c808700de086443987b1048207f48f08a6a80731cac396814518f242b41944033804600bc17e831907161b9c3728007010e0b0c1038c3d1936325c0a28c6b215a321a017c023199a001c16186e70dca081c0794023957e000636393830046000448380cb018200bc4fd4001800203bc03882c30e561b9c372820702b243144f6907b091216e40274023800203bc161872b0e5a00cc01180391fca0b7a01cc0c90e5a141c4cc81c113f615048504023800200cc01186c50d961b941bf831702d60c82019c72d0dca04d409f83211de100be43484b10d450006372802f0dce0b0c10386e9000230f48ea40018586008c017800105861b9c00382070046467a000c6e50dce081c1908c6f194208bc000402f80460b0c37386e5040e1504135919e8047008c8b882a70dd208a4112801b005600bc0198541023a15041618075000e00e203ac2c30dce1b94027cc3d190d00e63738ccd195a0bf41c58d23002100ce37386e50dd2005c13583e519b631e44ee840d19b9008e6d580ef003601d42a08f6e802f005c29d80b3157e0574051803316ca03440198be701562c5c00b80230b8e093c55c8bdb048e0f3c5f8403382ba028c01986fb034200e45e686731636020c011829a80732c6c00b834b079e4dc40bc8beb048e19f2019c083002e008c0d180a30bea074c0f986532146005c0d081a306960b0c888818303a6398c71488e103e6028c3128673006600e45888b9d17aa401c2ce87c31c9e1f3c6088b5f0636380c0008e25046633c201cc01703460684051802307020f3c5e98b99161a2edc3e88c110e4500ce00b81a1009e068c714911111c2074c0f980a30aaa00cc01c404f85860d2c37293b6807319cc00b9111015a2f5c022859d059a06ac01a4033802e068c0518673034238a488888e105860d2c0198b0d15fe167458782af02ee138c0278309063e3eba019c0170346028c33981d30b7a0684714911111c20b0c1a581f30bea1b7c379802301022e644c3802d00720b348038f8100661f243e18245106e1ea474581df0331020600b81a3034238a488888e10586028c2ce8081173631840bf4081802e06841a585f50de6020c27181f101022d4c18d84710729074e0d08625002e068c888834b0586354c0c18d8a8343057405181a11502020c01182f28343005c0d180170146081c0fe8653131a38520bfc543009d05760d18016810705fc39380170346028c04181fd02b905fe00b86030b1e151c5874101909e1f348df40d18a6a005a059c995002f005c05180d1010a034400b80b3043221bc05186fb0dba008c0bf81010696077442a81d30ce641dc0d08f33179907762be8cf50155074e06886ed0202005c37d80a3016605fc10c886b1e5e00140c780d1002e1bec05180b302fe154a0c7c2c31c520c6469881ed230e0d341b081d11f32012c14985a1205e1a8c3698ac52122450a080c0d1002e1bec05180b30252086443687c5000e) (ReplayFast.packedGroup 6 0x270c38d805715ae040c609805910da1f1400392bd03024834022404780b2015c028804f004e1bec07f809f0152011c10c886d0f8a301c95e8bbc80b3015c014802700a2013c10c886d108e1bec07f871b10de270c0838a8702062c7c02c8001013e134c15587090bfe1a1c9ba864d25f214549a240598152009a02bc05700b2017c000815080bf009c02c8057236a014402780a1189606bc04f811080b3014402786fb01fe009c003805f00b2019c05081f312a604b202cc05f00b2014402786fb01fe009c0038fa51779019e8d9805680bf015c00482c3166e4134028804f0df6009c82e8b1f0ce6086a02cc051009e015c11080a103e61bec07f86ed004e001c54e812280af00a4083802700a2013c10c86fb01fe1c6c4368009188a2edc002803c808f2b646bc8aa68053015c01380a90ba2014402786fb008e02844758e69043605ec014404780b2015c02380270152014402786fb01fe1bb4183805b00be301c4568bbc80bf014402786fb01fe1bb44568aa680b723a402f405980ae011c01380a900a2013c37d80ff0dda001c09181f700b1015e02380270152014402786fb01fe1bb40038005024607cc13b81fd00ad011e000802701521744028804f043221b440c86fb01fe1c6c9088b0300ce2cdc4888117163e2a1c1a580051ed20b0c5958047013a27c4144804d048a40e4028804f004e1bec07f8b2b00f60b0c2e89211043221d441f878d10da1f64174832d064e05cc1a6835320d23b6c18c81c500de4bb42ec814700b6000a023c02700a2013c59b8117150e00145959211123208644368819008e25f41e2801707761412023c001166e045c54382c31ed20d2c48c870b043221cc42586fb01fe1bb400380470bfe030c59c813d10f600041618f69013611f4353867b0d1618c40258211062d011e00092a71922095402384770a55019e0008051009e17449088919004e02a4385821910da206437d80ff0e3621bc4e185f90a2e00245438103163e0c1c02f8b2b055a25f408c84e109fe0ecc30e405f8a2e17e4275859d0bba322202cd1e11595015e0288131009d01464ca8026809f013c02b8a9d0002013c0048c4f167601445df805706960b3461782911e6e305a02bc0270756015c627921518922cec0288bbf059a3c6c027834b004e0ba407f82c300b2021c08f81c9201619cc3e58c170f1a1e7441f808d1e6606440cb81a506a630bc0b992ed0bb2051c02dc49101ae06e202cc04f004e2cec0288bbf058648541a5831903da461c1a681c50119015e004804e80a3013c59d8027000246d40b78359001224a476d8c4f0afa07140fe893f05cd013e01380a913ca009c5df8051189e0c1404f9215189203fc02780d315b62cec2fc81f7257a09243e487c3061e1ec47979137060e005c6ae8e430cb2021c02b82b9057e0b1c95f8211026616fc4838ac5052612d202bc5f9013e40bc029834d00961cf433d8e7a80a734c42fc902f06320e4c04782271d02262a028c04f01a62b6c59d867503fe401c0b187c8809f009c0548646806719ec07340278066009c02789c300a2014c5c38c4f217230bc165805915b6015c00b81790e362ec45db8c1710a213446fb90f51882034a02cc67503fe0b8c3e691d702f1015e1dd8d4880a701440198027010a04c2028c033004e01440428b8500b231140298abf0549014e37d80ff2716403c02b81f310da02846a987d9241a09140294059804e01440198085170a38fc2a28abf002e1954626405795b21bec07f86ed15d24e2c8078e3110da00a413387d9241a014e9ac8bbc80a300cc013804f170e313c02880010696313c4f28fcd0f9a2a7490a873111c23ccc78d8097182d01460278b8715b607fc02891c30f9220dc3df80530a8a005a029c1ff033e305c269810e80a3013c56d8b87242a19d40c280508067009c0278033170e00240298057033a48343eb80ff177e1bd41a88db500b5015e0278c2f170e0b2c0678d4880a7013c04f9215170e002456d830f033a0146868801e8067009c02789c30df603fc01980a103e600240288d43013e2e0c54d805316d90146000809f001202842cf8965029e05ea019c0270df603fc2fc812f220a21b440c90ab03960ecc4c98b78804f00040278b3b010a2cdc0048a8713862bcc0288b2b013e041c37d80ff0e361bc402b913700b2161c2fc870f10e6212c3d8886d1032005c9088abf167243fc3ae821716060d1c4b2802700be188c0f98205203e090c024826d006636c202fc3b308e613fc3a4866a80bb42ac23992b280b3198400b40578002027c00489190142167c4b2817a80a3027c0838009150e1bec07f8051163e014e029911f002d014e38d84bb019e16d2028c6fb01fe48343eb8b030eba2ce2027c53b0a8614fc00b853500a202b45c18035059635241dd804e80a314d4055853f002e014c0288b2b0392068c59b83bb00da1e3a028c53f00a2005a029c1790e6614d429f801700b2299c51f82cb1a920eec0d18a6e80a30a5c3c487c51d6610e45bc404f8346311201cc3b302f900ce807886b0f9e21cc42586ed082e10347be86350c661cd44054029982a0c5433a8ac0804f181c015825b05ba09e407d918c804b0ef4815402380123eca000c029004600940b58033004a008c00086e70e5a1b9403b8a07051a009c0274033804a008c014816b0046)) (q (ReplayFast.packedGroup 6 0xf610c886d0f8a07cc003805501d608f43868911007903ae04c8b1d0252401c5d3405583e6003c30480550632020c8c34055801e0264003821910da03cc1de82c302520d2c03888470f8a3fdc07f899b01d61bec9038875107e02c438980270b260154828825881d703ac10c40ff975a401c59240f3908e34fc30a86190bea19cc7fb8b248133021404c80f3043221b40f98e5881f7001400740f3801e0d2c16189f100e203be23e86aa81b71a9c69882928133021400791b300aa0d2c10c886b1e5e0b0c11a8f33004e1f9437d821910da20642ea8b3280cb08644358f2f000e324c7d38f130cf60192007c0850df618240078675022e16e4298913901b5003e04c81fd010a003c30485b9025203bc54280f3004e026410c8875107e21b43e286090a6e14c44da8747022503ce0038449020a27bc276935700560b6c3669295086e100c866894881df021404c800f0e3608644368819269e183c4c940e78dda1c4a04cc1290c1202142dc8207001e086443688250f8a211c003809914fe039c36985f30c26185439383b301de2a141dd801709a23dfc01384e302ee131c2b08795022503be25780f31a2d039e094809914fe182404285b9040e003c00380ef13de039c079c027200239ca077c0990c1202142dc821910da2a1407783b30776005c2688f7f1b7a009a077c085043221b440c8847000e186430a87272251039e09488db060e021440183d91bf502660e38084801f021410c886d0f8a1bec304800f02522abc04c90071521003e08b8085000e086443686410cea1eec42386fb0c12081c04c85b9001e266c30c84d3169e0ecc244924925e9038e21a80dd8ae6009a06dc007041a086a06cc71b02f9034635880a0819f1bec10d8ec32742479a041c0cf02be020c0038e32819f0c6404140b380aa3f6417340838a8200ca032c1c3004d00b61db8016803f2d240328c3b0b1e00b400f80d880cb0194013838101062b8a032cb49003e2f2c01682cd00ca318c38d85851eb9020e12f8b49040e364c067801f1796021c8058f830106166401686e300ca318c38d885502062dcc6108017016601b403c8cea819f1524041402d81062d2429e802c8107007c5e58b49059a31640418087019e43e40e48c6105ca009c06d87cb070230843ce881f107e30ec0cb850508be0962067cb490106021c00f8bcb21f2433c06d8e988107020c2a0801718b2007c5e58b4909e643e429b8c3b201607ac3e583b3036642ba041c14318b2007c5e5806518c6009c58091fd1875007e00f8065002a034200fc06518c61c6c013801f010e2d242c280cf18b207540718c3b010600145c782750e8d033e00f8b49004e16140328c630e3600b492b80a9171d007e013834700ca037400f8071019e167a06ec34700e2280c0b38b490b3616143ab8b8f05960194631871b1d323d72032c3ab10721c0c6bf823b064a0192068c0dd21f23164631871b14062d24068808701c6059c74c40e3a4ae48845c7922b244503465a480dd21f2318c38d80d10eae038a068c0d11d31038e92b8b8e81bb0d1c06040b3810e14cc00b894300da2a746c982071a3e0c840599139004d02ce0548555179640040bb8d068107483474c402d8a6230ec016859301662f2c80587c30f963fc43ce92f702de43b46ba808304d22b8a059c5930166005474c402d804e03745e5802d01c3166c040402d804e03745e58c3b18423a64016834904ae21240f982e70f96207c685846312060a0c7c040dd9b7630ea06dc2cd05ca1f2c3ce8c5918c20764013816f0b5903668678bca81af1c6c45f401f81ae318c90c871b15c61d5c9068b49171e3a6400f40d7804e00145c7819301a30d2c50188e100e1033e66b8c63241a35a40548b8f0dea2d2421c82cb0f861c6c4118f2f068e005490680bb004e341461d8c590e6e138c7b1867b124e1ea2065c2190015031606293bd01c233e2062c15719f9000600080e28187000406e406580020192060c001206d02ee0008f368167000449440ad80024a9a051c00124c902760008946812f00044cf408f80020312046c0012165020e0008f68810300044b2407b800245b203bc001217901d60008f5a80e30004398406780021b62027c1fd159d008e2cb8026801700cc0048abf000200cc85580230bf2005c40382030d56002c02e824a804700cc02790f1004642ac019404f8066013c8788001033a027c2fc90ab256604bc0748281204a3a5c2ca837d12ca3f0c963404f801200ce0198071010a1bec033886d0f8a478402740718a6201c401986fb010a019c43687c50bce402c4c88027010a483c5c58b59246a168c1a386c10592449a038c08500661bec033886d0f8a402c2f3899116b216bc0f9826080cf44146e9405f819626ca02cc991172225645ac4057804e01460008f928067005c000808515ee014437d8b4b0cc2015c2dc859b12ca00cc58340578df602145a5900f10da2064000834b206e009c0428271153a2c8c9288b2e80a3000437d8b4b0cc2403c4358f2f10da2064083805106960b0c3f2802707021cc4597859716460edc92140518df62d2c330900f10da20642dc8033160e005490680270baa2cba019c75d00662d1a027cb2f08722df2019d00f10da1f644a8803326b1011e233801680530eec00b40278052011c0138051009e086443786fb01fe) (q (ReplayFast.packedGroup 6 0x1a40678043009a17d4203825f01e604143298102820b050c1de800302321dbc18c8cf0820746a430a40e7803201bc082810300b219cc5644069800201a4329801902064042034c0cf0bea194c034810701ce4042034c087214619cc059805501422edc779817105ee0d4c0e481730f1220ec1a88149028e3e4403485a503710476024827d001221ea08cc2e7110e1f0c3398ff101624d6402a404993120d2c0388e290586002414482870d2e012423b8e630a5503ce0048001023219cc0798095001200041298ff701a503ce004800103fa0464339834b1c520b0c6f98b7106321d7c06787f901e618fa08cc533058640ec059401f803e167404a805910b600ca00fc06f0162216c02a40018002007a03fc00100fd021e0008086822f0004180411380021cfa069c00101a504460008c3c821f0004830410580022a62081c001135103fe000890081f7000490040f380022daa075c0012719039e0008c1c81b300046d240d58002049a068c0012171033e00082988197000477a40c580023a6205fc0011aad02ee0009214816b00048ff40b38002303a058c00116e9028e0008ac681430004593409d80022c2204cc00115f5025e0008b30812b00045bf408f80022b4a041c00115bd01f60008aea80ef000447d406f800230a2035c00117a101960008b9680b30004621405580022eba01ec001155900ce0008bb8803300045a8401380022a7a007c001151d002e5ca816f03b1001e16b806680030064005800f00021bec1a58d130026059c02c40018026086443687c5000202840f982e68003002c1a58d130026000410c8875107e21b440c80050df60d2c00784850176009c6c085d5006a1d1c53540018a82002c0028007000200f402a80331bba353400b8165012a215c85d81b6806700f402a8083026e001c04a803280ab1c3400591b3037d00f63868017001600141a580a101a20f7c02a803d037e023c0624055930a3d3405f403d810604dc019c31902d9004e0058001001e004c10c886d10d621d440c8f2f107e1bec00c8b4716961bbc01980a1000a0d2c38580d1007a13cc0608075020e082c02480550a82063a02acb2f164602c412c899308be000a01ec00b002600640078005165e00045a386ef0e26009a019c00f16962494002848501462cba017c5a30109004e007801300321bec5a540198012002a009c00b0012004c05093b5001600040078b4715ee1d740b38b068027002c000800f0df6004c02a8b47124a2bdc5a5864b0eba2c1a009c00b004e002400780330a661bec59780e71695002e000800f002600641038b47014200bc0058af70a661bec5978b4b0eba2c1c00a80a2805f006410380a10026003c492821910ea20fc27c8b4b005e009c89c84490b2e005434284f3016a41b42d083f500ca04347c881e6805f003c0098019124a13e45a5821910ea20fc01780b501ce1d1c597853700dd00be0078013003200045a386ef0a621c4c5974019a1e200bc01e80a9005e3ed400c80130272000404f818d10d63cbc4368825016a4b2c21a8449004e01ac585817700b6226c599406ba59611240138de70cf60eb201ecfb5007a033c01785f911d201ac8ca817a80d700bc7da85f911d247dc04b403d805e17e447491370c3a13dc0749025013a3a5a017c0130bf2000410780190272027c0c6886d016a1b7402a80e9256640941408a0b069a19ec42e8afd169e2ca4548821700ed00660098001001e1b740038657168e2a3487885f90272015485581f3169e00f459240138026081c00c802f03ee01ac386811b05ce382c3e6832110ee0862035c02f03ee15047b980ca805f0064009800f20a50066009800f0a66032c43687c5003200bc8058aaa805f081c90680a0803314cc065886d0f8a2b72009c01303ee00640e380548033006447480a102f63ed4871802f223e47dc644800a805f027c05580a10ef2006496591c70272004c0fb85f90c3a0a041d980f9069a19ec17387c31e5e263c4ef8002803323a418680550016262401792b313320a02009c013014207cc37d85f911d200640e3800b0c3a262401783b307aa4acc1409025069a2664505867b00d61f0c797898f07e22b52035d1c3200e2a4a00cc0130142000488f81a90165004e02a80a9060e016c37d8055015227f410c886f226e005c04f809908a2003c36e80ab10aa1d4c33c80ab043221d441f88730ffe21b43e28001030200641678ad111ca2b54552848300ca01f494981fb06a607d400981f907d612f4035841c819f426485540b383e6000409c818d10da1f1417182c90bf2447c4a6800a8147039c013407788a20e943c3809318fd000600080cf21ba00ca000c0770586028c9ab80770d0e0d2c000407780ee0b5c32340a3819e3fdc2dc407780ee028c2ff809d004e35ec384806709c2086406792f504ae1bec4358f2f10da20943e2800f1b0a133c13d81068147028c1608077814617fc0678d7b013a1c2403384e101aa02cc2cd868709a6402403b84f48167086443687c5016503562ff80270df60864067800f091a3612051c5ff013a028c384806701aa108422380a122a64d5c77e92d081ab16e4067c5ff01a902660038054810b1a140134055a26e002a01ec3b301b1003e04280fb010a0264050800f0696086443687c5013218240f9805501d619cc01e80c1019d) (ReplayFast.packedGroup 6 0x1e00a86fb0002001c38e80f3019d00c629a802b1da6010c088402f805614d402180c4805742ac2998535005637d429880050a6e021c017803100a200ec02680e51a45014604386ab26260c8482a88a6806300bc29b80050a460504084849921e100be285853707ba4c1c0158df50a6214cc29a800509d602f4017852302762ff4018861f03ca019a017c0b700e649a404386ab06422e04453402b8a6a43c429b801d16dd005e0fb8012800f04447af4005802e001c385800509d6462403a8204802f001c1ee90aa800f14d4017802b003613ac00380050b3a029c385807500f6026c4b780cb002d00be003859d000a031401781f3238e3e24002809b0e3a1674073402f800e026c275802f0e16014405485e3019643340669141021a02b418b80c70c76030a028c35906c60332017c0070b3a001406290fb000201541f982650a6e021c299800501361c742ce85990afa219c41f802f0106028c00f8258805f026c38e857d10aa3e0c29b80870b3a166402f8051005d017e8df80a0805f16640178103020e07247484055800a005e088801680a31c740ff8093020e040c2368533003d00be04d871d0afa00ba00bc0070b3a0014062800101361c742cc857d002e003c051802f8206030200bc001002e46d404e804501d636a40178319010d00be0e480ef1f0a46fa00bc0c502ee365c124807e800f14d429b80070a6214cc04380810df6033c00a8005000213ac00591eb250e00bc3c4883b020e09640e480170291002e00a800f01fe00f498f90cf018a017c07680bb1c6a02bc8374007800a13ac29885350a6614dc288800121f6021c1d9800b0cea00bc00385f300a207fc080861680a3005437d81070032072406b871b19a216842d1801f01ba02ec050402f802a000433a86fb21f601dc028801901ae00bc02a40518df6033c0284077800219d4083804503fe01da02ac6fb019e000433a90fb00aa00640508589003e39c47b688090b42168c071846480ab1bec06780010cea07fc943858900aa01de25c864704d5002e29a80050df601f4298800f010601dc2998537002a03fc005801f014613bc275824d0a6a14dc0438c89172a05bc6ea81d901da1e7c2d088430bb1002e00286fb00fa1c6c00a8531010601dc00086df09d614dc04380ff19a20964062883b049a13bc3cc800b1911040e299804881f70074179800e81eb098c35c8eb680d301a404040ef9c5a03ac0cb40ed817603ba075c03d01260152074c09703ee023a01dc5350075039e00a8003110e01fa01dc5330075030636f821c807700ec07380008077030446083dd003a00ea060c535018203ac06940c18a6a034c1e98653000101be05080a300de1c6c0c340b58176008c7dd80c101ba00ac99c400981ea23a42fc80e90c3a0f1c4bc861f00124acc81280b5131203b2003c70b000d03d600485f90c3a03a430f92b3040a02ec92580f381360202078c71b10fa208c1ae8f630de610d49ab80d2804f05bc01340ef80b60372064c0230176032200bc417002d01b6036801681d7196400b40e78cbe005a06dc415002d036620c801681a315542cf40cd8aaa0622065c5550315009e2ba8026819315dc01340c18af2009a05dc449004d02d62258026815f1714013409b8b2a009a034c593004d016e279802680a700740078677014219d400086fb00322eec02e8081004e027400e800f0cea19dc00080a1013e0c1c083802f10b6026402984c700b6025a029c0f701a61bcc00e8829104a224c41d8f990e6e1d1c1a6867b010e282c8968e7b00a63a04221813312d500be2d0802e80c710e40504051a50e000200ac0510a620052028c0cb002a44e4068404d81e2042a00ac015017602d405583d7015d005605a80bb002a000405a80ab01761c9c06c80fb0a66005c32f81fd21ca12e2025c53f0a863fba024c3b9002d00de67582371c0d008600e8110803f12ec00b401d869600740608027008600dc00b8009000238a4161914525fe41348d684cd09ba03541ef82b1019a073c1c880211a8a199c34380d30ca2018a00ec2c30d56007401b8d4100120124714816706960b0c30092c70426373418c85de803b007c021803706960b0c00481bb003a21ec68e86aa803f010c01b84510092005c0048001069638a4161804b077600d4026809b08ea01c40b3805108fa009c06d801e809b010c01a804901560d2c71482c305121aac25b84d7099211d40348059063205a404a83910dea0d34028889f004d012e1a582c300e203bc16186ab13e2002443d804d05860d2c14480710b2e012426b84c9009601a60f688f5230d012e0b4839100421d9a024c043006e154a021c005069644d416186ab0586010c07a81250a6e0c82021c2c3006e0d2c02186fb0092483496340499e063f0c79984de80870d2c79981ed1db600dc19081d105864b1a01bc0371312012412880691fee0d2c16180431db60734137828b0a66046c11640439fee2624024825100d20324714804b1e4e00dc4f8834b00e20b0c8a2847d0a4d00de4c4804904a201a40a680c9069638a4161804309b23ff41ad80370722012c2a8832080d338a434d40438a66012412b80cf058640ec0f9800900023fdc06985f5069601c42be8043014203ac339902a808700240008ff7069601c42be81f3023a0b0c024827d2076039c069824504ae)))) (q (q (ReplayFast.packedGroup 5 0x6438d801d001e005c0f98ecb040e44dc2fc90ab00720282010c56325e9005e37d8021005602ac00c871b003a43c4007800105e6034c01890dd002d00c600e90f1022100ae01080ab1d96007437d8009005607dc03e871b000e045a015c021194602ac00488868043027c0108e0b0a7a046a013c5a1004d009606791c0802f025c00480468027001c067400d9bb6034a005c1a7130205bc0644009803a001c00e800b0cee00240628053007a402c3e18f2f21e2002400e80c501ee4b2c006867b01f1003600486fb003a002c33b807d01a61bcc0628739069a0a02005c009003a031402980b30bf21c9c878861d03e60ecc75c4009803a004c0058009000219d4393808f005200348108052802700240008675003a001c01e400b803a002a006c2cd00a5002e37d800b0012000486e80d3001a17d433a8007007a01f4089801305a21c9410b88990fa61f442d085570109002e00480010cea02a437d84d121ba0074069807d022217d437986530012000433a803d011e014c173821f0f860ecc17584e30055002600e80070012002c003809f002e00cc02285a30ab6175421a881726ae44b479793bf01a5005e0058053013e03f401a80e902ee0184173400b800e014c37d807d00b201ac00481f71b1d00262fc805b0169001e00480e10012027c00080a9000e00141a380690e3a005c05880b300c6138c3e1827f0016034a00bc09f00021bec0028017011e004c27183bd03b5005e38e80c50002005400281ff002e1afc16580250129005e00081ff0ba20054002828f05c6016404a810f0f921f0c3e586f50f7e1f3c3ce88211ab6065c0ca82b9038a066c06f80bf02ea0e54177832102861e8a004c031000a005c062808101a2002200bc005002a001c37d80a9068e005c01d86910e3601f40fb80f48077023c16980588063001c00280a9068e005c018834700e2008c00a901480630d1c03880050062023c33a805d000100c61a380710046001400380a9048e005e00a8095006202c4038802309c640d400b40318df6019438d8013090e3e0c00b402b804602ec2404017802e0b9a003c015000e002e0548abe800f034c37d80190e36001404b80531d9603ec0008009013e17e40788106800b001429a85330056181429a801d0056081c29a802b003a044400584b71d8a001c2ce802f811a1aaa005c537000e00bc40185310a6a16740158087002a000437d801d241a002c067867523d6201441d8259020d00be0158535010e00540038031000200141d9846f0df6007490684d3019e4d5c0698a130cea014c04182bb0539001e29a802b00861bec01780010a660054003804900dd) (ReplayFast.packedGroup 4 0x47ac8a28a848027000429d810703aa04aa003c0010a76150c37e8d87000e1c62007c0010a86001408d81a30df604ac29d81070a7e2cbc5a5806d03aa008c0388079000e33c2006c0010a76041c09581c904b2000441e878b025614fc03681488017024400040078e5e001a004c231006d001e000808d22223bec1c3831f000a046c4ca86a51b1a26741ba8207058a370a001ceb30081000600280170002000c08d8319003a003c0558ecb0df6002400c809701321c6c9a787290fa21f84003809d26b2304400640038006007400780ab00023b2c37d8009000e005c009809d0032025c0838867108207a43ce883f111e008c02d800b01320c6404381d9004e3e42005c1150b42002a001c6fb003a004c00780ab00023b2c0048867002e1e7403f8107032e000c0e4803f0112029c05291c7010e006c05c8319044608b200bc6fb003a004c003800f01563b2c0048116801f14e4000800f002b134c2cd802e801f027c00e8001040e044406a83df11c6383a000c00f0002005c0f98ecb0df60024012801d000d003e00b801d011602aa000c015003a001c00b801d004200ac00b800f01a600ac37d80190e36005c0f98009000209ac854400f812e007400786fb00323b2c004809f259617e4083843501e239c405d8809014200b410a402b8df6)) (q (ReplayFast.packedGroup 3 0x5c06d80d919d62fe470840178002002c103831f000a046c70a40098002002c103831f000a046c00b801b13da4f0470a80010032002c18f800502360c6c004823f202e382200dc00100160c7c002811b1c1d0066000800b063e001408d8cea802f0004005831b000e4d24806800c802b0004005831b10e1004e00082c300164514025831b1ac6354a007c015001500360038005009d001e000853b020e14fc006801f0256001405581a3000e2c74591806d002d001e007800700ae000437d812b0a76041c00280ab0a7e01b40098b33002f00a40e4878e8027000438e800d096e14ec0838005015604ac00987471076) (q (ReplayFast.packedGroup 1 0x4bfc02582c3002600544ce40038002068c000800b063e001c004801700220034036802d0b1e0a7c00782c50005005e00080090016081c18f80050236) (ReplayFast.packedGroup 0 0x214fc000800300160c7c002811b228a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33121 : (runProg 6 (evenMask 217) (s33121,get4 s33121 0) p33121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h28 h30 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z4687,Z897,Z897⟩,⟨(R u107 Z1805 107),Z5696,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),(R Z7076 u10 10),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R Z5196 u90 90),Z1113,Z1113⟩,⟨(R Z1971 u118 118),Z6054,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7341 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,(R Z5329 u90 90),Z1378,Z1378⟩,⟨(R (R Z2159 u10 10) u44 44),Z6759,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u121 Z3055 121),(R Z7741 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z641,Z4416,Z641,Z641⟩,⟨(R u96 Z1638 96),Z5472,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u62 Z2354 62),(R Z6892 u10 10),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,Z4778,Z961,Z961⟩,⟨(R u108 Z1846 108),Z5741,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2611 u118 118),(R (R Z7105 u10 10) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z295 u78 78),Z3983,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),Z5221,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z6362 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2914 120),(R Z7472 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4288 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5366 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6797,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u62 Z3181 62),(R Z7817 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4508,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6923,Z2401,Z2401⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z4811,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1899,Z5782,Z1899,Z1899⟩,⟨Z2658,(R Z7155 u10 10),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z4018,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),Z5260,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2053 u56 56),Z6506,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7523 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z540,Z4331,Z540,Z540⟩,⟨(R Z1497 u125 125),(R Z5398 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6834,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3257⟩,⟨⟨(R u71 Z751 71),Z4567,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,Z5565,Z1734,Z1734⟩,⟨(R u107 Z2438 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3533⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4848,Z1077,Z1077⟩,⟨Z1940,Z5856,Z1940,Z1940⟩,⟨(R u20 Z2686 20),(R Z7270 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z343 7),Z4200,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),Z5298,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R Z6713 u10 10),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z586,Z4376,Z586,Z586⟩,⟨(R u96 Z1584 96),Z5447,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2320,Z6863,Z2320,Z2320⟩,Z3351⟩,⟨⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,Z5664,Z1760,Z1760⟩,⟨(R u108 Z2481 108),(R (R Z7051 u10 10) u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z4701,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z5707,Z1819,Z1819⟩,⟨Z2560,(R Z7084 u10 10),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5201 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1976 u118 118),(R Z6115 u10 10),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7381 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4266 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,(R Z5338 u90 90),Z1385,Z1385⟩,⟨(R u108 Z2166 108),Z6767,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3059 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z649 u78 78),Z4472,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1646 96),Z5487,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u62 Z2362 62),(R Z6896 u10 10),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),(R Z4787 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),Z5752,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2620,(R (R Z7128 u10 10) u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z3991,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5228,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6374,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7491 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z514,(R Z4295 u90 90),Z514,Z514⟩,⟨(R Z1470 u30 30),(R Z5372 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2233 107),Z6806,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4516,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,(R Z6949 u28 28),Z2415,Z2415⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z4818,Z1028,Z1028⟩,⟨(R u117 Z1905 117),Z5821,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u116 116),(R (R Z7165 u10 10) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨(R u120 Z2059 120),(R Z6542 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2952 121),Z7536,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4342,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),(R Z5406 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2281 108),(R Z6841 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u14 Z771 14),Z4582,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1743,Z5571,Z1743,Z1743⟩,⟨Z2443,(R Z7020 u116 116),Z2443,Z2443⟩,Z3568⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1086,Z4861,Z1086,Z1086⟩,⟨Z1948,Z5970,Z1948,Z1948⟩,⟨(R u117 Z2764 117),Z7307,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5306,Z1341,Z1341⟩,⟨(R u57 Z2102 57),(R Z6733 u10 10),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4383,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u96 Z1589 96),Z5453,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2326,Z6869,Z2326,Z2326⟩,Z3359⟩,⟨⟨(R u65 Z849 65),Z4648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z5670,Z1764,Z1764⟩,⟨Z2489,(R (R Z7058 u10 10) u28 28),Z2489,Z2489⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z4707,Z917,Z917⟩,⟨Z1825,Z5716,Z1825,Z1825⟩,⟨Z2581,(R Z7090 u10 10),Z2581,Z2581⟩⟩,⟨⟨Z266,Z3883,Z266,Z266⟩,⟨(R u7 Z1132 7),(R Z5207 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6139 u10 10),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2857 120),Z7403,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z436,(R Z4274 u90 90),Z436,Z436⟩,⟨Z1390,(R Z5355 u90 90),Z1390,Z1390⟩,⟨Z2187,(R Z6777 u116 116),Z2187,Z2187⟩,⟨(R (R Z3093 u28 28) u64 64),Z7769,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z4484,(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5498,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6901,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z4792 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z1862 108),Z5767,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2635,(R (R Z7134 u10 10) u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z317 7),Z3996,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5247,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z6410 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7501,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4310 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1476,(R Z5380 u90 90),Z1476,Z1476⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6811,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4528,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨(R u107 Z2428 107),Z6963,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),Z4824,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,⟨Z2669,(R Z7178 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5272,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2068 120),Z6602,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2957 121),Z7558,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4348,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1566,(R Z5417 u90 90),Z1566,Z1566⟩,⟨(R u108 Z2286 108),Z6849,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3322⟩,⟨⟨(R u96 Z801 96),Z4587,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1750,Z5586,Z1750,Z1750⟩,⟨Z2454,(R Z7036 u116 116),Z2454,Z2454⟩,Z3574⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3861,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1098 u30 30),Z4881,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1952,Z5994,Z1952,Z1952⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7311,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4230,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R Z5316 u90 90),Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R (R Z6738 u10 10) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7610 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4394,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1594,Z5458,Z1594,Z1594⟩,⟨Z2339,(R Z6884 u10 10),Z2339,Z2339⟩,Z3380⟩,⟨⟨(R u65 Z856 65),Z4655,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5682,Z1788,Z1788⟩,⟨(R Z2504 u128 128),(R Z7062 u10 10),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4732,Z932,Z932⟩,⟨Z1834,Z5731,Z1834,Z1834⟩,⟨Z2586,(R Z7096 u10 10),Z2586,Z2586⟩⟩,⟨⟨Z286,(R Z3911 u90 90),Z286,Z286⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6226 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2862 117),(R Z7444 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4284 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1426 96),(R Z5361 u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6791 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7801 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z6919,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R Z4798 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨Z2652,(R Z7146 u10 10),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5253,Z1182,Z1182⟩,⟨Z2035,Z6450,Z2035,Z2035⟩,⟨(R u57 Z2943 57),(R Z7512 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨Z1487,(R Z5392 u90 90),Z1487,Z1487⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6824,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z745 71),Z4548,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨(R u107 Z2433 107),(R Z6980 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),Z4841,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u20 Z2676 20),Z7222,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4191 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2073 120),(R Z6621 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7578 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u108 Z581 108),Z4362,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u96 Z1580 96),Z5425,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2310,Z6856,Z2310,Z2310⟩,Z3333⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7040 u10 10),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3866,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,Z4896,Z1105,Z1105⟩,⟨Z1961,(R Z6022 u116 116),Z1961,Z1961⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7330 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨Z387,Z4247,Z387,Z387⟩,⟨Z1373,(R Z5322 u90 90),Z1373,Z1373⟩,⟨(R u121 Z2126 121),(R Z6743 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3045 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z615,Z4403,Z615,Z615⟩,⟨Z1605,Z5465,Z1605,Z1605⟩,⟨(R Z2346 u125 125),(R Z6888 u10 10),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3386⟩,⟨⟨(R u20 Z877 20),Z4672,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 Z1796 107),Z5688,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7072 u10 10) u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z4688,Z909,Z909⟩,⟨(R u107 Z1808 107),Z5697,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),(R Z7079 u10 10),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5197 u90 90),Z1114,Z1114⟩,⟨(R Z1973 u118 118),Z6067,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7353 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4258 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R Z5332 u90 90),Z1379,Z1379⟩,⟨(R (R Z2160 u10 10) u44 44),Z6761,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z644,Z4419,Z644,Z644⟩,⟨(R u96 Z1640 96),Z5481,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 Z2356 62),(R Z6893 u10 10),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z4782,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5742,Z1848,Z1848⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7108 u10 10) u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z296,(R Z3986 u90 90),Z296,Z296⟩,⟨(R u7 Z1149 7),Z5223,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z6363 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7481 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z493,Z493⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6799,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 Z3182 62),(R Z7825 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4510,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5530,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z4814,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u117 Z1900 117),Z5788,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,(R (R Z7156 u10 10) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4019,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5262,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2054 u56 56),Z6522,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2948 57),(R Z7525 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4332,Z546,Z546⟩,⟨(R Z1498 u125 125),(R Z5401 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6837 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z754,Z4568,Z754,Z754⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨(R u107 Z2439 107),Z7001,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4851,Z1079,Z1079⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u117 Z2757 117),(R Z7276 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4212,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5301,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z6719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),Z4379,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u96 Z1585 96),Z5448,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2322,Z6864,Z2322,Z2322⟩,Z3352⟩,⟨⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨Z2482,(R Z7053 u10 10),Z2482,Z2482⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4702,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,Z5710,Z1821,Z1821⟩,⟨Z2566,(R (R Z7085 u10 10) u28 28),Z2566,Z2566⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5202 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z6122 u10 10),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7390 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4267 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5339 u90 90),Z1386,Z1386⟩,⟨(R u108 Z2173 108),(R Z6769 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7757 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4474,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1649 96),Z5488,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6898 u10 10),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z4788 u90 90),Z969,Z969⟩,⟨(R u108 Z1855 108),Z5761,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2623,(R (R Z7129 u10 10) u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3992,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5229,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7492,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4306 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1471 u30 30),(R Z5374 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2234 107),Z6807,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z723 7),Z4524,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5535,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),Z6950,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z4819,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5822,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2664 u116 116),(R (R Z7170 u10 10) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z5269,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2062 120),(R Z6550 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2953 121),(R Z7537 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z573,Z4343,Z573,Z573⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5407 u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u108 Z2282 108),(R Z6842 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z783 u32 32),Z4583,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨(R u107 Z2444 107),Z7021,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3569⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3858,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1088,Z4862,Z1088,Z1088⟩,⟨Z1949,Z5974,Z1949,Z1949⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7308,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5312,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6734 u10 10),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3018,(R (R Z7595 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z592 108),Z4384,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1590,Z5454,Z1590,Z1590⟩,⟨Z2330,(R Z6876 u116 116),Z2330,Z2330⟩,Z3372⟩,⟨⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z5671,Z1768,Z1768⟩,⟨(R u108 Z2491 108),(R Z7059 u10 10),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z919 20),Z4708,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1828,Z5725,Z1828,Z1828⟩,⟨Z2582,(R Z7092 u10 10),Z2582,Z2582⟩⟩,⟨⟨(R u14 Z267 14),Z3885,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1135 7),Z5208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6146 u10 10),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2858 120),Z7411,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z470,(R Z4275 u90 90),Z470,Z470⟩,⟨Z1391,(R Z5356 u90 90),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6781,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7774 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4486,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5501,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u126 Z2377 126),Z6903,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩⟩,⟨⟨⟨Z35,Z3755,Z35,Z35⟩,⟨(R u20 Z976 20),(R Z4793 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1867 u116 116),Z5768,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2637,(R (R (R Z7135 u10 10) u28 28) u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z318 71),Z4002,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z6411 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z7502 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z525,(R Z4311 u90 90),Z525,Z525⟩,⟨Z1481,(R Z5381 u90 90),Z1481,Z1481⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6813,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3211⟩,⟨⟨(R u71 Z739 71),Z4532,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5543,Z1712,Z1712⟩,⟨Z2429,Z6965,Z2429,Z2429⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,⟨Z1054,Z4825,Z1054,Z1054⟩,⟨Z1925,Z5830,Z1925,Z1925⟩,⟨(R u20 Z2670 20),Z7203,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4044,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),Z5275,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2070 120),Z6603,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2961 121),(R Z7559 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z578,Z4350,Z578,Z578⟩,⟨Z1568,Z5419,Z1568,Z1568⟩,⟨(R u108 Z2294 108),Z6851,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3325⟩,⟨⟨(R u96 Z803 96),Z4588,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1752,Z5653,Z1752,Z1752⟩,⟨Z2463,(R Z7037 u10 10),Z2463,Z2463⟩,Z3575⟩⟩,⟨⟨⟨Z189,Z3862,Z189,Z189⟩,⟨(R Z1101 u30 30),Z4882,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1955,Z5998,Z1955,Z1955⟩,⟨(R u62 Z2789 62),(R Z7318 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z5319 u90 90),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6740 u10 10),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3029 57),Z7613,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4396,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1595,Z5459,Z1595,Z1595⟩,⟨(R Z2342 u125 125),(R Z6885 u10 10),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3382⟩,⟨⟨Z864,Z4666,Z864,Z864⟩,⟨(R Z1790 u43 43),Z5685,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2507,(R Z7069 u10 10),Z2507,Z2507⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z4768 u90 90),Z935,Z935⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨Z2596,(R (R Z7097 u10 10) u28 28),Z2596,Z2596⟩⟩,⟨⟨Z289,Z3955,Z289,Z289⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),(R Z7445 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4285 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1427 96),(R Z5362 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6793,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7806 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4495,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z6920,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z983 20),Z4799,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨Z2655,(R Z7147 u10 10),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1183 20),Z5256,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2041,(R Z6494 u28 28),Z2041,Z2041⟩,⟨(R u57 Z2944 57),Z7513,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4324,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1490,(R Z5395 u90 90),Z1490,Z1490⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z746 71),Z4560,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5550,Z1726,Z1726⟩,⟨(R u107 Z2434 107),Z6983,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z4842,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z5842,Z1935,Z1935⟩,⟨Z2680,(R Z7249 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),(R Z4192 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2075 120),(R Z6622 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z582 108),Z4363,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u96 Z1581 96),Z5443,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2316,Z6858,Z2316,Z2316⟩,Z3337⟩,⟨⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R Z2478 u64 64),(R (R Z7043 u10 10) u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3593⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1107,Z4903,Z1107,Z1107⟩,⟨Z1963,(R Z6030 u10 10),Z1963,Z1963⟩,⟨Z2825,Z7332,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R Z5325 u90 90),Z1374,Z1374⟩,⟨(R u121 Z2128 121),(R Z6745 u10 10),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),(R Z7710 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R u96 Z1633 96),Z5466,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2347 u125 125),(R Z6889 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3388⟩,⟨⟨(R u20 Z878 20),Z4674,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1797,Z5691,Z1797,Z1797⟩,⟨(R u121 Z2541 121),(R Z7073 u10 10),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4691,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7080 u10 10) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,(R Z5198 u90 90),Z1116,Z1116⟩,⟨(R Z1974 u118 118),Z6071,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2850 u56 56),(R Z7359 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R Z5333 u90 90),Z1381,Z1381⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z6762 u116 116),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u121 Z3057 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4420,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1643 96),Z5482,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6894 u10 10),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z4784 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1849 108),Z5745,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2613,(R (R Z7118 u10 10) u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z297 u78 78),(R Z3988 u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1158 71),Z5225,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6366,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7489,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z496,(R Z4292 u90 90),Z496,Z496⟩,⟨Z1461,(R Z5368 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2226 107),Z6801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3188 62),(R Z7830 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4511,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5531,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2409,Z6946,Z2409,Z2409⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4815,Z1023,Z1023⟩,⟨Z1902,Z5817,Z1902,Z1902⟩,⟨(R Z2660 u116 116),(R Z7158 u10 10),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4020,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),Z5263,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2055 u56 56),(R Z6526 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2949 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z551,Z4339,Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z5402 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2279 108),(R Z6839 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z758,Z4570,Z758,Z758⟩,⟨Z1739,Z5567,Z1739,Z1739⟩,⟨(R u107 Z2440 107),(R Z7007 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z4857,Z1082,Z1082⟩,⟨Z1945,Z5868,Z1945,Z1945⟩,⟨(R u117 Z2758 117),(R Z7290 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4213,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5302,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R u57 Z2091 57),Z6724,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4380,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 Z1586 96),Z5449,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2323,Z6866,Z2323,Z2323⟩,Z3353⟩,⟨⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨Z2484,(R Z7055 u10 10),Z2484,Z2484⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),Z4703,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨Z2576,(R Z7086 u10 10),Z2576,Z2576⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R Z1128 u118 118),(R Z5203 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z6130 u10 10) u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7399,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4271 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5352 u90 90),Z1388,Z1388⟩,⟨(R u108 Z2175 108),Z6772,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3071,(R (R Z7761 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z654 14),Z4476,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5494,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u62 Z2365 62),(R (R Z6899 u10 10) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),(R Z4789 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1857,Z5762,Z1857,Z1857⟩,⟨Z2632,(R (R Z7130 u10 10) u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z6394 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),Z7496,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4307 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1472 u30 30),(R Z5375 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2235 107),(R Z6808 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z725 7),Z4526,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5537,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u43 43),Z6959,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),Z4820,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,(R (R Z7172 u10 10) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z4030,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z5270,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2064 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2955 121),Z7549,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,Z4344,Z574,Z574⟩,⟨Z1553,(R Z5410 u90 90),Z1553,Z1553⟩,⟨(R u108 Z2283 108),(R Z6843 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3317⟩,⟨⟨(R u96 Z790 96),Z4584,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1746,Z5576,Z1746,Z1746⟩,⟨(R u107 Z2446 107),(R Z7025 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3570⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3859,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1092,Z4866,Z1092,Z1092⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7309,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4226,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5313 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R Z6735 u10 10),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z7596 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z593,Z4391,Z593,Z593⟩,⟨Z1591,Z5456,Z1591,Z1591⟩,⟨Z2332,(R Z6881 u116 116),Z2332,Z2332⟩,Z3373⟩,⟨⟨(R u65 Z853 65),Z4652,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,Z5680,Z1771,Z1771⟩,⟨Z2495,(R Z7060 u10 10),Z2495,Z2495⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z921 20),Z4730,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1830,Z5726,Z1830,Z1830⟩,⟨Z2584,(R (R Z7093 u10 10) u116 116),Z2584,Z2584⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨(R u7 Z1137 7),Z5210,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R (R Z6162 u10 10) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2859 120),(R Z7413 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z481,(R Z4282 u90 90),Z481,Z481⟩,⟨Z1392,(R Z5357 u90 90),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6786,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7798,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z4490,(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5502,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u126 Z2380 126),(R Z6907 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z977 20),(R Z4794 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨Z2638,(R Z7142 u10 10),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z319 71),Z4004,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5250,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z6419,Z2024,Z2024⟩,⟨(R u57 Z2941 57),Z7503,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4315,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1484,(R Z5390 u90 90),Z1484,Z1484⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6816 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3231⟩,⟨⟨(R u71 Z740 71),Z4535,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,Z5544,Z1720,Z1720⟩,⟨Z2430,(R Z6969 u116 116),Z2430,Z2430⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u117 Z1056 117),Z4838,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5831,Z1928,Z1928⟩,⟨Z2674,Z7212,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),Z4046,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),Z5276,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z6607,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z7567,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4351,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1574 u32 32),Z5420,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,Z3326⟩,⟨⟨(R u96 Z804 96),Z4622,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1754,Z5655,Z1754,Z1754⟩,⟨Z2469,(R Z7038 u10 10),Z2469,Z2469⟩,Z3579⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3863,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),Z4887,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z7320,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4235,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R Z5320 u90 90),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6741 u10 10),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3031 57),(R Z7616 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4399,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1597,Z5462,Z1597,Z1597⟩,⟨(R Z2344 u125 125),(R Z6886 u10 10),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3384⟩,⟨⟨(R u20 Z866 20),Z4667,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1791 u43 43),Z5686,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2509 57),(R Z7070 u10 10),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z4770,Z943,Z943⟩,⟨(R Z1843 u44 44),Z5736,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7100 u10 10),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,Z3966,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6306,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2865 117),Z7461,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4286 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1430,(R Z5363 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6795,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7810 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4496,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z6921,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),Z4801,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1894 u53 53),Z5778,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2656,(R (R Z7150 u10 10) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4011,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5257,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2048,Z6498,Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z7520 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4328,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1495 u125 125),(R Z5396 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6831,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨Z2435,(R Z6992 u28 28),Z2435,Z2435⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4844,Z1070,Z1070⟩,⟨Z1936,Z5845,Z1936,Z1936⟩,⟨(R u20 Z2681 20),(R (R Z7255 u28 28) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5292,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2076 120),(R Z6646 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7586 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z584,Z4364,Z584,Z584⟩,⟨(R u96 Z1582 96),Z5444,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2318,(R Z6861 u116 116),Z2318,Z2318⟩,Z3339⟩,⟨⟨(R u1 Z823 1),Z4628,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5661,Z1758,Z1758⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7046 u10 10),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5193 u90 90),Z1108,Z1108⟩,⟨Z1965,Z6035,Z1965,Z1965⟩,⟨Z2842,(R Z7333 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z402 1),(R Z4254 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5326 u90 90),Z1375,Z1375⟩,⟨Z2136,(R (R Z6746 u10 10) u116 116),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7716 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z625,Z4414,Z625,Z625⟩,⟨(R u96 Z1634 96),Z5467,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2348,(R Z6890 u10 10),Z2348,Z2348⟩,Z3390⟩,⟨⟨(R u20 Z879 20),Z4675,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u107 Z1799 107),Z5692,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2542 121),(R Z7074 u10 10),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4692,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7082 u10 10),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5200 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6114 u10 10),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7375 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5334 u90 90),Z1384,Z1384⟩,⟨(R u108 Z2164 108),Z6765,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7749 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4469,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1644 96),Z5486,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u62 Z2360 62),(R Z6895 u10 10),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z4785 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,Z5746,Z1851,Z1851⟩,⟨Z2619,(R (R Z7126 u10 10) u116 116),Z2619,Z2619⟩⟩,⟨⟨(R Z298 u78 78),Z3990,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6367,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7490,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z499,(R Z4294 u90 90),Z499,Z499⟩,⟨(R Z1469 u30 30),(R Z5371 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2232 107),(R Z6804 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z720 7),Z4512,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2411,Z6947,Z2411,Z2411⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z4816,Z1025,Z1025⟩,⟨(R u117 Z1903 117),Z5818,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2661 u116 116),(R (R Z7161 u10 10) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5266,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2058,(R Z6538 u28 28),Z2058,Z2058⟩,⟨(R u121 Z2951 121),Z7534,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4340,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5403 u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 Z2280 108),(R Z6840 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u14 Z762 14),Z4571,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1741,Z5570,Z1741,Z1741⟩,⟨Z2441,Z7016,Z2441,Z2441⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z1083,Z4860,Z1083,Z1083⟩,⟨Z1946,Z5923,Z1946,Z1946⟩,⟨(R u117 Z2761 117),(R Z7297 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5305,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u57 Z2100 57),(R Z6732 u10 10),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z589,Z4382,Z589,Z589⟩,⟨(R u96 Z1588 96),Z5452,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2325,(R Z6867 u116 116),Z2325,Z2325⟩,Z3355⟩,⟨⟨(R u65 Z847 65),Z4646,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨(R u108 Z2485 108),(R Z7056 u10 10),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4704,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨Z2579,(R Z7087 u10 10),Z2579,Z2579⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨Z1129,(R Z5206 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R (R Z6131 u10 10) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2856 120),Z7402,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4272 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5353 u90 90),Z1389,Z1389⟩,⟨(R u108 Z2177 108),Z6774,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u14 (R Z674 u10 10) 14),Z4482,(R u14 (R Z674 u10 10) 14),(R u14 (R Z674 u10 10) 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5497,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6900 u10 10),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R Z4791 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z1859 108),Z5766,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2634,(R (R Z7132 u10 10) u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),Z3995,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6406,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2938 57),(R Z7499 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4308 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1475,(R Z5376 u90 90),Z1475,Z1475⟩,⟨(R u107 Z2241 107),Z6810,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z733 71),Z4527,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2427 u43 43),(R Z6961 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z4821,Z1051,Z1051⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨Z2668,Z7174,Z2668,Z2668⟩⟩,⟨⟨Z334,Z4031,Z334,Z334⟩,⟨(R u57 Z1245 57),Z5271,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z6594 u116 116),Z2067,Z2067⟩,⟨(R u121 Z2956 121),(R Z7550 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z575,Z4347,Z575,Z575⟩,⟨Z1564,(R Z5411 u90 90),Z1564,Z1564⟩,⟨(R u108 Z2284 108),(R (R Z6846 u28 28) u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3319⟩,⟨⟨(R u96 Z794 96),Z4586,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1749,Z5579,Z1749,Z1749⟩,⟨Z2451,(R Z7029 u116 116),Z2451,Z2451⟩,Z3572⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨Z1095,Z4877,Z1095,Z1095⟩,⟨Z1951,(R Z5990 u28 28),Z1951,Z1951⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7310 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5315 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),(R Z6737 u10 10),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7605,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨Z1592,Z5457,Z1592,Z1592⟩,⟨Z2336,(R Z6883 u116 116),Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u65 Z854 65),Z4654,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u43 43),Z5681,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u108 Z2498 108),(R Z7061 u10 10),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),Z4731,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1831,Z5730,Z1831,Z1831⟩,⟨Z2585,(R Z7094 u10 10),Z2585,Z2585⟩⟩,⟨⟨Z285,Z3895,Z285,Z285⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6178,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2860 120),Z7418,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4283 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,(R Z5358 u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6788,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u108 Z3107 108),Z7800,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),Z4492,(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6918,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z980 20),(R Z4797 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨Z2651,(R Z7145 u10 10),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5252,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z6442 u116 116),Z2030,Z2030⟩,⟨(R u57 Z2942 57),(R Z7510 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4316,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1485,(R Z5391 u90 90),Z1485,Z1485⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6818,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z742 71),Z4547,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5545,Z1723,Z1723⟩,⟨Z2431,Z6975,Z2431,Z2431⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),Z4839,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1930,Z5837,Z1930,Z1930⟩,⟨(R u20 Z2675 20),(R Z7217 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z338 7),Z4048,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2072 120),Z6619,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2963 121),(R Z7568 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,Z4352,Z580,Z580⟩,⟨Z1579,Z5424,Z1579,Z1579⟩,⟨Z2308,(R Z6854 u116 116),Z2308,Z2308⟩,Z3328⟩,⟨⟨(R Z806 u78 78),Z4623,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1755,Z5656,Z1755,Z1755⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7039 u10 10),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3864,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1103,Z4892,Z1103,Z1103⟩,⟨Z1959,Z6018,Z1959,Z1959⟩,⟨(R u62 Z2792 62),(R Z7322 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4236,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z5321 u90 90),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6742 u10 10),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7625 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4400,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1598,Z5463,Z1598,Z1598⟩,⟨(R Z2345 u125 125),(R Z6887 u10 10),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3385⟩,⟨⟨(R u20 Z875 20),Z4670,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1793 107),Z5687,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2535 121),(R Z7071 u10 10),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z4772,Z958,Z958⟩,⟨Z1845,Z5738,Z1845,Z1845⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7104 u10 10),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u78 78),Z3982,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6342 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2866 117),(R Z7466 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4287 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),(R Z5365 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7815 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4506,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5525,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2396 u78 78),(R Z6922 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),Z4805,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u53 53),Z5781,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2657,(R Z7153 u10 10),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z4012,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5258,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2052,Z6502,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z7522 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4330,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1496 u125 125),(R Z5397 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6832,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3254⟩,⟨⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z5564,Z1732,Z1732⟩,⟨Z2437,(R Z6993 u28 28),Z2437,Z2437⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z4847,Z1076,Z1076⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R u20 Z2682 20),Z7265,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4199,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5296,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,(R Z6702 u116 116),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4374,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u96 Z1583 96),Z5446,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2319,Z6862,Z2319,Z2319⟩,Z3341⟩,⟨⟨Z833,Z4631,Z833,Z833⟩,⟨Z1759,Z5662,Z1759,Z1759⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7050 u10 10),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R Z5194 u90 90),Z1110,Z1110⟩,⟨Z1968,Z6051,Z1968,Z1968⟩,⟨Z2843,Z7337,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z415 65),(R Z4255 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5328 u90 90),Z1376,Z1376⟩,⟨(R Z2157 u44 44),Z6757,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3048 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,Z4415,Z638,Z638⟩,⟨(R u96 Z1637 96),Z5471,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u62 Z2351 62),(R (R Z6891 u10 10) u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3422⟩,⟨⟨Z882,Z4676,Z882,Z882⟩,⟨(R u107 Z1802 107),Z5693,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7075 u10 10),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33121 ok33121)
